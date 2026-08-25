#!/usr/bin/env python3
"""set_option removal sweep — retest every scoped flag for removability.

    python3 dashboard/tools/sweep_set_options.py run     # sweep (resumable; results per file)
    python3 dashboard/tools/sweep_set_options.py status  # progress
    python3 dashboard/tools/sweep_set_options.py apply   # write accepted removals into the tree
    then: lake build CFT && python3 dashboard/generate.py

Requires an up-to-date `lake build` (files are elaborated against the current .olean of their
imports) and a clean working tree for the files being swept.  See TechDebt.md Part II §14.

For every scoped `set_option ... in` in the inventory, try deleting the line and
re-elaborating the file (on a temp copy, against the *current* .olean of its
imports).  A removal is kept only if

  * the file elaborates with no errors,
  * no warning text appears that was not already present in the baseline, and
  * the flagged declaration is not "much slower": rejected when
        t_after > SLOW_RATIO * t_before  and  t_after - t_before > SLOW_ABS_S.

All file contents are regenerated from the ORIGINAL text plus a set of removed
line indices — no transform ever reads its own output.  Nothing in the working
tree is touched until `apply`, which re-verifies that each file still matches the
snapshot the sweep ran against.
"""
from __future__ import annotations
import json, os, re, subprocess, sys, time, hashlib
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

TOOLS = Path(__file__).resolve().parent                      # dashboard/tools
REPO = TOOLS.parents[1]                                       # repository root
# Scratch space (inventory, per-file results, logs, temp copies).  Under .lake so it is ignored.
S = Path(os.environ.get("SWEEP_DIR", REPO / ".lake" / "sweep"))
WORK = S / "work"; RES = S / "results"; LOGS = S / "logs"
for d in (WORK, RES, LOGS): d.mkdir(parents=True, exist_ok=True)
STATUS = S / "status.json"
WORKERS = int(os.environ.get("SWEEP_WORKERS", "8"))
SLOW_RATIO, SLOW_ABS_S = 2.0, 1.0
PROFILER_THRESHOLD_MS = 1
# Mirror of `[leanOptions]` in lakefile.toml.  `lake env lean` does NOT apply these, so
# without them a file is elaborated at the default synth depth and with the Mathlib linter
# set switched off — which both changes what compiles and hides linter warnings.
LAKE_OPTS = ["-Dpp.unicode.fun=true", "-DrelaxedAutoImplicit=false",
             "-Dweak.linter.mathlibStandardSet=true", "-DmaxSynthPendingDepth=3"]
# Appended to every sweep compile: a `run_cmd` that hashes the `pp.all` type and proof-erased
# value of every declaration in the module.  A removal that changes any hash has changed what
# downstream files see — "statement drift" — and is rejected even though the file compiles.
SIGCHECK = (TOOLS / "sigcheck.lean").read_text()

CMD_START = re.compile(
    r"^(theorem|lemma|def|instance|abbrev|noncomputable|private|protected|structure|class|inductive|"
    r"example|open|section|end|namespace|variable|attribute|set_option|omit|include|universe|"
    r"@\[|/--|/-!|/-|--|#|alias|macro|syntax|elab|initialize|deriving|mutual|scoped|local|export|"
    r"nonrec|unsafe|partial|irreducible_def|opaque|axiom|register_option|declare_)")
SKIP_BEFORE_DECL = re.compile(r"^\s*(set_option|open|attribute|omit|include|@\[|--)")

def sha(s: str) -> str: return hashlib.sha1(s.encode()).hexdigest()[:12]

# ---------------------------------------------------------------- inventory --
def load_inventory():
    """The scoped `set_option … in` occurrences, as scanned by dashboard/generate.py (same parser
    as the tracker, so the same comment/docstring traps are handled).  Cached in the scratch dir;
    delete `inventory.json` to rescan."""
    p = S / "inventory.json"
    if not p.exists():
        sys.path.insert(0, str(TOOLS.parent))
        import generate as g                                   # dashboard/generate.py
        p.write_text(json.dumps(g.scan_files()[1], indent=1, default=str))
    inv = json.loads(p.read_text())
    by_file: dict[str, list[dict]] = {}
    for o in inv: by_file.setdefault(o["path"], []).append(o)
    for v in by_file.values(): v.sort(key=lambda o: o["line"])
    return by_file

def regions(lines: list[str], flags: list[dict]):
    """For each flag (1-based line) compute:
       stack_start : first line of the `set_option/open/attribute ... in` stack above the decl
       decl_line   : line of the declaration keyword
       decl_end    : line before the next top-level command (proof body extent)"""
    n = len(lines)
    def is_cmd_start(i):  # 0-based
        t = lines[i]
        return bool(t) and not t[0].isspace() and CMD_START.match(t) is not None
    out = []
    for f in flags:
        L = f["line"] - 1
        assert lines[L].lstrip().startswith("set_option"), (f["path"], f["line"], lines[L])
        # decl line: skip stack / attrs / docstring
        i = L + 1; in_doc = False
        while i < n:
            t = lines[i]
            if in_doc:
                if "-/" in t: in_doc = False
                i += 1; continue
            st = t.strip()
            if st.startswith("/--") or st.startswith("/-!"):
                if "-/" not in st: in_doc = True
                i += 1; continue
            if not st or SKIP_BEFORE_DECL.match(t): i += 1; continue
            break
        decl_line = i
        # stack start: walk up over consecutive `... in` / attribute lines
        s = L
        while s - 1 >= 0 and re.match(r"^\s*(set_option|open|attribute|omit|include)\b.*\bin\s*$", lines[s-1]):
            s -= 1
        # decl end: next command start at column 0 after decl_line
        e = decl_line + 1
        while e < n and not is_cmd_start(e): e += 1
        out.append({**f, "stack_start": s, "decl_line": decl_line, "decl_end": e - 1, "idx": L})
    return out

# ------------------------------------------------------------------ compile --
def render(orig_lines: list[str], removed: set[int], check: bool = False) -> str:
    body = "\n".join(t for i, t in enumerate(orig_lines) if i not in removed) + "\n"
    return body + SIGCHECK if check else body

def line_map(removed: set[int], n: int):
    """orig 0-based line -> new 0-based line (removed lines map to the next survivor)."""
    m, new = {}, 0
    for i in range(n):
        m[i] = new
        if i not in removed: new += 1
    return m

_took = re.compile(r"took ([0-9.]+)(ms|s)\b")
def compile_file(module: str, text: str, timeout: int, tag: str):
    p = WORK / f"{module}.{tag}.lean"
    p.write_text(text)
    t0 = time.time()
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", "--json", *LAKE_OPTS,
             f"-Dprofiler=true", f"-Dprofiler.threshold={PROFILER_THRESHOLD_MS}", str(p)],
            cwd=REPO, capture_output=True, text=True, timeout=timeout)
        out = proc.stdout + proc.stderr; rc = proc.returncode; timed_out = False
    except subprocess.TimeoutExpired as ex:
        out = (ex.stdout or "") + (ex.stderr or ""); rc = -9; timed_out = True
    wall = time.time() - t0
    errors, warnings, prof, sig = [], [], {}, {}   # prof: line(0-based) -> seconds; sig: name -> hash
    for ln in out.splitlines():
        if not ln.startswith("{"): continue
        try: m = json.loads(ln)
        except json.JSONDecodeError: continue
        sev, data, line = m.get("severity"), m.get("data", ""), (m.get("pos") or {}).get("line", 0) - 1
        if sev == "error": errors.append((line, data.strip()[:300]))
        elif sev == "warning": warnings.append((line, data.strip()))
        elif sev == "information":
            mt = _took.search(data)
            if mt:
                v = float(mt.group(1)) * (0.001 if mt.group(2) == "ms" else 1.0)
                prof[line] = prof.get(line, 0.0) + v
            elif data.startswith("SIG "):
                for s in data.splitlines():
                    if s.startswith("SIG "):
                        name, _, h = s[4:].partition("#"); sig[name] = h
    p.unlink(missing_ok=True)
    return {"rc": rc, "timed_out": timed_out, "wall": wall, "errors": errors, "warnings": warnings,
            "prof": prof, "sig": sig, "raw": out}

def warn_key(w): return re.sub(r"\s+", " ", w[1])[:200]

def decl_time(prof: dict, lm: dict, r: dict) -> float:
    a, b = lm[r["stack_start"]], lm[r["decl_line"]]
    return sum(v for l, v in prof.items() if a <= l <= b)

# ----------------------------------------------------------------- per file --
def sweep_file(path: str, flags: list[dict], log):
    module = flags[0]["module"]
    # Always sweep the committed text: the inventory's line numbers refer to HEAD, and the
    # working tree may already carry an earlier round's removals.
    orig = subprocess.run(["git", "show", f"HEAD:{path}"], cwd=REPO, capture_output=True,
                          text=True, check=True).stdout
    orig_lines = orig.split("\n")
    if orig_lines and orig_lines[-1] == "": orig_lines = orig_lines[:-1]
    n = len(orig_lines)
    regs = regions(orig_lines, flags)
    ident = line_map(set(), n)
    result = {"path": path, "module": module, "sha": sha(orig), "flags": len(regs),
              "accepted": [], "rejected": [], "compiles": 0, "notes": []}
    def note(s): log.write(s + "\n"); log.flush()

    base = compile_file(module, render(orig_lines, set(), True), 1800, "base"); result["compiles"] += 1
    if base["errors"] or base["timed_out"] or not base["sig"]:
        why = "BASELINE FAILS" if base["errors"] or base["timed_out"] else "BASELINE HAS NO SIGNATURES"
        result["notes"].append(f"{why} — file skipped"); result["base_errors"] = base["errors"][:5]
        note(f"[{module}] {why}: {base['errors'][:2]}"); return result
    base_warn = {warn_key(w) for w in base["warnings"]}
    base_t = {r["idx"]: decl_time(base["prof"], ident, r) for r in regs}
    base_sig = base["sig"]
    result["baseline_wall"] = base["wall"]; result["decls_hashed"] = len(base_sig)
    timeout = int(3 * base["wall"] + 300)
    note(f"[{module}] baseline {base['wall']:.1f}s, {len(regs)} flags, {len(base_sig)} decls hashed, timeout {timeout}s")
    by_idx = {r["idx"]: r for r in regs}

    def evaluate(removed: set[int], tag: str):
        """Compile with `removed`.  Returns a verdict dict:
             clean      : no errors / timeout / new warnings / drift / slowdown
             attributable: every problem is pinned to a removed flag (so `bad` can be restored)
             bad        : removed flags to restore (error-, drift- or timing-attributed)
        """
        res = compile_file(module, render(orig_lines, removed, True), timeout, tag); result["compiles"] += 1
        lm = line_map(removed, n)
        inv = {}  # new line -> orig line (first)
        for o, nw in lm.items():
            if o not in removed: inv.setdefault(nw, o)
        new_w = [w for w in res["warnings"] if warn_key(w) not in base_warn]
        err_idx, err_unattr = set(), []
        for l, msg in res["errors"]:
            eo = inv.get(l, l); hit = False
            for r in regs:
                if r["idx"] in removed and r["stack_start"] <= eo <= r["decl_end"]:
                    err_idx.add(r["idx"]); r.setdefault("_err", msg); hit = True
            if not hit: err_unattr.append((eo + 1, msg))
        slow = set()
        for r in regs:
            if r["idx"] not in removed: continue
            tb, ta = base_t[r["idx"]], decl_time(res["prof"], lm, r)
            if ta > SLOW_RATIO * tb and ta - tb > SLOW_ABS_S:
                slow.add(r["idx"]); r["_slow"] = (tb, ta)
        # statement drift: only meaningful when the file elaborated without errors
        drift_idx, drift_unattr = set(), []
        if not res["errors"] and not res["timed_out"]:
            changed = [nm for nm in base_sig if res["sig"].get(nm) != base_sig[nm]]
            changed += [nm for nm in res["sig"] if nm not in base_sig]
            for nm in changed:
                short = nm.rsplit(".", 1)[-1]; hit = False
                for r in regs:
                    if r["idx"] in removed and r["decl"] and (nm == r["decl"] or nm.endswith("." + r["decl"]) or short == r["decl"]):
                        drift_idx.add(r["idx"]); r.setdefault("_drift", nm); hit = True
                if not hit: drift_unattr.append(nm)
        bad = err_idx | drift_idx | slow
        clean = not res["errors"] and not res["timed_out"] and not new_w and not drift_idx and not drift_unattr and not slow
        # new warnings alongside errors are usually cascades of the errors (unused variables in a
        # failed proof); the retry without the erroring flags will expose any genuine one.
        attributable = (not res["timed_out"] and (not new_w or bool(res["errors"]))
                        and not err_unattr and not drift_unattr and bool(bad))
        note(f"[{module}] {tag}: removed={len(removed)} rc={res['rc']} wall={res['wall']:.1f}s "
             f"errs={len(res['errors'])}(attr {len(err_idx)}) newwarn={len(new_w)} slow={len(slow)} "
             f"drift={len(drift_idx)}+{len(drift_unattr)}unattr")
        return {"clean": clean, "attributable": attributable, "bad": bad, "res": res, "new_w": new_w,
                "err_idx": err_idx, "drift_idx": drift_idx, "slow": slow,
                "err_unattr": err_unattr, "drift_unattr": drift_unattr}

    def rec(idx, reason, extra=None):
        r = by_idx[idx]; d = {"line": r["line"], "option": r["option"], "value": r["value"], "decl": r["decl"], "reason": reason}
        if extra: d.update(extra)
        result["rejected"].append(d)
    def acc(idx):
        r = by_idx[idx]; result["accepted"].append({"line": r["line"], "option": r["option"], "value": r["value"], "decl": r["decl"]})
    def rec_attributed(v):
        for i in v["err_idx"]: rec(i, "error", {"msg": by_idx[i].get("_err", "")[:200]})
        for i in v["drift_idx"] - v["err_idx"]: rec(i, "drift", {"changed": by_idx[i].get("_drift", "")})
        for i in v["slow"] - v["err_idx"] - v["drift_idx"]:
            rec(i, "timing", {"before_s": round(by_idx[i]["_slow"][0], 3), "after_s": round(by_idx[i]["_slow"][1], 3)})

    cands = [r["idx"] for r in regs]
    # ---- phase A: everything at once; if every problem is attributable, retry without those
    v = evaluate(set(cands), "all")
    if v["clean"]:
        for i in cands: acc(i)
        return result
    if v["attributable"]:
        keep = [i for i in cands if i not in v["bad"]]
        v2 = evaluate(set(keep), "all-minus-attributed") if keep else {"clean": True, "attributable": False, "bad": set()}
        if v2["clean"]:
            for i in keep: acc(i)
            rec_attributed(v); return result
        if v2["attributable"]:                      # one more round of attribution
            keep2 = [i for i in keep if i not in v2["bad"]]
            v3 = evaluate(set(keep2), "all-minus-attributed-2") if keep2 else {"clean": True}
            if v3["clean"]:
                for i in keep2: acc(i)
                rec_attributed(v); rec_attributed(v2); return result
    # ---- phase C: sequential greedy, cumulative, file order — every step compared to baseline
    result["notes"].append("sequential greedy")
    accepted: set[int] = set()
    for i in cands:
        vi = evaluate(accepted | {i}, f"seq-{by_idx[i]['line']}")
        if vi["clean"]:
            accepted.add(i); acc(i); continue
        res = vi["res"]
        if res["timed_out"]: rec(i, "timeout")
        elif res["errors"]: rec(i, "error", {"msg": (by_idx[i].get("_err") or res["errors"][0][1])[:200]})
        elif vi["new_w"]: rec(i, "new-warning", {"msg": vi["new_w"][0][1][:200]})
        elif vi["drift_idx"] or vi["drift_unattr"]:
            rec(i, "drift", {"changed": by_idx[i].get("_drift") or (vi["drift_unattr"] or [""])[0]})
        elif vi["slow"]:
            rec(i, "timing", {"before_s": round(by_idx[i]["_slow"][0], 3), "after_s": round(by_idx[i]["_slow"][1], 3)})
        else: rec(i, "unknown")
    return result

# --------------------------------------------------------------------- run --
def write_status(done, total, extra=None):
    accepted = rejected = 0; reasons = {}
    for p in RES.glob("*.json"):
        r = json.loads(p.read_text()); accepted += len(r["accepted"]); rejected += len(r["rejected"])
        for x in r["rejected"]: reasons[x["reason"]] = reasons.get(x["reason"], 0) + 1
    st = {"time": time.strftime("%H:%M:%S"), "files_done": done, "files_total": total,
          "flags_removed": accepted, "flags_kept": rejected, "kept_reasons": reasons, **(extra or {})}
    STATUS.write_text(json.dumps(st, indent=1))

def run():
    by_file = load_inventory()
    todo = {p: f for p, f in by_file.items() if not (RES / (f[0]["module"] + ".json")).exists()}
    total = len(by_file); done = total - len(todo)
    # long files first (by size as a proxy)
    order = sorted(todo, key=lambda p: -(REPO / p).stat().st_size)
    write_status(done, total, {"phase": "sweep", "workers": WORKERS})
    with ThreadPoolExecutor(WORKERS) as ex, open(LOGS / "driver.log", "a") as log:
        futs = {}
        for p in order:
            futs[ex.submit(sweep_file, p, todo[p], log)] = p
        for fut in as_completed(futs):
            p = futs[fut]
            try: r = fut.result()
            except Exception as e:
                r = {"path": p, "module": by_file[p][0]["module"], "accepted": [], "rejected": [], "notes": [f"EXCEPTION {e!r}"]}
                log.write(f"[{p}] EXCEPTION {e!r}\n"); log.flush()
            (RES / (r["module"] + ".json")).write_text(json.dumps(r, indent=1))
            done += 1; write_status(done, total, {"phase": "sweep", "workers": WORKERS})
    write_status(done, total, {"phase": "sweep-complete"})

def apply():
    by_file = load_inventory(); applied = skipped = 0; removed_total = 0
    for p, flags in by_file.items():
        rp = RES / (flags[0]["module"] + ".json")
        if not rp.exists(): continue
        r = json.loads(rp.read_text())
        if not r["accepted"]: continue
        cur = (REPO / p).read_text()
        if sha(cur) != r.get("sha"):
            print(f"SKIP (file changed since sweep): {p}"); skipped += 1; continue
        lines = cur.split("\n")
        if lines and lines[-1] == "": lines = lines[:-1]
        removed = {a["line"] - 1 for a in r["accepted"]}
        for i in removed: assert lines[i].lstrip().startswith("set_option"), (p, i + 1, lines[i])
        (REPO / p).write_text(render(lines, removed)); applied += 1; removed_total += len(removed)
    print(f"applied {applied} files, {removed_total} flags removed, {skipped} skipped")

def status():
    print(STATUS.read_text() if STATUS.exists() else "no status yet")

if __name__ == "__main__":
    {"run": run, "apply": apply, "status": status}[sys.argv[1]]()
