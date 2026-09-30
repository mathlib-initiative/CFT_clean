#!/usr/bin/env python3
"""Seam probe: count proof steps that depend on default-transparency unfolding, and say what unfolds.

Markers (`set_option backward.isDefEq.respectTransparency … in`, `erw`, `change`) are how the dashboard
sees defeq seams -- steps that only elaborate by unfolding a plain `def`. A marker can be laundered into
an unmarked form (a terminal `exact` that typechecks at default transparency, a `have h : T := rfl` /
`rw [h]` ladder) without removing the seam. This tool counts the seams themselves, with the oracle of
TechDebt Part II §8 / §C18: `with_implicit tacs` runs `tacs` at `.implicit` transparency, where only
`[reducible]`, `[instance_reducible]` and `[implicit_reducible]` definitions unfold.

A PROBE COPY of each module (under .lake/seamprobe/, never committed) rewrites, inside theorem / lemma /
example declarations only (a `def` body is data; a different unification path would change the term):

  * every goal-unifying tactic at line start  `exact e` → `seam? "SEAM <line>" exact e`  (TACTIC_SETS)
  * `have h : T := <one-line term>`          → `have h : T := by seam? "SEAM <line> H" exact <term>`
  * a term-mode body `:= <term>`             → `:= by seam? "SEAM <line> T" exact (<term>)`
  * a term-mode body `:= rfl`                → `:= by seam? "SEAM <line> R" rfl`   (bucketed apart:
    a definitional-unfolding API lemma is the cure for downstream seams, not debt)

where `seam? n t := first | with_implicit t | (trace n; <probe>; t)`. A step that fails at `.implicit`
logs `SEAM <line> [kind]`, then runs normally, so one elaboration per module counts every seam without
aborting any proof. For `exact` and `rfl` the probe also records WHICH constants had to unfold
(`SEAMPROBE … NEEDS [c₁, …]`, via dashboard/tools/seamprobe.lean, minimised), and the driver splits them
into `ours` (CFT.*) and `upstream` (everything else) -- the cause split a port standard needs.

Classification per declaration:  declared = carries a visible marker (core set_option in the 3 lines
above or inside, `erw`, `change`, or a file-level core option);  hidden = has seams and no marker.

Known limits: tactics not at line start (`<;> exact …`, `first | …`) are not wrapped; `where`-form
theorems and multi-line `have` terms are not probed (reported as uncovered); `rw`/`simp`/`erw`/`change`
seams are a different class (already visible as markers) and are not counted here; a seam inside a
`refine ⟨…⟩` anonymous-constructor argument can escape (see calibration notes); a declaration whose probe
copy fails for another reason is `probe_error`, excluded, never counted as a seam.

Usage:
    python3 dashboard/tools/seamcount.py --repo . --jobs 10 --out seams.json  $(find CFT -name '*.lean')
    python3 dashboard/tools/seamcount.py --repo ~/workspace/cft --tactics closers --out w1.json <files…>
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

HERE = Path(__file__).resolve().parent

TACTIC_SETS = {
    # goal-unifying steps: the laundering vectors
    "closers": ["exact", "refine", "apply", "rfl", "simpa", "exact_mod_cast", "convert", "assumption"],
    # + the structural steps of the §8 list (measured: adds ~0 seams on CFT_clean)
    "protocol": ["exact", "refine", "apply", "rfl", "simpa", "exact_mod_cast", "convert", "assumption",
                 "congr", "ext", "intro", "intros", "constructor", "use"],
}

PROBE_DECL_KINDS = ("theorem", "lemma", "example")

DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?"
    r"(?:private\s+|protected\s+|scoped\s+|local\s+|noncomputable\s+|unsafe\s+|partial\s+)*"
    r"(theorem|lemma|def|instance|abbrev|structure|class|inductive|opaque|example)\b\s*"
    r"([^\s:({\[⦃]+)?")
CORE_OPT_RE = re.compile(
    r"^\s*set_option\s+((?:backward|maxHeartbeats|synthInstance|maxRecDepth)[\w.]*)\s+\S+(\s+in\b)?")
FILE_CORE_RE = re.compile(
    r"^set_option\s+(?:backward|maxHeartbeats|synthInstance|maxRecDepth)\S*\s+\S+\s*(--.*)?$", re.M)
HAVE_RE = re.compile(r"^(?P<ind>\s*)(?P<bullet>(?:·|\.)\s+)?have\s+(?P<name>[^:=\n]+?)\s*:\s*(?P<ty>.+?)\s*:=\s*(?P<rhs>\S.*?)\s*(?P<cmt>--.*)?$")


def seamprobe_header() -> str:
    src = (HERE / "seamprobe.lean").read_text(encoding="utf-8")
    m = re.search(r"^section CFTSeamProbe.*?^end CFTSeamProbe\s*$", src, re.S | re.M)
    if not m:
        raise SystemExit("seamprobe.lean: section CFTSeamProbe not found")
    return (
        "\n-- ===== seamcount probe header (generated; never commit) =====\n"
        "set_option linter.unusedTactic false\nset_option linter.unreachableTactic false\n"
        "set_option linter.unusedVariables false\n"
        + m.group(0) + "\n"
        + 'syntax "seam? " str tactic : tactic\n'
        "open Lean in\nmacro_rules\n"
        "  | `(tactic| seam? $n:str $t:tactic) => do\n"
        "      let ts : Lean.TSyntax ``Lean.Parser.Tactic.tacticSeq ← `(Lean.Parser.Tactic.tacticSeq| $t:tactic)\n"
        "      `(tactic| first | with_implicit $ts | (trace $n:str; $t:tactic))\n"
        "macro_rules\n"
        "  | `(tactic| seam? $n:str exact $e:term) =>\n"
        "      `(tactic| first | with_implicit exact $e | (trace $n:str; seam_exact $n:str $e; exact $e))\n"
        "  | `(tactic| seam? $n:str rfl) =>\n"
        "      `(tactic| first | with_implicit rfl | (trace $n:str; seam_rfl $n:str; rfl))\n"
        "-- ===== end probe header =====\n"
    )


def balanced(s: str) -> bool:
    d = 0
    for ch in s:
        d += ch in "([{⟨" 
        d -= ch in ")]}⟩"
    return d == 0


def depth0_assign(text: str) -> int | None:
    """Offset of the first `:=` at bracket depth 0 in `text` (skipping `(k := k)` named args)."""
    d = 0
    i = 0
    while i < len(text) - 1:
        ch = text[i]
        if ch in "([{⟨":
            d += 1
        elif ch in ")]}⟩":
            d -= 1
        elif ch == "-" and text[i + 1] == "-":  # line comment
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
            continue
        elif ch == ":" and text[i + 1] == "=" and d == 0:
            return i
        i += 1
    return None


def declarations(lines: list[str]) -> list[dict]:
    decls = []
    for i, l in enumerate(lines):
        m = DECL_RE.match(l)
        if m and not l.startswith((" ", "\t")):
            decls.append({"kind": m.group(1), "name": m.group(2) or "?", "start": i})
    for k, d in enumerate(decls):
        d["end"] = decls[k + 1]["start"] if k + 1 < len(decls) else len(lines)
        # trim trailing doc-comment of the NEXT declaration out of this one
        end = d["end"]
        while end > d["start"] + 1 and (lines[end - 1].strip() == "" or lines[end - 1].lstrip().startswith(("/--", "--", "/-!", "@["))
                                       or (lines[end - 1].strip().endswith("-/") and not lines[end - 1].lstrip().startswith("theorem"))):
            # walk back over a docstring block belonging to the next decl
            if lines[end - 1].lstrip().startswith("/--") or lines[end - 1].lstrip().startswith("/-!"):
                end -= 1
                break
            end -= 1
        d["body_end"] = max(end, d["start"] + 1)
        body = "\n".join(lines[d["start"]:d["body_end"]])
        above = "\n".join(lines[max(0, d["start"] - 3):d["start"]])
        d["marker_core"] = bool(CORE_OPT_RE.search(above) or CORE_OPT_RE.search(body))
        d["marker_erw"] = bool(re.search(r"\berw\b", body))
        d["marker_change"] = bool(re.search(r"^\s*change\b", body, re.M))
        d["has_by"] = bool(re.search(r"\bby\b", body))
        d["has_where"] = bool(re.search(r"\bwhere\b", body))
        d["lines"] = d["body_end"] - d["start"]
    return decls


def build_probe(src: str, tactics: list[str]) -> tuple[str, int, int, dict]:
    """Return (probe source, header line count, header insertion index, stats)."""
    lines = src.split("\n")
    n = len(lines)
    # header goes after the leading import block (comments/blank lines allowed before/among imports)
    last_imp = -1
    for i, l in enumerate(lines):
        if l.startswith("import "):
            last_imp = i
        elif l.strip() == "" or l.lstrip().startswith(("--", "/-")) or l.strip().endswith("-/") or l.startswith("Released") or l.startswith("Authors") or l.startswith("Copyright"):
            continue
        else:
            break
    decls = declarations(lines)
    prop_ranges = [(d["start"], d["body_end"], d) for d in decls if d["kind"] in PROBE_DECL_KINDS]

    def prop_decl_at(i: int):
        for s, e, d in prop_ranges:
            if s <= i < e:
                return d
        return None

    out = list(lines)
    stats = Counter()
    tac_re = re.compile(r"^(?P<ind>\s*)(?P<bullet>(?:·|\.|case\s+\w+\s*=>|next\s*=>)\s+)?(?P<tac>" +
                        "|".join(re.escape(t) for t in tactics) + r")(?![\w?!'])(?P<rest>.*)$")

    # --- term-mode bodies (whole-declaration rewrite) ---
    term_decl_lines: set[int] = set()
    for s, e, d in prop_ranges:
        if d["has_by"] or d["has_where"]:
            continue
        text = "\n".join(lines[s:e])
        off = depth0_assign(text)
        if off is None:
            stats["no_assign"] += 1
            continue
        # locate line/col of the `:=`
        pre = text[:off]
        li = s + pre.count("\n")
        col = off - (pre.rfind("\n") + 1)
        body_first = lines[li][col + 2:]
        body_lines = list(range(li, e))
        body_text = (body_first + "\n" + "\n".join(lines[li + 1:e])).strip()
        body_text = re.sub(r"\s*--[^\n]*$", "", body_text, flags=re.M).strip()  # trailing comments
        if not body_text:
            stats["no_assign"] += 1
            continue
        term_decl_lines.update(range(s, e))
        if body_text == "rfl":
            # `:= rfl` possibly on the next line
            if body_first.strip().startswith("rfl"):
                out[li] = lines[li][:col] + f':= by seam? "SEAM {li + 1} R" rfl' + body_first.split("rfl", 1)[1]
            else:
                out[li] = lines[li][:col] + ":= by"
                for j in range(li + 1, e):
                    if lines[j].strip().startswith("rfl"):
                        out[j] = lines[j].replace("rfl", f'seam? "SEAM {j + 1} R" rfl', 1)
                        break
            stats["term_rfl_wrapped"] += 1
            d["term_kind"] = "R"
        else:
            # `:= by seam? "SEAM n T" exact (` … body … `)` -- parentheses relax column checks
            out[li] = lines[li][:col] + f':= by seam? "SEAM {li + 1} T" exact (' + body_first
            # closing paren on the last non-empty body line, before a trailing comment
            last = None
            for j in range(e - 1, li - 1, -1):
                if lines[j].strip() and not lines[j].strip().startswith("--"):
                    last = j
                    break
            if last is None:
                out[li] = lines[li]
                term_decl_lines.difference_update(range(s, e))
                continue
            tgt = out[last]
            cm = re.search(r"\s--(?!/).*$", tgt)
            out[last] = (tgt[:cm.start()] + ")" + tgt[cm.start():]) if cm else tgt + ")"
            stats["term_wrapped"] += 1
            d["term_kind"] = "T"

    # --- tactic and `have` lines ---
    in_block_comment = 0
    shift_until, shift_by, shift_indent = -1, 0, 0
    i = -1
    for i, l in enumerate(lines):
        if i <= last_imp or i in term_decl_lines:
            continue
        stripped = l.strip()
        if "/-" in l and "-/" not in l:
            in_block_comment += 1
            continue
        if "-/" in l:
            in_block_comment = max(0, in_block_comment - 1)
            continue
        if in_block_comment or stripped.startswith("--") or not stripped:
            continue
        d = prop_decl_at(i)
        if d is None:
            continue
        indent = len(l) - len(l.lstrip())
        # continuation of a previously wrapped line: keep relative alignment
        if shift_by and indent > shift_indent:
            out[i] = " " * shift_by + out[i]
            # a continuation line can itself hold a tactic (nested `by`); fall through to wrap it too
        else:
            shift_by = 0
        m = tac_re.match(l)
        hm = HAVE_RE.match(l)
        if m and not re.match(r"\s*(:=|:)(?!=)", m.group("rest")):
            prefix = f'seam? "SEAM {i + 1}" '
            head = m.group("ind") + (m.group("bullet") or "")
            out[i] = (" " * (shift_by if indent > shift_indent and shift_by else 0)) + head + prefix + l[len(head):]
            stats["tactic_wrapped"] += 1
            shift_by, shift_indent = len(prefix), indent
        elif hm and balanced(hm.group("rhs")) and not re.search(r"\bby\b|\bfun\b|\bfrom\b", hm.group("rhs")) \
                and balanced(hm.group("ty")):
            rhs = hm.group("rhs")
            kind = "rfl" if rhs == "rfl" else f"exact {rhs}"
            new = f'{hm.group("ind")}{hm.group("bullet") or ""}have {hm.group("name")} : {hm.group("ty")} := by seam? "SEAM {i + 1} H" {kind} {hm.group("cmt") or ""}'.rstrip()
            out[i] = (" " * (shift_by if indent > shift_indent and shift_by else 0)) + new
            stats["have_wrapped"] += 1
            shift_by = 0
        else:
            if not (shift_by and indent > shift_indent):
                shift_by = 0
    header = seamprobe_header().split("\n")
    out[last_imp + 1:last_imp + 1] = header
    return "\n".join(out), len(header), last_imp + 1, dict(stats)


SEAM_RE = re.compile(r"^SEAM (\d+)(?: ([RTH]))?$", re.M)
NEEDS_RE = re.compile(r"^SEAMPROBE SEAM (\d+)(?: [RTH])? (NEEDS \[(.*?)\]|OK-IMPLICIT|FAIL-DEFAULT|NOT-CAPTURED.*|ELAB-FAIL.*|NOT-EQ)", re.M)
ERR_RE = re.compile(r"^\S+\.lean:(\d+):(\d+): error: (.*)$", re.M)


def probe_module(repo: Path, rel: str, tactics: list[str], timeout: int) -> dict:
    src = (repo / rel).read_text(encoding="utf-8", errors="ignore")
    lines = src.split("\n")
    file_core = bool(FILE_CORE_RE.search(src))
    probe_src, hdr, hdr_at, stats = build_probe(src, tactics)
    probe_dir = repo / ".lake" / "seamprobe"
    probe_dir.mkdir(parents=True, exist_ok=True)
    probe_path = probe_dir / rel.replace("/", "_")
    probe_path.write_text(probe_src, encoding="utf-8")
    env = dict(os.environ)
    env["PATH"] = f"{Path.home()}/.elan/bin:" + env.get("PATH", "")
    timed_out = False
    try:
        r = subprocess.run(["lake", "env", "lean", str(probe_path)], cwd=repo, capture_output=True, text=True,
                           timeout=timeout, env=env)
        out = r.stdout + r.stderr
    except subprocess.TimeoutExpired as e:
        out = ((e.stdout or b"").decode() if isinstance(e.stdout, bytes) else (e.stdout or "")) + \
              ((e.stderr or b"").decode() if isinstance(e.stderr, bytes) else (e.stderr or ""))
        timed_out = True
    seams = [(int(m.group(1)), m.group(2) or "tac") for m in SEAM_RE.finditer(out)]
    needs = {}
    for m in NEEDS_RE.finditer(out):
        ln = int(m.group(1))
        if m.group(2).startswith("NEEDS"):
            consts = [c.strip() for c in m.group(3).split(",") if c.strip()]
            needs[ln] = consts
        else:
            needs[ln] = m.group(2).split()[0]  # OK-IMPLICIT / FAIL-DEFAULT / NOT-CAPTURED / ELAB-FAIL / NOT-EQ
    errors = []
    for m in ERR_RE.finditer(out):
        ln = int(m.group(1))
        if ln > hdr_at:
            ln -= hdr
        errors.append((ln, m.group(3).strip()[:120]))
    decls = declarations(lines)
    prop = [d for d in decls if d["kind"] in PROBE_DECL_KINDS]

    def decl_at(ln):
        for d in prop:
            if d["start"] < ln <= d["end"]:
                return d
        return None

    for d in prop:
        d.update(seams=0, seam_kinds=Counter(), errors=0, needs_ours=0, needs_upstream=0, needs_unknown=0, consts=[])
    for ln, kind in seams:
        d = decl_at(ln)
        if d is None:
            continue
        d["seams"] += 1
        d["seam_kinds"][kind] += 1
        nd = needs.get(ln)
        if isinstance(nd, list):
            d["consts"].extend(nd)
            if any(c.startswith("CFT.") for c in nd):
                d["needs_ours"] += 1
            else:
                d["needs_upstream"] += 1
        else:
            d["needs_unknown"] += 1
    for ln, _ in errors:
        d = decl_at(ln)
        if d:
            d["errors"] += 1
    ok = [d for d in prop if d["errors"] == 0]
    seamed = [d for d in ok if d["seams"] > 0]
    rfl_api = [d for d in seamed if set(d["seam_kinds"]) == {"R"}]
    real = [d for d in seamed if d not in rfl_api]
    declared = [d for d in real if file_core or d["marker_core"] or d["marker_erw"] or d["marker_change"]]
    hidden = [d for d in real if d not in declared]
    const_counter = Counter(c for d in real for c in d["consts"])

    def row(d):
        return {"name": d["name"], "line": d["start"] + 1, "seams": d["seams"], "kinds": dict(d["seam_kinds"]),
                "needs_ours": d["needs_ours"], "needs_upstream": d["needs_upstream"], "needs_unknown": d["needs_unknown"],
                "consts": sorted(set(d["consts"]))[:12]}

    return {
        "module": rel, "lines": len(lines), "timed_out": timed_out, "wrap": stats,
        "prop_decls": len(prop), "probe_error_decls": len(prop) - len(ok), "probe_errors": len(errors),
        "uncovered_where_or_multiline_have": sum(1 for d in prop if d["has_where"]),
        "file_level_core_option": file_core,
        "seams": sum(d["seams"] for d in ok), "seam_kinds": dict(sum((d["seam_kinds"] for d in ok), Counter())),
        "decls_with_seams": len(seamed), "rfl_api_decls": len(rfl_api),
        "declared_decls": len(declared), "hidden_decls": len(hidden),
        "hidden_seams": sum(d["seams"] for d in hidden), "declared_seams": sum(d["seams"] for d in declared),
        "hidden_needs": {"ours": sum(d["needs_ours"] for d in hidden), "upstream": sum(d["needs_upstream"] for d in hidden),
                         "unknown": sum(d["needs_unknown"] for d in hidden)},
        "hidden": [row(d) for d in hidden], "declared": [row(d) for d in declared],
        "top_consts": const_counter.most_common(8), "first_errors": errors[:3],
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", required=True)
    ap.add_argument("--tactics", choices=TACTIC_SETS, default="closers")
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--timeout", type=int, default=1200)
    ap.add_argument("--out")
    ap.add_argument("files", nargs="+")
    a = ap.parse_args()
    repo = Path(a.repo).resolve()
    rels = [str(Path(f).resolve().relative_to(repo)) if Path(f).is_absolute() else f for f in a.files]
    results = []
    with ThreadPoolExecutor(max_workers=a.jobs) as ex:
        futs = {ex.submit(probe_module, repo, r, TACTIC_SETS[a.tactics], a.timeout): r for r in rels}
        for fut in as_completed(futs):
            r = fut.result()
            results.append(r)
            print(f"{r['module']:66} seams={r['seams']:4} hidden={r['hidden_decls']:3} declared={r['declared_decls']:3} "
                  f"rflapi={r['rfl_api_decls']:3} errdecls={r['probe_error_decls']:3}{' TIMEOUT' if r['timed_out'] else ''}",
                  file=sys.stderr, flush=True)
    results.sort(key=lambda r: r["module"])
    T = lambda k: sum(r[k] for r in results)
    lines = T("lines")
    consts = Counter()
    for r in results:
        for c, n in r["top_consts"]:
            consts[c] += n
    summary = {
        "tactics": a.tactics, "modules": len(results), "lines": lines,
        "prop_decls": T("prop_decls"), "probe_error_decls": T("probe_error_decls"), "probe_errors": T("probe_errors"),
        "timed_out": sum(r["timed_out"] for r in results),
        "wrap": dict(sum((Counter(r["wrap"]) for r in results), Counter())),
        "seams": T("seams"), "seam_kinds": dict(sum((Counter(r["seam_kinds"]) for r in results), Counter())),
        "decls_with_seams": T("decls_with_seams"), "rfl_api_decls": T("rfl_api_decls"),
        "declared_decls": T("declared_decls"), "hidden_decls": T("hidden_decls"),
        "declared_seams": T("declared_seams"), "hidden_seams": T("hidden_seams"),
        "hidden_needs": {k: sum(r["hidden_needs"][k] for r in results) for k in ("ours", "upstream", "unknown")},
        "hidden_decls_per_100_lines": round(100 * T("hidden_decls") / max(lines, 1), 3),
        "hidden_seams_per_100_lines": round(100 * T("hidden_seams") / max(lines, 1), 3),
        "top_unfolded_consts": consts.most_common(25),
    }
    print(json.dumps(summary, indent=1))
    if a.out:
        Path(a.out).write_text(json.dumps({"summary": summary, "modules": results}, indent=1))


if __name__ == "__main__":
    main()
