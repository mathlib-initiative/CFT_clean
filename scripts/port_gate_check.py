#!/usr/bin/env python3
"""Port-standard checks that need Python (called by scripts/port-gate.sh). Exit 1 on any failure.

  global-options <files…>       rule 1: no file-level set_option / attribute [-instance] / [local instance]
  sigdiff <ref> <files…>        rule 5: declaration signatures unchanged vs <ref>:<file>, modulo the
                                retirement map (tasks/sources/retirement_map.json)
  warnings <buildlog> <files…>  rule 5: zero linter warnings in changed files
  seams <seams.json> <files…>   rules 2-4: hidden `ours` = 0; every declared `ours` annotated; then, per
                                dashboard/port-gate.json `mode`:
                                  "count":   declared `ours` per 100 theorems <= slab budget (tasks/port-slabs.json)
                                  "attempt": every declared `ours` annotation carries an attempt record for
                                             each CFT definition it needs (tried / reason / evidence); no count cap
"""
import json, os, re, subprocess, sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent

def fail(msg):
    print("PORT GATE FAIL: " + msg); sys.exit(1)

SIG_NAME = re.compile(r'(?:private |protected |noncomputable |nonrec |scoped |local )*'
                      r'(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|axiom)'
                      r'\s+([^\s({\[:\u2983\u27e8]+)')

def sig_items(src: str) -> list[tuple[str, str]]:
    """Declarations of `src` in source order, as `(declared name, normalised signature)` pairs.
    The name is "" for anonymous declarations (`instance : Foo`)."""
    decl = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |nonrec |scoped |local )*'
                      r'(theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|axiom)\b', re.M)
    name_re = SIG_NAME
    lines = src.split("\n"); out = []
    for m in decl.finditer(src):
        # Start at the line of the declaration KEYWORD, not at the line of a preceding
        # attribute list: `@[implicit_reducible]` on a definition is the standard's own fix for
        # an `ours` seam (PORT_STANDARD.md rule 3 / §5), and it is not part of the statement.
        start = src.count("\n", 0, m.start(1)); buf = []
        for l in lines[start:start + 40]:
            s = l.split("--")[0]
            cut = re.search(r'(:=|\bwhere\b|\bby\b|^\s*\|)', s)
            if cut: buf.append(s[:cut.start()]); break
            buf.append(s)
        sig = " ".join(" ".join(buf).split())
        # Attributes are not part of a statement, and PORT_STANDARD §5 licenses adding
        # `@[implicit_reducible]` to a transparent wrapper; normalise them away so that a
        # tag is not reported as a signature change.
        sig = re.sub(r'^(?:@\[[^\]]*\]\s*)+', '', sig)
        if sig:
            nm = name_re.match(sig)
            out.append((nm.group(1) if nm else "", sig))
    return out

def sig_set(src: str) -> set[str]:
    return {sig for _, sig in sig_items(src)}

def declares_public(src: str, name: str) -> bool:
    """Does `src` declare `name` (last dotted component) as a NON-private top-level declaration?"""
    short = name.split(".")[-1]
    return re.search(r'^(?:@\[[^\]]*\]\s*)?(?:protected |noncomputable |nonrec |scoped |local )*'
                     r'(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|alias)\s+'
                     + re.escape(short) + r"(?![\w'])", src, re.M) is not None

def public_home(name: str, exclude: str) -> str | None:
    """The first CFT module other than `exclude` that declares `name` publicly, if any."""
    for p in sorted((REPO / "CFT").rglob("*.lean")):
        rel = p.relative_to(REPO).as_posix()
        if rel == exclude: continue
        if declares_public(p.read_text(encoding="utf-8", errors="ignore"), name): return rel
    return None

def verbatim_home(sig: str, name: str, exclude: str) -> str | None:
    """The first CFT module other than `exclude` that declares `name` publicly with the
    byte-identical normalised signature `sig`, if any (i.e. the declaration MOVED there)."""
    for p in sorted((REPO / "CFT").rglob("*.lean")):
        rel = p.relative_to(REPO).as_posix()
        if rel == exclude: continue
        text = p.read_text(encoding="utf-8", errors="ignore")
        if declares_public(text, name) and sig in sig_set(text): return rel
    return None

def declares(src: str, name: str) -> bool:
    """Does `src` declare `name` (or its last dotted component) as a top-level declaration?"""
    short = name.split(".")[-1]
    return re.search(r'^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |nonrec |scoped |local )*'
                     r'(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|alias)\s+'
                     + re.escape(short) + r"(?![\w'])", src, re.M) is not None

def cmd_global(files):
    bad = []
    for f in files:
        for i, l in enumerate(Path(f).read_text(encoding="utf-8", errors="ignore").split("\n"), 1):
            if re.match(r"^set_option\s", l) and not re.search(r"\sin(\s+--.*)?\s*$", l):
                bad.append(f"{f}:{i}: file-level {l.strip()[:80]}")
            if re.match(r"^attribute\s*\[\s*(-instance|local instance|-simp|local simp)", l):
                bad.append(f"{f}:{i}: file-level {l.strip()[:80]}")
    if bad: fail("file-level options/attributes (rule 1):\n  " + "\n  ".join(bad))
    print(f"   rule 1 OK: no file-level options in {len(files)} file(s)")

def show(rev, path):
    """`git show rev:path`, or None when the file does not exist at that revision."""
    r = subprocess.run(["git", "show", f"{rev}:{path}"], capture_output=True, text=True)
    return r.stdout if r.returncode == 0 else None

def cmd_sigdiff(ref, files):
    rmap_all = json.load(open(REPO / "tasks/sources/retirement_map.json"))
    rmap = {r["removed"]: r["replacement"] for r in rmap_all
            if r.get("replacement") and "," not in r["replacement"] and "*" not in r["replacement"]}
    # Every retirement-map key, replacement or not: a retired declaration is *expected* to be
    # absent from this repository, so the source's own `def`/`theorem` of a retired name must not
    # be reported as a removed statement (its consumers are covered by the rewrite below).
    retired = {r["removed"] for r in rmap_all if r.get("removed")}

    def source_sigs(src: str, cur_text: str, f: str) -> set[str]:
        """The signatures `ref:f` expects of `f`, modulo the retirement map."""
        names = [n for n, _ in sig_items(src)]
        for a, b in rmap.items():
            # A retired name is NOT retired for a module that declares a homonym of its own:
            # when both `port-source` and the ported module declare the name, every occurrence
            # inside the module resolves to that module's own live declaration, and applying
            # the entry would rename a declaration of the module being ported -- exactly the
            # statement change this check exists to forbid.  Example: the retired thin alias
            # `CFT.ProfiniteCohomology.fixedRep` vs. the homonymous, argument-swapped
            # `abbrev fixedRep N M := M.quotientToInvariants N` that
            # CFT/ClassFormations/RelativeInflation.lean declares and uses itself (the
            # substitution would even produce the ill-typed `Rep.quotientToInvariants N M`).
            # Requiring the declaration on BOTH sides keeps this narrow: a module that really
            # did give the name up (its declaring module, e.g. FiniteLayers.lean for
            # `fixedRep`) still has the entry applied to its references, as before.  Skipping
            # is also the conservative direction -- `port-source`'s own spelling stays the
            # expectation, so no signature the entry would have accepted becomes acceptable.
            if declares(src, a) and declares(cur_text, a):
                continue
            src = re.sub(r"(?<![\w.])" + re.escape(a) + r"(?![\w'])", b, src)
        items = sig_items(src)
        # The rewrite is name-for-name and never changes the declaration structure, so the two
        # parses line up; if they ever do not, keep every signature (fail closed).
        if len(names) != len(items): names = [""] * len(items)
        # The *declaration* of a retired name is expected to be gone from this repository (its
        # references are covered by the rewrite above), so do not report it as a removed
        # statement.  Narrow on purpose: only when the ported module no longer declares the name
        # at all -- if it still declares a homonym (the `declares(src, a) and declares(cur, a)`
        # case above), the two signatures are compared as usual.
        skipped = [(n, s) for n, (_, s) in zip(names, items)
                   if n and (n in retired or n.rsplit(".", 1)[-1] in retired)
                   and not declares(cur_text, n)]
        for n, _ in skipped:
            print(f"   ({f}: skipping the source declaration of the retired `{n}` — see tasks/sources/retirement_map.json)")
        return {s for n, (_, s) in zip(names, items) if (n, s) not in skipped}

    # Which revision is the statement specification for a given file?
    #
    #   * A file that does NOT exist at the integration baseline is being ported by this PR: its
    #     statements must be `port-source`'s, modulo the retirement map. Charge `port-source - worktree`.
    #   * A file that DOES exist at the baseline is an already-landed `CFT_clean` module. Those 164
    #     Foundations modules never came from `port-source` and legitimately differ from it (the
    #     Route-P `[Fintype] -> [Finite]` generalisations, the bump rewrites, …), so `port-source`
    #     is not their specification — the baseline is. Charge `baseline - worktree`: this PR may
    #     not drop or restate anything that is in the integration branch, whether or not that
    #     declaration already diverged from `port-source`. The `port-source` delta of such a file is
    #     printed for information only (`~` lines).
    #
    # scripts/port-gate.sh already splits the changed files and calls this command twice (new files
    # against `port-source`, pre-existing ones against the merge base); `PORT_GATE_BASE` makes the
    # same policy hold for a hand-run `sigdiff port-source <all files>`, and the two agree: with
    # `ref` = the base, both branches compare the base against the worktree.
    base = os.environ.get("PORT_GATE_BASE", "")
    total = 0
    for f in files:
        src = show(ref, f)
        cur_text = Path(f).read_text(encoding="utf-8", errors="ignore")
        cur = sig_set(cur_text)
        base_src = show(base, f) if base else None
        if base_src is not None:
            base_sigs = sig_set(base_src)
            gone = sorted(base_sigs - cur); new = sorted(cur - base_sigs)
            spec = f"the integration baseline {base[:12]}"
            if src is not None:
                pre = sorted(source_sigs(src, cur_text, f) - base_sigs)
                if pre:
                    print(f"   {f}: {len(pre)} pre-existing divergence(s) from {ref} (landed module, "
                          f"already so at the baseline; informational, this PR is judged against it):")
                    for s in pre[:6]: print("      ~ " + s[:150])
        else:
            if src is None:
                print(f"   (new module, no source to compare: {f})"); continue
            a = source_sigs(src, cur_text, f)
            gone = sorted(a - cur); new = sorted(cur - a)
            spec = ref
        # A `private`, file-local helper that has MOVED to another module is proof
        # infrastructure, not a statement: it is invisible outside its own file, so removing it
        # cannot weaken, delete or re-hypothesise anything the library states -- the public
        # declarations of both files are still compared here as usual.  Narrow on purpose: the
        # removal is excused only when some *other* CFT module now declares the same name
        # publicly (the move), and the destination is printed so a reviewer can check it.
        # Case that needs this: the `rfl`-API lemmas `contCochainPost_val` /
        # `mem_contCochainSubmodule`, restated `private`ly in CFT/ProfiniteCup/ContinuousDelta.lean
        # because their defining module was not editable then, and now public in
        # CFT/ProfiniteCohomology/ContinuousCochain.lean (task
        # port-profinitecohomology-contcochain-api).
        for s in list(gone):
            if not s.startswith("private "): continue
            nm = SIG_NAME.match(s)
            home = public_home(nm.group(1), f) if nm else None
            if home:
                gone.remove(s)
                print(f"   ({f}: skipping the removed private helper `{nm.group(1)}` — "
                      f"now declared publicly in {home})")
        # A declaration that MOVED *verbatim* to another CFT module is not a statement change:
        # the library still states exactly the same thing, under the same name, from another
        # (here: earlier) module.  Narrow on purpose: the removal is excused only when some
        # other CFT module declares the same name publicly AND its normalised signature is
        # byte-identical to the one removed here, so nothing can be weakened, re-hypothesised
        # or dropped by the move; the destination is printed so a reviewer can check it.
        # Case that needs this: the `rfl`-API lemmas `fixedIncl_hom_toLinearMap` /
        # `resFunctor_map_fixedIncl_hom_toLinearMap` (this repository's own API, absent from
        # `port-source`), moved from CFT/ProfiniteCohomology/ContinuousCochain.lean next to the
        # definition they unfold, in CFT/ProfiniteCohomology/FiniteLayers.lean, together with
        # the `@[implicit_reducible]` tag on `fixedIncl` (PORT_STANDARD.md §5: the tag goes in
        # the defining module; task port-profinitecohomology-contcochain-api-1).
        for s in list(gone):
            nm = SIG_NAME.match(s)
            home = verbatim_home(s, nm.group(1), f) if nm else None
            if home:
                gone.remove(s)
                print(f"   ({f}: skipping the removed `{nm.group(1)}` — moved verbatim, same "
                      f"signature, to {home})")
        if gone:
            total += len(gone)
            print(f"   {f}: {len(gone)} signature(s) changed or removed vs {spec} (modulo retirement map):")
            for s in gone[:6]: print("      - " + s[:150])
            for s in new[:6]: print("      + " + s[:150])
    if total: fail(f"{total} statement(s) differ from their specification (rule 5). A legitimate rename goes into tasks/sources/retirement_map.json with a TechDebt reference.")
    print(f"   rule 5 OK: statements preserved in {len(files)} file(s)")

def cmd_warnings(log, files):
    text = Path(log).read_text(encoding="utf-8", errors="ignore")
    # Lean 4.35 prints the sorry warning with backticks ("declaration uses `sorry`"); the
    # licensed-sorry exemption must match either quoting (the census above is the sorry gate).
    sorry_warn = re.compile(r"declaration uses [`']sorry[`']")
    bad = [l for l in text.split("\n") if l.startswith("warning:") and any(("warning: " + f + ":") in l for f in files)
           and not sorry_warn.search(l)]
    if bad: fail(f"{len(bad)} linter warning(s) in changed files (rule 5):\n  " + "\n  ".join(b[:160] for b in bad[:10]))
    print("   rule 5 OK: 0 warnings in changed files")

RFL = ("rfl", "by rfl", "Iso.refl _", ".rfl", "Iff.rfl", "HEq.rfl", "le_rfl", "(rfl)")

sys.path.insert(0, str(REPO / "dashboard/tools"))
from seamcheck import DECL_RE, attached_block          # noqa: E402  (one source-marker parser, not two)

def decl_block(src: str, short: str) -> str | None:
    """The source text of the top-level declaration named `short` (its attached docstring /
    marker block included), or None when the file does not contain exactly one such declaration."""
    lines = src.split("\n")
    decls = []
    for i, l in enumerate(lines):
        m = DECL_RE.match(l)
        if m and not l.startswith((" ", "\t")) and m.group(2):
            decls.append((i, m.group(2)))
    hits = [k for k, (_, nm) in enumerate(decls) if nm.split(".")[-1] == short]
    if len(hits) != 1: return None
    k = hits[0]
    start, _ = attached_block(lines, decls[k][0])
    end = attached_block(lines, decls[k + 1][0])[0] if k + 1 < len(decls) else len(lines)
    return "\n".join(lines[start:max(end, decls[k][0] + 1)]).strip()

def load_ledger():
    """Per-definition verdicts: dashboard/definitions/<Fully.Qualified.Name>.json (one file per definition, so
    parallel chunks never conflict) merged over the legacy dashboard/definitions.json dict."""
    ledger = {}
    legacy = REPO / "dashboard/definitions.json"
    if legacy.exists():
        ledger.update({k: v for k, v in json.load(open(legacy)).items() if not k.startswith("_")})
    for f in sorted((REPO / "dashboard/definitions").glob("*.json")):
        try: d = json.load(open(f))
        except Exception as e: fail(f"unreadable verdict file {f.name}: {e}"); continue
        if isinstance(d, dict) and "verdict" in d: ledger[d.get("definition") or f.stem] = d
        elif isinstance(d, dict): ledger.update({k: v for k, v in d.items() if not k.startswith("_")})
    return ledger

def cmd_seams(seams_json, files):
    d = json.load(open(seams_json))
    conv = set(json.load(open(REPO / "dashboard/convention.json"))["constants"])
    cfg = json.load(open(REPO / "dashboard/port-gate.json")) if (REPO / "dashboard/port-gate.json").exists() else {"mode": "count"}
    slabs = json.load(open(REPO / "tasks/port-slabs.json")); ann = json.load(open(REPO / "dashboard/annotations.json"))
    ledger = load_ledger()
    bl = REPO / "dashboard/seam-baseline.json"
    baseline = json.load(open(bl)).get("modules", {}) if bl.exists() else {}   # pre-existing hidden seams of modules already here
    base = os.environ.get("PORT_GATE_BASE", "")
    inherited = 0
    mods = [f[:-5].replace("/", ".") for f in files]
    budget = min([slabs[m]["budget"] for m in mods if m in slabs] or [10])
    hidden, unannotated, bad_attempt, declared, theorems = [], [], [], [], 0
    for m in d["modules"]:
        theorems += m["ok"] + m["fail"]
        p = Path(m["module"].replace(".", "/") + ".lean")
        src = p.read_text(encoding="utf-8", errors="ignore") if p.exists() else ""
        # A declaration this PR did not write is this PR's problem only if the PR changed it.
        # `dashboard/seam-baseline.json` says this for the 80 pre-port modules by name; the same
        # judgement, computed instead of listed, is what keeps every already-landed module green
        # when the seam classifier itself is corrected (2026-10-01: `erw`/`change` stopped counting
        # as declarations and markers across a docstring started counting). A seam whose
        # declaration is byte-identical to the merge base is inherited debt: the dashboard tracks
        # it, this PR is not charged for it.
        base_src = show(base, str(p)) if base else None
        for f in m["fails"]:
            if not f.get("captured"): continue
            res = set(f.get("needs") or []) - conv
            ours = sorted(c for c in res if (c.startswith("CFT.") or c.startswith("_private.CFT.")))
            if not ours: continue                                    # convention / upstream: not budgeted
            short = f["name"].split(".")[-1]
            body = re.search(r"(theorem|lemma)\s+" + re.escape(short) + r"\b.*?:=\s*(.{0,20})", src, re.S)
            if body and body.group(2).strip().split("\n")[0].strip() in RFL: continue   # definitional API lemma
            # Inherited debt (rule 2): tracked by the dashboard, not charged to the PR that happens
            # to touch the module.  Checked BEFORE `declared`: since the marker fix of 2026-10-01
            # (seamcheck attaches a `set_option … in` across the docstring) a baselined seam that
            # always carried a marker is now correctly seen as *declared*, and demanding its
            # annotation from the next PR to touch the module would turn inherited debt into a
            # blocker — the opposite of what the baseline is for.
            if short in baseline.get(m["module"], []): continue
            if base_src is not None:
                here = decl_block(src, short)
                if here is not None and here == decl_block(base_src, short):
                    inherited += 1; continue
            if not f["declared"]:
                hidden.append((m["module"], short, ours)); continue
            declared.append((m["module"], short))
            keys = [k for k in ann if k.startswith(m["module"] + "::") and (k.endswith("::" + short) or ("::" + short + "::") in k)]
            entries = [ann[k] for k in keys if isinstance(ann[k], dict) and ann[k].get("cause") in ("construction", "upstream", "perf")]
            if not entries:
                unannotated.append((m["module"], short)); continue
            if cfg.get("mode") == "attempt":
                # every CFT definition the proof needs must have a complete verdict in the ledger
                # (or, as a fallback, an attempt record inline in this annotation)
                e = entries[0]
                inline = {t.get("definition") for t in (e.get("tried") or []) if isinstance(t, dict) and t.get("outcome") and t.get("evidence")}
                def complete(defn):
                    v = ledger.get(defn)
                    if isinstance(v, dict) and v.get("verdict") in ("tagged", "api-lemma", "restructured"): return True
                    if isinstance(v, dict) and v.get("verdict") == "deferred": return bool(v.get("task")) and bool(v.get("tried"))
                    if isinstance(v, dict) and v.get("verdict") == "difficult":
                        return bool(v.get("tried")) and bool(v.get("reason")) and all(t.get("outcome") and t.get("evidence") for t in v["tried"] if isinstance(t, dict))
                    return defn in inline and bool(e.get("reason"))
                missing = [c for c in ours if not complete(c)]
                if missing:
                    bad_attempt.append((m["module"], short, missing))
    print(f"   seams: {theorems} theorems in {len(d['modules'])} module(s); hidden ours {len(hidden)}; "
          f"declared ours {len(declared)}; inherited (unchanged vs base) {inherited}; mode {cfg.get('mode')}")
    if hidden:
        fail("hidden `ours` seams (rule 2) — remove at the definition (@[implicit_reducible] on a transparent wrapper, or an API lemma), or mark the theorem and annotate it:\n  "
             + "\n  ".join(f"{m}::{t}  needs {c}" for m, t, c in hidden[:20]))
    if unannotated:
        fail("declared `ours` seams without an annotation (rule 2): add dashboard/annotations.json entries (cause construction|upstream|perf):\n  "
             + "\n  ".join(f"{m}::{t}" for m, t in unannotated[:20]))
    if cfg.get("mode") == "attempt":
        if bad_attempt:
            fail("declared `ours` seams whose definitions have no complete verdict (rule 3, attempt mode): each CFT definition in `needs` needs a dashboard/definitions.json entry — tagged | api-lemma | restructured, deferred (+task), or difficult with tried[{fix,outcome,evidence}] + reason:\n  "
                 + "\n  ".join(f"{m}::{t}  missing for {c}" for m, t, c in bad_attempt[:20]))
    elif theorems and 100 * len(declared) / theorems > budget:
        fail(f"declared `ours` seams {len(declared)} exceed the slab budget {budget} per 100 theorems over {theorems} theorems (rule 3, count mode).")
    print("   rules 2-4 OK")

if __name__ == "__main__":
    sub, args = sys.argv[1], sys.argv[2:]
    {"global-options": lambda: cmd_global(args), "sigdiff": lambda: cmd_sigdiff(args[0], args[1:]),
     "warnings": lambda: cmd_warnings(args[0], args[1:]), "seams": lambda: cmd_seams(args[0], args[1:])}[sub]()
