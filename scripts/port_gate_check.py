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
                                a `--upstream superset-ours` row it would charge on an unminimised `needs_ours`
                                is first re-measured in `min` mode (scripts/seamprobe.py; needs the build)
"""
import functools, json, os, re, subprocess, sys, time
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent

def fail(msg):
    print("PORT GATE FAIL: " + msg); sys.exit(1)

SIG_NAME = re.compile(r'(?:private |protected |noncomputable |nonrec |scoped |local )*'
                      r'(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|axiom)'
                      r'\s+([^\s({\[:\u2983\u27e8]+)')

# Comment stripping is `scripts/sorry_check.py`'s `strip_comments` (single source of truth: nested
# `/- -/` blocks, strings, char literals, guillemet identifiers, raw strings; line structure and
# columns preserved).  `port-gate.sh` runs this script as `python3 scripts/port_gate_check.py`, so
# its own directory is on `sys.path`; the tests import it the same way.
sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(1, str(Path(__file__).resolve().parent.parent / "dashboard/tools"))   # seamcheck (attached_block)
from sorry_check import strip_comments  # noqa: E402

@functools.lru_cache(maxsize=4096)
def _code_views(src: str) -> tuple[str, str]:
    """Two comment-free views of `src`, line- and column-aligned with it and with each other:
    `code` -- comments AND literal contents blanked (where to look for keywords, `:=`, `where`, `by`);
    `text` -- comments blanked, literals kept (what a signature reads, so a statement that contains a
    string or char literal still shows a change to it).  Both block comments (docstrings, `/-! -/`
    module docs, nested `/- -/`) and `--` line comments go: a prose line that happens to begin with
    `lemma`/`def`/`theorem` is not a declaration (task port-gate-sigitems-docstring), and comment
    text inside a statement is not part of it."""
    code = strip_comments(src).split("\n")
    text = strip_comments(src, keep_literals=True).split("\n")
    for k, line in enumerate(code):
        # In `code` every surviving `--` opens a real line comment (`"--"`, `'-'`, `«a--b»` and
        # block-comment contents are already blank there); cut both views at the same column.
        j = line.find("--")
        if j >= 0:
            code[k] = line[:j]; text[k] = text[k][:j]
    return "\n".join(code), "\n".join(text)

def code_only(src: str) -> str:
    """`src` with every comment and literal content blanked (line structure kept)."""
    return _code_views(src)[0]

_DECL_RE = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |nonrec |scoped |local )*'
                      r'(theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|axiom)\b', re.M)

def sig_items(src: str) -> list[tuple[str, str]]:
    """Declarations of `src` in source order, as `(declared name, normalised signature)` pairs.
    The name is "" for anonymous declarations (`instance : Foo`)."""
    name_re = SIG_NAME
    # Declaration keywords are found in code only: a docstring or `--` line that happens to begin
    # with `class`/`instance`/`def`/`lemma` ("lemma. -/", "class over the positive-part …") is not
    # a declaration.  Read as one, its 40-line "signature" window swallowed the next real
    # declarations, and rewording the prose failed rule 5 with a phantom "signature removed"
    # (task port-gate-sigitems-docstring; regression test scripts/test_port_gate_sigitems.py).
    code, text = _code_views(src)
    code_lines = code.split("\n"); text_lines = text.split("\n"); out = []
    for m in _DECL_RE.finditer(code):
        # Start at the line of the declaration KEYWORD, not at the line of a preceding
        # attribute list: `@[implicit_reducible]` on a definition is the standard's own fix for
        # an `ours` seam (PORT_STANDARD.md rule 3 / §5), and it is not part of the statement.
        start = code.count("\n", 0, m.start(1)); buf = []
        for c, l in zip(code_lines[start:start + 40], text_lines[start:start + 40]):
            cut = re.search(r'(:=|\bwhere\b|\bby\b|^\s*\|)', c)
            if cut: buf.append(l[:cut.start()]); break
            buf.append(l)
        sig = " ".join(" ".join(buf).split())
        # Attributes are not part of a statement, and PORT_STANDARD §5 licenses adding
        # `@[implicit_reducible]` to a transparent wrapper; normalise them away so that a
        # tag is not reported as a signature change.
        sig = re.sub(r'^(?:@\[[^\]]*\]\s*)+', '', sig)
        if sig:
            nm = name_re.match(sig)
            out.append((nm.group(1) if nm else "", sig))
    return out

def _decl_search(pat: re.Pattern, src: str) -> bool:
    """Does the line-anchored declaration pattern `pat` match `src` outside comments?  The raw text
    is tried first (blanking comments can only remove a line-start match, never create one), so the
    stripping cost is paid only by files that might declare the name."""
    return pat.search(src) is not None and pat.search(_code_views(src)[1]) is not None

def sig_set(src: str) -> set[str]:
    return {sig for _, sig in sig_items(src)}

def declares_public(src: str, name: str) -> bool:
    """Does `src` declare `name` (last dotted component) as a NON-private top-level declaration?
    The declared token may carry an explicit namespace prefix (`theorem _root_.CFT.X.foo`): a
    verbatim move of such a declaration keeps its dotted token in the signature, so the
    destination must be recognised as declaring it (task port-debt-foundations-shapiro-1-1)."""
    short = name.split(".")[-1]
    pat = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:protected |noncomputable |nonrec |scoped |local )*'
                     r'(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|alias)\s+'
                     r"(?:[\w'«»]+\.)*" + re.escape(short) + r"(?![\w'])", re.M)
    return _decl_search(pat, src)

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
    pat = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |nonrec |scoped |local )*'
                     r'(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|alias)\s+'
                     r"(?:[\w'.]+\.)?" + re.escape(short) + r"(?![\w'])", re.M)
    return _decl_search(pat, src)

FILE_LEVEL_RE = (re.compile(r"^set_option\s"), re.compile(r"^attribute\s*\[\s*(-instance|local instance|-simp|local simp)"))
def file_level_lines(text):
    out = []
    for i, l in enumerate(text.split("\n"), 1):
        if FILE_LEVEL_RE[0].match(l) and not re.search(r"\sin(\s+--.*)?\s*$", l): out.append((i, l.strip()))
        elif FILE_LEVEL_RE[1].match(l): out.append((i, l.strip()))
    return out

def cmd_global(files):
    """Rule 1. A file that already exists at the merge base (PORT_GATE_BASE) is judged on the file-level
    lines this PR ADDS: its inherited ones are debt the dashboard tracks, not a reason to block a tag."""
    base = os.environ.get("PORT_GATE_BASE", "")
    bad = []; inherited = 0
    for f in files:
        cur = file_level_lines(Path(f).read_text(encoding="utf-8", errors="ignore"))
        base_src = show(base, f) if base else None
        base_lines = {l for _, l in file_level_lines(base_src)} if base_src is not None else set()
        for i, l in cur:
            if l in base_lines: inherited += 1; continue
            bad.append(f"{f}:{i}: file-level {l[:80]}")
    if bad: fail("file-level options/attributes added by this PR (rule 1):\n  " + "\n  ".join(bad))
    print(f"   rule 1 OK: no file-level options added in {len(files)} file(s)" + (f" ({inherited} inherited line(s) in pre-existing files, tracked by the dashboard)" if inherited else ""))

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
    # Reshaped subsystem (Edison's ruling 2026-09-30, PORT_STANDARD rule 5): modules whose statement
    # specification is `port-source` modulo the correspondence table of tasks/sources/CONTCOHOM_TOPREP.md §2.
    rj = REPO / "tasks/sources/reshaped_modules.json"
    rmod = json.load(open(rj)) if rj.exists() else {}
    reshaped = rmod.get("modules", {}) or {}
    new_ok = rmod.get("new_modules", {}) or {}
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
                # No `port-source` counterpart. Upstream-staging files live under CFT/ForMathlib/; any other
                # new CFT/ module must be recorded (path -> reason) under `new_modules` in
                # tasks/sources/reshaped_modules.json, so that a reshaped deliverable cannot dodge rule 5
                # by changing its module name (Edison's ruling 2026-09-30).
                if f.startswith("CFT/ForMathlib/") or f == "CFT/ForMathlib.lean":
                    print(f"   (new upstream-staging module, no source to compare: {f})"); continue
                if f in new_ok:
                    print(f"   (new module recorded in tasks/sources/reshaped_modules.json new_modules — {new_ok[f]}: {f})"); continue
                if not f.startswith("CFT/"):
                    print(f"   (new module, no source to compare: {f})"); continue
                total += 1
                print(f"   {f}: NEW CFT module with no port-source counterpart (rule 5). A ported module keeps its "
                      f"port-source path; a genuinely new module needs an entry under `new_modules` in "
                      f"tasks/sources/reshaped_modules.json (path -> reason, checked by the reviewer); upstream-staging "
                      f"files go under CFT/ForMathlib/.")
                continue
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
        if f in reshaped and base_src is None:
            # Reshaped subsystem: the specification is `port-source` modulo the correspondence table, so a
            # changed statement is not a failure here -- it is printed for the reviewer, who checks it against
            # the table (names, hypotheses and content preserved). What DOES fail: a declaration of the source
            # module that is gone without being recorded as dropped (a duplicate of upstream), or porting a
            # module the ruling retired outright.
            entry = reshaped[f]
            if entry.get("retired"):
                total += 1
                print(f"   {f}: RETIRED module ({entry.get('note', '')}) -- it must not be ported; its names go "
                      f"through tasks/sources/retirement_map.json")
                continue
            dropped = entry.get("dropped", {}) or {}
            prefixes = tuple(entry.get("dropped_prefixes", []) or [])
            src_names = [n for n, _ in sig_items(src) if n]
            def _short(n): return n.rsplit(".", 1)[-1]
            def _recorded(n): return n in dropped or _short(n) in dropped or bool(prefixes and (n.startswith(prefixes) or _short(n).startswith(prefixes)))
            missing = [n for n in src_names if not declares(cur_text, n) and n not in retired and _short(n) not in retired and not _recorded(n)]
            recorded = [n for n in src_names if not declares(cur_text, n) and _recorded(n)]
            print(f"   {f}: RESHAPED (tasks/sources/reshaped_modules.json -- {entry.get('ruling', '')}; table {entry.get('table', '')}):")
            print(f"      {len(gone)} statement(s) differ from {spec}; the reviewer checks each against the table:")
            for s_ in gone[:40]: print("      - " + s_[:170])
            for s_ in new[:40]: print("      + " + s_[:170])
            if recorded:
                print(f"      {len(recorded)} declaration(s) dropped as recorded (duplicates of upstream / no consumer): "
                      + ", ".join(recorded[:25]) + (" ..." if len(recorded) > 25 else ""))
            if missing:
                total += len(missing)
                print(f"      {len(missing)} declaration(s) of {ref}:{f} are GONE and NOT recorded: "
                      + ", ".join(missing[:25]) + (" ..." if len(missing) > 25 else ""))
                print(f"      A reshaped declaration keeps its name. A deleted one is recorded under this module's `dropped` "
                      f"(name -> why: duplicate of which Mathlib declaration / no consumer) or `dropped_prefixes` in "
                      f"tasks/sources/reshaped_modules.json.")
            continue
        if gone:
            total += len(gone)
            print(f"   {f}: {len(gone)} signature(s) changed or removed vs {spec} (modulo retirement map):")
            for s in gone[:6]: print("      - " + s[:150])
            for s in new[:6]: print("      + " + s[:150])
    if total: fail(f"{total} statement(s) differ from their specification (rule 5). A legitimate rename goes into tasks/sources/retirement_map.json with a TechDebt reference; the reshaped continuous-cohomology subsystem is governed by tasks/sources/reshaped_modules.json (Edison's ruling 2026-09-30).")
    print(f"   rule 5 OK: statements preserved in {len(files)} file(s)")

def cmd_warnings(log, files):
    text = Path(log).read_text(encoding="utf-8", errors="ignore")
    # Lean 4.35 prints the sorry warning with backticks ("declaration uses `sorry`"); the
    # licensed-sorry exemption must match either quoting (the census above is the sorry gate).
    sorry_warn = re.compile(r"declaration uses [`']sorry[`']")
    warns = [l for l in text.split("\n") if l.startswith("warning:") and any(("warning: " + f + ":") in l for f in files)]
    bad = [l for l in warns if not sorry_warn.search(l)]
    if bad: fail(f"{len(bad)} linter warning(s) in changed files (rule 5):\n  " + "\n  ".join(b[:160] for b in bad[:10]))
    # The sorry warning is exempt only where the census saw a sorry. Lean emits it for every declaration whose
    # value contains `sorryAx` -- spelled `sorry`, `admit`, `stop`, `sorryAx`, or produced by a macro/elab --
    # so a changed file that WARNS while the census found NO `sorry` token in it holds a hole the census cannot
    # see. (Per-file presence, not a count or a position: one `sorry` can warn more than once -- a well-founded
    # `def` with `have ... := sorry` warned three times, at the `have` -- so counts and lines do not match.)
    from sorry_check import census as sorry_census  # scripts/ is sys.path[0] when run as a script
    seen = {o["file"] for o in sorry_census()[1]}
    hidden = [l for l in warns if sorry_warn.search(l) and not any(("warning: " + f + ":") in l for f in seen)]
    if hidden: fail(f"{len(hidden)} `declaration uses sorry` warning(s) in changed file(s) where scripts/sorry_check.py "
                    "found no `sorry` (rule 5) -- an `admit`/`stop`/`sorryAx`, or a macro expanding to one, is holing a "
                    "proof out; spell it `sorry -- proof: <task-id>` or prove it:\n  " + "\n  ".join(h[:160] for h in hidden[:10]))
    print("   rule 5 OK: 0 warnings in changed files")

RFL = ("rfl", "by rfl", "Iso.refl _", ".rfl", "Iff.rfl", "HEq.rfl", "le_rfl", "(rfl)")

DECL_START = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |nonrec |scoped )*(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|axiom|example|end|section|namespace|open|variable|omit|include|universe|set_option|attribute|#)", re.M)
def decl_block(text, short):
    """The source block of declaration `short`: from its keyword line to the next top-level command.

    `instance`/`def`/`abbrev` are included, not just `theorem`/`lemma`: seamcheck checks every
    Prop-typed constant, so a *named* instance can carry a seam, and with the keyword missing here
    `inherited_theorem` returned False for it and the gate charged a pre-existing seam to a PR that
    had not touched it (measured 2026-09-30 on `CFT.ProfiniteCohomology.Deflation`: 2 of its 26
    inherited hidden `ours` seams are named instances — `coinflationHomology_bot_isIso`,
    `modifiedHomologyZeroToHomologyZero_mono`).  An *anonymous* instance still has no source block,
    so it can only be exempted by listing it in `dashboard/seam-baseline.json`."""
    b = decl_blocks(text, short)
    return b[0] if b else None

def decl_name_re(short):
    """`short` as a declaration name: optionally dotted-prefixed (`theorem Foo.bar` declares `bar` of
    `CFT.X.Foo.bar`) and followed by no name character.  `re.escape(short) + r"\b"` found neither
    `theorem Foo.bar` nor any name ending in `'` (`\b` needs a word character after `'`), so their
    inherited seams were charged to the PR (measured 2026-10 on CFT.Foundations.Corestriction
    `corCochainMap_eq_corCochainMap'`, CompleteResolutionUniqueness `CompleteResolution.homologyIso_*`),
    and `foo` matched inside `foo'`."""
    return r"(?:[\w'.]+\.)?" + re.escape(short) + r"(?![\w'.])"

def decl_blocks(text, short):
    """Every source block declaring `short` (two namespaces may each declare one)."""
    out = []
    for m in re.finditer(r"^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |nonrec |scoped )*(?:theorem|lemma|instance|def|abbrev)\s+" + decl_name_re(short), text, re.M):
        nxt = DECL_START.search(text, m.end())
        out.append(" ".join(text[m.start(): nxt.start() if nxt else len(text)].split()))
    return out

def decl_preambles(text, short):
    """For every block of `decl_blocks(text, short)` (same order), the CODE lines Lean attaches to it from
    above -- `set_option … in`, `open … in`, `omit … in`, `attribute [...] in`, `@[...]` lines, lone
    modifiers -- found by seamcheck's own upward walk (`attached_block`: over blank lines, `--` comments,
    docstrings and block comments), whitespace-normalised.  Docstrings and comments are walked over but NOT
    returned, as seamcheck does not read markers from prose: a comment- or docstring-only edit above a
    theorem leaves it inherited (the choice is deliberate -- prose cannot change what the checker
    measures), while adding, removing or editing any attached `… in` line does not (task
    port-slab-14-finalize-1, gap 1)."""
    import seamcheck  # dashboard/tools; imported lazily so the sigdiff/warnings subcommands do not need it
    lines = text.split("\n")
    out = []
    for m in re.finditer(r"^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |nonrec |scoped )*(?:theorem|lemma|instance|def|abbrev)\s+" + decl_name_re(short), text, re.M):
        start = text.count("\n", 0, m.start())
        _, code = seamcheck.attached_block(lines, start)
        out.append([" ".join(l.split()) for l in code.split("\n") if l.strip()])
    return out

def inherited_theorem(base_src, cur_src, short):
    """A theorem whose text is byte-identical (modulo whitespace) to the merge-base version cannot have gained
    a seam from this PR: whatever the checker finds on it is inherited debt.  When several declarations share
    the short name, all of them must be unchanged (the checker's row does not say which one it measured).

    "Its text" includes the attached preamble (`decl_preambles`): `decl_blocks` starts at the keyword line,
    so deleting the `set_option backward.isDefEq.respectTransparency false in` (or any `… in`) above an
    unchanged theorem turned a declared row into a hidden one that rule 2 still skipped as inherited
    (task port-slab-14-finalize-1; slab 14 had 27 theorems that lost a marker, and
    `TateCorLayerCoeffTransport.tateTransportTailPrefix_conj` hid an `ours` seam that way until a reviewer
    read the JSON)."""
    if base_src is None: return False
    a = decl_blocks(base_src, short); b = decl_blocks(cur_src, short)
    return bool(a) and a == b and decl_preambles(base_src, short) == decl_preambles(cur_src, short)

TASK_KEYS = {"schema_version", "id", "title", "status", "priority", "depends_on", "summary", "description", "notes"}
def cmd_tasks():
    """Task-file validation, the same rules tend applies after the merge (an invalid task file there bounces the
    whole contribution): allowed keys, status open|complete, priority default|high|max, known deps, no cycle."""
    import yaml  # PyYAML is available in the tend environment; fall back to a regex check if not
    bad = []; tasks = {}
    for f in sorted(Path("tasks").glob("*.yaml")):
        try: d = yaml.safe_load(f.read_text(encoding="utf-8"))
        except Exception as e: bad.append(f"{f.name}: not valid YAML ({str(e)[:80]})"); continue
        if not isinstance(d, dict): bad.append(f"{f.name}: not a mapping"); continue
        extra = set(d) - TASK_KEYS
        if extra: bad.append(f"{f.name}: unknown top-level key(s) {sorted(extra)}")
        if d.get("status") not in ("open", "complete"): bad.append(f"{f.name}: status must be open|complete (got {d.get('status')!r})")
        if d.get("priority", "default") not in ("default", "high", "max"): bad.append(f"{f.name}: priority must be default|high|max (got {d.get('priority')!r})")
        if d.get("id") and d["id"] != f.stem: bad.append(f"{f.name}: id {d['id']!r} does not match the file name")
        deps = d.get("depends_on") or []
        if not isinstance(deps, list): bad.append(f"{f.name}: depends_on must be a list"); deps = []
        tasks[f.stem] = (d.get("status"), [str(x) for x in deps])
    for t, (st, deps) in tasks.items():
        for dep in deps:
            if dep not in tasks: bad.append(f"{t}: depends_on unknown task {dep!r} (tend drops it silently — the task would become ready)")
        if st == "complete" and any(tasks.get(dep, ("open", []))[0] == "open" for dep in deps):
            bad.append(f"{t}: complete task depends on open task(s) {[d for d in deps if tasks.get(d, ('open', []))[0] == 'open']}")
    state = {}
    def dfs(t, stack):
        if state.get(t) == 2: return
        if state.get(t) == 1: bad.append("dependency cycle through " + " -> ".join(stack + [t])); return
        state[t] = 1
        for dep in tasks.get(t, (None, []))[1]:
            if dep in tasks: dfs(dep, stack + [t])
        state[t] = 2
    for t in tasks: dfs(t, [])
    if bad: fail(f"{len(bad)} task-file problem(s) (tend's post-merge validation would bounce this contribution):\n  " + "\n  ".join(bad[:12]))
    print(f"   tasks OK: {len(tasks)} task files valid")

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

def unmeasured_modules(d):
    """Modules the checker could not measure (fully): a driver timeout or a script error.

    A timed-out run measures a PREFIX of the module (seamcheck streams its rows to
    `SEAMCHECK_ROWS` and flushes each one), and a script error measures nothing.  Either way the
    absence of a seam row proves nothing, so the gate must not read `hidden ours 0` off it --
    before 2026-09-30 it did, and on `CFT.ProfiniteCohomology.Deflation` (6829 lines, ~45 min of
    checking, gate timeout 1500 s) the gate passed on an empty measurement, twice."""
    out = []
    for m in d.get("modules", []):
        why = []
        if m.get("timed_out"):
            why.append(f"timed out after {m.get('timeout_s', '?')}s"
                       + (f" (partial: {m.get('checked', 0)} declaration(s) measured)" if m.get("checked") else " (nothing measured)"))
        if m.get("script_errors"):
            why.append("script error: " + str(m["script_errors"][0])[:120])
        if why:
            out.append((m["module"], "; ".join(why)))
    return out


def ours_needs(f):
    """The `ours` constants of a seamcheck FAIL row: those whose DECLARING MODULE is under `CFT` (seamcheck's
    `needs_ours`, computed in Lean from `env.getModuleIdxFor?`; `CFT.ForMathlib.*` counts as ours). Not the
    name prefix: `Rep.ofMulActionDualIso`, `HomologicalComplex.reshape`, `ChainComplex.ConnectData.*` are
    declared in CFT modules under Mathlib namespaces, and the prefix test counted their seams as upstream
    (a hidden one passed rule 2, a declared one needed no verdict). The prefix test survives only as the
    fallback for JSON written before the field existed."""
    if isinstance(f.get("needs_ours"), list):
        return list(f["needs_ours"])
    return [c for c in (f.get("needs") or []) if c.startswith("CFT.") or c.startswith("_private.CFT.")]

def hb_report(d):
    """Lines naming every row still `HB-TIMEOUT` (task port-slab-11-finalize-1), and the `--hb-recheck-units`
    outcome counts. Such a row is neither a pass nor a seam -- its strict `.implicit` check ran out of budget --
    and 2 of slab 11's 8 were hidden `ours` seams; the gate does not fail on them (a heartbeat budget is not a
    verdict), but it names them so the worker can probe each (seamcheck `--hb-recheck-units 40000000`, then
    the stored-term probe if it still times out; tasks/sources/slab-11-report.md §4). JSON written before the
    names were recorded keeps only the count."""
    lines, rechecked = [], {"OK": 0, "FAIL": 0, "HB-TIMEOUT": 0}
    for m in d["modules"]:
        for x in m.get("hb_rechecked") or []:
            if x.get("status") in rechecked: rechecked[x["status"]] += 1
        rows = m.get("hb_timeout_rows")
        if rows is None:
            if m.get("hb_timeout"):
                lines.append(f"     {m['module']}: {m['hb_timeout']} hb-timeout row(s), names not recorded (seamcheck JSON predates hb_timeout_rows)")
            continue
        for x in rows:
            budget = x.get("recheck_units") or 400000
            lines.append(f"     {m['module']}::{x['name']}  ({x.get('ms')} ms, budget {budget} units)")
    if lines:
        lines.insert(0, "   hb-timeout rows (strict check over budget: neither OK nor a seam -- probe each; "
                        "re-measure with `seamcheck.py --hb-recheck-units 40000000`):")
    return lines, rechecked

def blockours_report(d, uncaptured_unjudged):
    """Lines for the ours-blocked `.default` check of uncaptured rows (task port-slab-12-finalize-1): every row whose
    check ran out of budget (`blockours: HB-TIMEOUT`, undecided -- listed by name like an hb-timeout row), and every
    uncaptured hidden row naming `ours` constants that was not judged because the JSON predates the check or the
    check was off (`uncaptured_unjudged`: (module, name, ours, why)). A `blockours: FAIL` row is not listed here:
    it is a hidden `ours` seam (rule 2)."""
    lines, counts = [], {"OK": 0, "FAIL": 0, "HB-TIMEOUT": 0}
    for m in d["modules"]:
        for x in m.get("blockours_rows") or []:
            if x.get("status") in counts: counts[x["status"]] += 1
            if x.get("status") == "HB-TIMEOUT":
                lines.append(f"     {m['module']}::{x['name']}  (ours-blocked .default check out of budget "
                             f"{m.get('blockours_units')} units after {x.get('ms')} ms: undecided -- probe it with "
                             "dashboard/tools/seam_blockours_probe.py and a larger BLOCK_UNITS)")
    for mod, name, ours, why in uncaptured_unjudged:
        lines.append(f"     {mod}::{name}  uncaptured, names {', '.join(ours[:4])}{' …' if len(ours) > 4 else ''}: NOT JUDGED ({why})")
    if lines:
        lines.insert(0, "   uncaptured rows the ours-blocked check could not decide (neither OK nor a seam -- probe each):")
    return lines, counts

CHARGES = ("hidden", "unannotated", "bad_attempt")

def superset_ours_row(f):
    """A seamcheck FAIL row written by `--upstream superset-ours` whose block-all-ours check failed (or timed out):
    `needs_ours` is EVERY `ours` constant of the unminimised recorded set (task port-slab-14-finalize-1, gap 2).
    JSON written before seamcheck recorded `needs_ours_superset` is read off the same evidence: a `superset` row
    naming an `ours` constant can only come from that mode (plain `superset` minimises every ours-bearing row)."""
    if "needs_ours_superset" in f: return bool(f["needs_ours_superset"])
    return bool(f.get("captured") and f.get("upstream_superset") and ours_needs(f))

def superset_probe(module, names, timeout):
    """`scripts/seamprobe.py`'s `probe` in `min` mode on `names` of `module`: `(rows, output, timed_out)`.
    A separate function so the self-test (scripts/test_port_gate_superset.py) can replace it."""
    import seamprobe
    try:
        return seamprobe.probe(module, names, timeout=timeout, tag="gate-superset-probe")
    except Exception as e:   # a probe that cannot run decides nothing: the row stays charged, with the reason
        return [], f"{module}: error: seamprobe failed: {e}", False

def cmd_seams(seams_json, files):
    d = json.load(open(seams_json))
    conv = set(json.load(open(REPO / "dashboard/convention.json"))["constants"])
    cfg = json.load(open(REPO / "dashboard/port-gate.json")) if (REPO / "dashboard/port-gate.json").exists() else {"mode": "count"}
    slabs = json.load(open(REPO / "tasks/port-slabs.json")); ann = json.load(open(REPO / "dashboard/annotations.json"))
    ledger = load_ledger()
    bl = REPO / "dashboard/seam-baseline.json"
    baseline = json.load(open(bl)).get("modules", {}) if bl.exists() else {}   # pre-existing hidden seams of modules already here
    mods = [f[:-5].replace("/", ".") for f in files]
    base = os.environ.get("PORT_GATE_BASE", "")
    base_srcs = {}   # module -> merge-base source (None for new modules)
    budget = min([slabs[m]["budget"] for m in mods if m in slabs] or [10])
    hidden, unannotated, bad_attempt, declared, theorems = [], [], [], [], 0
    uncaptured_unjudged = []   # (module, name, ours, why): uncaptured hidden rows naming ours constants, no blockours verdict
    timed_out_new = []
    pending = []   # (module, row, src, acts): `superset-ours` rows the gate would charge on an unminimised `needs_ours`

    def judge(mod, f, ours, bo_fail, src, note=None):
        """Rule 2/3 judgment of one captured (or `blockours: FAIL`) row given its `ours` set: a list of
        `(kind, payload)` actions -- `hidden` / `unannotated` / `bad_attempt` (charges, CHARGES), `declared`
        (counted for count mode's budget), `inherited`. `note` is appended to a charge's constant list (the
        reason an unminimised `superset-ours` set stayed charged)."""
        if not ours: return []                                       # convention / upstream: not budgeted
        short = f["name"].split(".")[-1]
        body = re.search(r"(theorem|lemma)\s+" + decl_name_re(short) + r".*?:=\s*(.{0,20})", src, re.S)
        if body and body.group(2).strip().split("\n")[0].strip() in RFL: return []   # definitional API lemma
        extra = [note] if note else []
        if not f["declared"]:
            if short in baseline.get(mod, []): return []             # inherited debt, tracked by the dashboard, not this PR's
            if inherited_theorem(base_srcs[mod], src, short): return [("inherited", None)]   # text unchanged since the merge base
            return [("hidden", (mod, short, ours + extra if not bo_fail else
                                ours + ["(uncaptured: unminimised; ours-blocked .default check FAILED: "
                                        + (f.get("blockours_err") or "")[:200] + ")"]))]
        acts = [("declared", (mod, short))]
        keys = [k for k in ann if k.startswith(mod + "::") and (k.endswith("::" + short) or ("::" + short + "::") in k)]
        entries = [ann[k] for k in keys if isinstance(ann[k], dict) and ann[k].get("cause") in ("construction", "upstream", "perf")]
        if not entries:
            if inherited_theorem(base_srcs[mod], src, short): return acts + [("inherited", None)]   # declared before the port, never annotated
            return acts + [("unannotated", (mod, short))]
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
                acts.append(("bad_attempt", (mod, short, missing + extra)))
        return acts

    def apply(acts):
        for k, x in acts:
            {"hidden": hidden, "unannotated": unannotated, "bad_attempt": bad_attempt, "declared": declared,
             "inherited": inherited}[k].append(x)

    def remeasure_superset_rows(pending, conv):
        """Gap 2 of task port-slab-14-finalize-1: re-measure, in `min` mode, every `superset-ours` row the gate
        would charge, and re-judge it on the minimised `needs_ours`; yields `(module, row, src, acts)`."""
        groups = {}
        for mod, f, src, acts in pending: groups.setdefault(mod, []).append((f, src, acts))
        off = os.environ.get("PORT_GATE_SUPERSET_REMEASURE", "1") == "0"
        to = int(os.environ.get("PORT_GATE_SUPERSET_PROBE_TIMEOUT", "3600"))
        results, t0 = {}, time.time()
        if not off:
            from concurrent.futures import ThreadPoolExecutor
            with ThreadPoolExecutor(max_workers=max(1, int(os.environ.get("PORT_GATE_JOBS", "6")))) as ex:
                futs = {mod: ex.submit(superset_probe, mod, sorted({f["name"] for f, _, _ in rows}), to)
                        for mod, rows in groups.items()}
                results = {mod: fu.result() for mod, fu in futs.items()}
        tally = {"cleared": 0, "charged (minimised)": 0, "undecided": 0}
        lines = []
        for mod, rows in groups.items():
            prows, out, timed_out = results.get(mod, ([], "", False))
            by_name = {r["name"]: r for r in prows}
            for f, src, acts in rows:
                r = by_name.get(f["name"])
                if off: why = "re-measure off: PORT_GATE_SUPERSET_REMEASURE=0"
                elif r is None and timed_out: why = f"min re-measure timed out after {to} s"
                elif r is None:
                    err = next((l for l in out.split("\n") if ": error" in l), "no row, no error")
                    why = "min re-measure produced no row: " + err[:160]
                elif r["status"] == "OK": why = None
                elif r["status"] == "FAIL" and r.get("captured") and not r.get("upstream_superset") and not r.get("hb_superset"):
                    why = None
                else: why = f"min re-measure undecided: {r['status']}" + ("" if r.get("captured", True) else " NOT-CAPTURED")
                if why is None:
                    ours = sorted(set(r.get("needs_ours") or []) - conv) if r["status"] == "FAIL" else []
                    new = judge(mod, dict(f, needs=r.get("needs") or [], needs_ours=ours), ours, False, src)
                    charged = any(k in CHARGES for k, _ in new)
                    tally["charged (minimised)" if charged else "cleared"] += 1
                    lines.append(f"     {mod}::{f['name']}  superset {len(ours_needs(f))} ours -> min {ours or '[]'}"
                                 f" ({r['status']}, {r.get('ms')} ms): {'CHARGED' if charged else 'clear'}")
                    yield mod, f, src, new
                else:
                    tally["undecided"] += 1
                    lines.append(f"     {mod}::{f['name']}  superset {len(ours_needs(f))} ours: kept ({why})")
                    note = f"(superset-ours: unminimised -- every ours constant of the recorded set; {why})"
                    yield mod, f, src, judge(mod, f, sorted(set(ours_needs(f)) - conv), False, src, note=note)
        print(f"   superset-ours rows the gate would charge, re-measured in min mode: {sum(map(len, groups.values()))} row(s) "
              f"in {len(groups)} module(s), {time.time() - t0:.0f} s; " + ", ".join(f"{k} {v}" for k, v in tally.items() if v))
        for l in lines: print(l)

    inherited = []
    for m in d["modules"]:
        theorems += m["ok"] + m["fail"]
        # `completed` (seamcheck's SEAMCHECK-DONE sentinel) is the authoritative signal that the
        # driver walked the module's whole constant list.  A module with no Prop-typed declarations
        # (data only: `def`/`abbrev`) legitimately reports checked == 0 and must pass rule 2
        # vacuously; before the sentinel existed it was indistinguishable from a killed run, so the
        # zero-theorem case falls back to the old heuristic only for JSON without the key.
        done = m.get("completed")
        if m.get("timed_out") or done is False or (
                done is None and m.get("checked", 0) == 0 and (m.get("ok", 0) + m.get("fail", 0)) == 0):
            # the checker did not finish this module: nothing below can be trusted for it
            mp = Path(m["module"].replace(".", "/") + ".lean")
            if base and show(base, str(mp)) is not None:
                print(f"   (seamcheck timed out on pre-existing module {m['module']} — its seams are inherited debt; not judged here. "
                      f"Re-measure it for the dashboard with a larger --timeout.)")
            else:
                timed_out_new.append(m["module"])
            continue
        p = Path(m["module"].replace(".", "/") + ".lean")
        src = p.read_text(encoding="utf-8", errors="ignore") if p.exists() else ""
        if m["module"] not in base_srcs: base_srcs[m["module"]] = show(base, str(p)) if base else None
        for f in m["fails"]:
            # An uncaptured row (`.default` recording or minimisation did not converge) has an unminimised `needs`;
            # it used to be skipped outright, and 2 of slab 12's 9 uncaptured hidden rows naming `ours` constants
            # were seams. Since task port-slab-12-finalize-1 seamcheck (`--uncaptured-ours-check-units`) runs the
            # ours-blocked `.default` check on such rows: `blockours: FAIL` = an `ours` definition is load-bearing,
            # judged below as hidden `ours` (rule 2, `needs` = the unminimised `ours` part); OK / HB-TIMEOUT / not
            # run stays unjudged (HB-TIMEOUT and not-run rows are listed by name).
            # Since task port-slab-13-finalize-1 the check also runs on an uncaptured row whose `.default` recording ran
            # out of heartbeats (`default_hb`): its trace is a prefix, so `needs_ours` may be empty although an `ours`
            # definition is load-bearing (slab 13's `TateLES.tateProfiniteLES_exact₁`); such a row is listed when
            # unjudged and charged on `blockours: FAIL` even with an empty `needs_ours`.
            bo_fail = not f.get("captured") and f.get("blockours") == "FAIL" and not f["declared"]
            if not f.get("captured") and not bo_fail:
                ours_u = sorted(set(ours_needs(f)) - conv)
                if (ours_u or f.get("default_hb")) and not f["declared"] and not f.get("blockours"):
                    if not ours_u: ours_u = ["(no ours constant recorded: .default recording ran out of heartbeats)"]
                    if "blockours_units" not in m: why = "seamcheck JSON predates the ours-blocked check"
                    elif not m.get("blockours_units"): why = "ours-blocked check off: --uncaptured-ours-check-units 0"
                    else: why = "the check did not run on this row (seamcheck saw it as declared: source changed since?)"
                    uncaptured_unjudged.append((m["module"], f["name"], ours_u, why))
                continue
            ours = sorted(set(ours_needs(f)) - conv)
            if bo_fail and not ours:                                 # heartbeat-DEFAULT-FAIL row: the trace is a prefix
                ours = ["(no ours constant in the recorded prefix: .default recording ran out of heartbeats)"]
            acts = judge(m["module"], f, ours, bo_fail, src)
            if superset_ours_row(f) and any(k in CHARGES for k, _ in acts):
                pending.append((m["module"], f, src, acts)); continue   # re-measured in `min` mode below
            apply(acts)
    if pending:
        for mod, f, src, acts in remeasure_superset_rows(pending, conv):
            apply(acts)
    unmeasured = unmeasured_modules(d)
    hb = sum(m.get("hb_timeout", 0) for m in d["modules"])
    hb_lines, rechecked = hb_report(d)
    bo_lines, bo_counts = blockours_report(d, uncaptured_unjudged)
    print(f"   seams: {theorems} theorems in {len(d['modules'])} module(s); hidden ours {len(hidden)}; declared ours {len(declared)}; mode {cfg.get('mode')}"
          + (f"; hb-timeout {hb}" if hb else "")
          + (f"; hb-recheck " + ", ".join(f"{k} {v}" for k, v in rechecked.items() if v) if any(rechecked.values()) else "")
          + (f"; uncaptured ours-blocked " + ", ".join(f"{k} {v}" for k, v in bo_counts.items() if v) if any(bo_counts.values()) else "")
          + (f"; uncaptured unjudged {len(uncaptured_unjudged)}" if uncaptured_unjudged else "")
          + (f"; UNMEASURED {len(unmeasured)} module(s)" if unmeasured else ""))
    for l in hb_lines + bo_lines:
        print(l)
    if timed_out_new:
        # Same rule, read one step stricter: a NEW module with no rows at all (even without a
        # `timed_out` flag) was not measured either, so `hidden ours 0` means nothing for it.
        new_msg = ("seamcheck did not finish on NEW module(s) " + ", ".join(timed_out_new)
                   + f" (timeout {os.environ.get('PORT_GATE_SEAM_TIMEOUT', '3600')} s): "
                     "an unchecked new module cannot pass rule 2. Split the module, or raise "
                     "PORT_GATE_SEAM_TIMEOUT for this gate run and say so in the task notes.")
        if os.environ.get("PORT_GATE_ALLOW_UNMEASURED") == "1":
            print("   WARNING: " + new_msg)
        elif not unmeasured:      # otherwise the unmeasured block below reports it, with the re-run recipe
            fail(new_msg)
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
    if unmeasured:
        # A timeout is not a pass (rule 2 is a measurement, and an unmeasured module has none).
        # Escape hatch, deliberately loud so the reviewer sees it in the worker's report:
        # PORT_GATE_ALLOW_UNMEASURED=1.
        msg = ("seamcheck could not measure %d module(s) — a timeout is NOT a pass:\n  " % len(unmeasured)
               + "\n  ".join(f"{m}: {why}" for m, why in unmeasured)
               + "\n  re-run with a longer per-module budget, e.g. PORT_GATE_SEAM_TIMEOUT=%d bash scripts/port-gate.sh"
                 % (2 * max([mm.get("timeout_s") or 1500 for mm in d["modules"]] or [1500]))
               + "\n  (accept an unmeasured module only with PORT_GATE_ALLOW_UNMEASURED=1, and say so in the report)")
        if os.environ.get("PORT_GATE_ALLOW_UNMEASURED") == "1":
            print("   WARNING: " + msg)
        else:
            fail(msg)
    print("   rules 2-4 OK")

if __name__ == "__main__":
    sub, args = sys.argv[1], sys.argv[2:]
    if sub == "tasks": cmd_tasks(); sys.exit(0)
    {"global-options": lambda: cmd_global(args), "sigdiff": lambda: cmd_sigdiff(args[0], args[1:]),
     "warnings": lambda: cmd_warnings(args[0], args[1:]), "seams": lambda: cmd_seams(args[0], args[1:])}[sub]()
