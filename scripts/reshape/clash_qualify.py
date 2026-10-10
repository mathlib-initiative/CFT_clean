#!/usr/bin/env python3
"""
clash_qualify.py — the cohomology namespace-clash fix (run AFTER the full `--with-namespaces`
apply). Mathlib defines the same leaf names in BOTH groupCohomology and ContinuousCohomology.
A CFT profinite file renamed into `ContinuousCohomology` that still `open`s `groupCohomology`
makes a bare reference to one of those names ambiguous.

Semantics-preserving fix: before the rename the enclosing namespace was `CFT.ProfiniteCohomology`,
which defines NONE of these names (verified: 0 leaf-name collisions vs Mathlib ContinuousCohomology),
so every bare occurrence resolved UNIQUELY to the `open`ed groupCohomology's version. Re-qualifying
those occurrences as `groupCohomology.<name>` restores the exact original binding and removes the
ambiguity the rename introduced.

The collision vocab is MEASURED, not guessed: `scripts/reshape/collide_enum.lean` enumerates the
live environment (so it catches `@[simps!]`-GENERATED names like `cochainsMap_f`/`cochainsMap_f_hom`,
invisible to a grep of the source) and intersects the first-segment leaf names of both namespaces.
As of Mathlib master 2026-10-09 that intersection is 18 names; this list is all 18 EXCEPT the three
bare generics `map`, `π`, `d` (see below). Re-run collide_enum.lean after a Mathlib bump to refresh.

Scope guard: only files whose enclosing namespace is `ContinuousCohomology` AND that `open`
`groupCohomology`. Only the SPECIFIC names are auto-qualified; the bare generics `d`/`map`/`π` are
left alone (usually local binders that shadow both namespaces -> no ambiguity -> no error;
auto-qualifying them would clobber local binders). Edits touch CODE only — block comments `/- -/`,
doc comments `/-- -/`, and `--` line comments are skipped so docstrings keep their prose.

Usage: python3 scripts/reshape/clash_qualify.py --target <root> [--dry-run]
"""
import os
import re
import sys

# The measured groupCohomology ∩ ContinuousCohomology leaf set (collide_enum.lean), minus the bare
# generics map/π/d. Includes the @[simps! -isSimp f f_hom]-generated projections
# cochainsMap_f/cochainsMap_f_hom and the reassoc `_assoc` lemmas — all real decls, none grep-visible.
SPECIFIC = [
    "cochainsMap", "cochainsMap_comp", "cochainsMap_comp_assoc",
    "cochainsMap_f", "cochainsMap_f_hom", "cochainsMap_id",
    "cocycles", "cocyclesMap", "cocyclesMap_comp", "cocyclesMap_comp_assoc", "cocyclesMap_id",
    "map_comp", "map_comp_assoc", "map_id",
    "π_map", "π_map_assoc",
]
# longest first so cochainsMap_comp is matched before cochainsMap (belt-and-braces; the
# word-boundary lookahead already prevents a prefix match)
SPECIFIC.sort(key=lambda s: -len(s))
QUAL = "groupCohomology."
# `map_id`/`map_comp` are ALSO the field names of `CategoryTheory.Functor`. In a
# `... ⥤ ... where` instance block their LHS must stay the BARE field name — qualifying
# `map_id _ := …` to `groupCohomology.map_id _ := …` makes Lean read `groupCohomology`
# as a (non-existent) nested field. So skip a vocab token when it is the first token on
# its line AND the line is a structure-field definition `<name> <binders>* :=` (binders are
# `_`/idents/`(…)`/`{…}`; a theorem STATEMENT line has `= …`/`: …` before `:=` and won't match).
FIELD_NAMES = {"map_id", "map_comp"}
FIELD_DEF_RE = re.compile(
    r"^(?:map_id|map_comp)(?:\s+(?:_|\{[^}]*\}|\([^)]*\)|[A-Za-z_][\w'!?]*))*\s*:=")
NS_RE = re.compile(r"^\s*namespace\s+ContinuousCohomology\s*$")
OPEN_GC_RE = re.compile(r"^\s*open\b.*\bgroupCohomology\b")
NAME_RES = [
    (n, re.compile(r"(?<![A-Za-z0-9_.'])" + re.escape(n) + r"(?![A-Za-z0-9_'])"))
    for n in SPECIFIC
]


def code_spans(line, in_block):
    """Yield the code-only substring of `line` given block-comment depth `in_block`.
    Returns (code_text_with_comment_regions_blanked, new_in_block). Comment chars are
    replaced by spaces so column positions are preserved and regex won't match in them."""
    out = []
    i, n, depth = 0, len(line), in_block
    while i < n:
        two = line[i:i + 2]
        if depth > 0:
            if two == "-/":
                depth -= 1
                out.append("  ")
                i += 2
            elif two == "/-":
                depth += 1
                out.append("  ")
                i += 2
            else:
                out.append(" ")
                i += 1
        else:
            if two == "/-":          # start block or doc comment
                depth += 1
                out.append("  ")
                i += 2
            elif two == "--":        # line comment to EOL
                out.append(" " * (n - i))
                break
            else:
                out.append(line[i])
                i += 1
    return "".join(out), depth


def process(path, dry):
    with open(path, encoding="utf-8") as fh:
        text = fh.read()
    if not NS_RE.search(text) and "\nnamespace ContinuousCohomology\n" not in text:
        # cheap pre-filter; confirm with per-line below anyway
        if not re.search(r"^\s*namespace\s+ContinuousCohomology\s*$", text, re.M):
            return 0
    if not re.search(r"^\s*open\b.*\bgroupCohomology\b", text, re.M):
        return 0
    lines = text.splitlines(keepends=True)
    in_block = 0
    nsub = 0
    for idx, line in enumerate(lines):
        body = line.rstrip("\n")
        code, in_block = code_spans(body, in_block)
        # find match positions in the blanked code view, apply to the real line
        edits = []  # (start, end, name)
        lead = len(code) - len(code.lstrip())
        stripped = code[lead:]
        for name, rx in NAME_RES:
            for mm in rx.finditer(code):
                if name in FIELD_NAMES and mm.start() == lead and FIELD_DEF_RE.match(stripped):
                    continue  # Functor structure-field LHS — keep it bare
                edits.append((mm.start(), mm.end(), name))
        if not edits:
            continue
        # apply right-to-left so indices stay valid; skip overlaps (longest-first already)
        edits.sort(key=lambda e: -e[0])
        newline = body
        occupied = []
        for s, e, name in edits:
            if any(not (e <= os_ or s >= oe_) for os_, oe_ in occupied):
                continue
            newline = newline[:s] + QUAL + newline[s:]
            occupied.append((s, e))
            nsub += 1
        if newline != body:
            lines[idx] = newline + ("\n" if line.endswith("\n") else "")
    if nsub and not dry:
        with open(path, "w", encoding="utf-8") as fh:
            fh.writelines(lines)
    return nsub


def main():
    args = sys.argv[1:]
    dry = "--dry-run" in args
    target = os.getcwd()
    if "--target" in args:
        target = os.path.abspath(args[args.index("--target") + 1])
    total_files = total_sub = 0
    touched = []
    for dp, _, files in os.walk(os.path.join(target, "CFT")):
        for f in files:
            if not f.endswith(".lean"):
                continue
            p = os.path.join(dp, f)
            n = process(p, dry)
            if n:
                total_files += 1
                total_sub += n
                touched.append((os.path.relpath(p, target), n))
    tag = "[dry-run] " if dry else ""
    print(f"{tag}clash-qualify: {total_sub} refs qualified across {total_files} files")
    for rel, n in sorted(touched, key=lambda t: -t[1]):
        print(f"    {n:>3}  {rel}")


if __name__ == "__main__":
    main()
