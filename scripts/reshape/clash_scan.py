#!/usr/bin/env python3
"""
clash_scan.py — de-masked static sizing of the cohomology namespace-pass clash.

The namespace pass renames CFT cohomology files into Mathlib's LIVE cohomology
namespaces (groupCohomology / ContinuousCohomology / TateCohomology). Mathlib defines
some of the SAME leaf names in more than one of those namespaces (e.g. cochainsMap_comp
lives in both groupCohomology and ContinuousCohomology). When a renamed CFT file is in
namespace N and also `open`s a sibling namespace M, a bare reference to a name defined in
BOTH N and M becomes ambiguous and binds to the wrong overload -> build error.

A single `lake build` only shows the DAG frontier (deps mask the rest). This computes the
TRUE clash set statically, with zero masking:

  1) From Mathlib source, collect the set of leaf names each of the 3 namespaces defines.
  2) Pairwise-intersect -> the clash vocabulary (names ambiguous between a given pair).
  3) In the reshaped worktree, for every CFT file whose namespace is one of the 3,
     find which OTHER target namespaces it brings into scope (`open`), then count bare
     references to clash-vocab names that are shared between the enclosing ns and an
     opened one. A file with >=1 such site is a confirmed clash file.

Usage: python3 scripts/reshape/clash_scan.py <mathlib_root> <cft_root>
"""
import os
import re
import sys
from collections import defaultdict

TARGETS = ["groupCohomology", "ContinuousCohomology", "TateCohomology"]

DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:protected\s+|private\s+|noncomputable\s+|scoped\s+|local\s+|partial\s+|unsafe\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|axiom)\s+"
    r"([A-Za-z_][A-Za-z0-9_'!?]*)")
NS_RE = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)")
END_RE = re.compile(r"^\s*end\s+([A-Za-z_][A-Za-z0-9_'.]*)\s*$")
QUAL_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:protected\s+|private\s+|noncomputable\s+|scoped\s+|local\s+|partial\s+|unsafe\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|opaque)\s+"
    r"(" + "|".join(TARGETS) + r")\.([A-Za-z_][A-Za-z0-9_'!?]*)")


def mathlib_decls(root):
    """leaf-name sets for each target namespace, from Mathlib source."""
    names = {t: set() for t in TARGETS}
    for dp, _, files in os.walk(root):
        for f in files:
            if not f.endswith(".lean"):
                continue
            path = os.path.join(dp, f)
            with open(path, encoding="utf-8", errors="replace") as fh:
                stack = []
                for ln in fh:
                    q = QUAL_DECL_RE.match(ln)
                    if q:
                        names[q.group(1)].add(q.group(2))
                        continue
                    m = NS_RE.match(ln)
                    if m:
                        stack.append(m.group(1))
                        continue
                    e = END_RE.match(ln)
                    if e:
                        if stack and stack[-1] == e.group(1):
                            stack.pop()
                        continue
                    d = DECL_RE.match(ln)
                    if d:
                        full = ".".join(stack)
                        for t in TARGETS:
                            # decl is under target t iff the ns path starts at/with t
                            if full == t or full.startswith(t + ".") or (
                                    "." + t + ".") in ("." + full + "."):
                                suffix_root = full.split(t + ".", 1)
                                tail = suffix_root[1] + "." if len(suffix_root) > 1 else ""
                                names[t].add(tail + d.group(1))
    return names


def clash_vocab(names):
    """pairwise shared leaf names -> {frozenset(pair): set(names)}."""
    vocab = {}
    for i in range(len(TARGETS)):
        for j in range(i + 1, len(TARGETS)):
            a, b = TARGETS[i], TARGETS[j]
            shared = names[a] & names[b]
            if shared:
                vocab[frozenset((a, b))] = shared
    return vocab


# CFT part -> target ns it will be renamed INTO (the live-Mathlib cohomology parts only)
PART_TO_TARGET = {
    "Foundations": "TateCohomology", "TateNakayama": "TateCohomology",
    "Cup": "groupCohomology", "Cyclic": "groupCohomology", "Triviality": "groupCohomology",
    "ProfiniteCohomology": "ContinuousCohomology", "ProfiniteCup": "ContinuousCohomology",
}
# reshaped dir -> original CFT part (so we can map a reshaped file to its target ns)
DIR_TO_PART = [
    ("RepresentationTheory/Homological/TateCohomology/Nakayama", "TateNakayama"),
    ("RepresentationTheory/Homological/TateCohomology/Duality", "Duality"),  # flagged, skip
    ("RepresentationTheory/Homological/TateCohomology", "Foundations"),
    ("RepresentationTheory/Homological/GroupCohomology/Cup", "Cup"),
    ("RepresentationTheory/Homological/GroupCohomology/FiniteCyclic", "Cyclic"),
    ("RepresentationTheory/Homological/GroupCohomology/Triviality", "Triviality"),
    ("RepresentationTheory/Homological/ContCohomology/Cup", "ProfiniteCup"),
    ("RepresentationTheory/Homological/ContCohomology", "ProfiniteCohomology"),
]
OPEN_RE = re.compile(r"^\s*open\b(.*)$")
ID_RE = re.compile(r"(?<![A-Za-z0-9_.'])([A-Za-z_][A-Za-z0-9_'!?]*)")


def enclosing_target(path, cft_root):
    rel = os.path.relpath(path, cft_root).replace(os.sep, "/")
    rel = rel[len("CFT/"):] if rel.startswith("CFT/") else rel
    for prefix, part in DIR_TO_PART:
        if rel.startswith(prefix + "/") or rel == prefix + ".lean":
            return PART_TO_TARGET.get(part), part
    return None, None


def scan_cft(cft_root, vocab):
    results = []  # (relpath, enclosing_ns, opened_siblings, clash_names)
    per_target_files = defaultdict(int)
    for dp, _, files in os.walk(os.path.join(cft_root, "CFT")):
        for f in files:
            if not f.endswith(".lean"):
                continue
            path = os.path.join(dp, f)
            encl, part = enclosing_target(path, cft_root)
            if encl is None:
                continue
            per_target_files[encl] += 1
            with open(path, encoding="utf-8", errors="replace") as fh:
                text = fh.read()
            opened = set()
            for ln in text.splitlines():
                mo = OPEN_RE.match(ln)
                if mo:
                    for tok in mo.group(1).split():
                        base = tok.split(".")[0]
                        if base in TARGETS and base != encl:
                            opened.add(base)
            # which clash names are shared between encl and an opened sibling?
            risky = set()
            for sib in opened:
                key = frozenset((encl, sib))
                risky |= vocab.get(key, set())
            if not risky:
                continue
            # count bare references (single-ident, leaf-only vocab) actually present
            leaf_risky = {r for r in risky if "." not in r}
            present = set()
            for tok in ID_RE.findall(text):
                if tok in leaf_risky:
                    present.add(tok)
            if present:
                rel = os.path.relpath(path, cft_root)
                results.append((rel, encl, sorted(opened), sorted(present)))
    return results, per_target_files


def main():
    ml_root, cft_root = sys.argv[1], sys.argv[2]
    names = mathlib_decls(ml_root)
    print("== Mathlib decl counts per live cohomology namespace ==")
    for t in TARGETS:
        print(f"   {t:<22} {len(names[t])} leaf names")
    vocab = clash_vocab(names)
    print("\n== clash vocabulary (names shared between a namespace PAIR) ==")
    for pair, shared in vocab.items():
        a, b = sorted(pair)
        leaf = sorted(x for x in shared if "." not in x)
        print(f"   {a} <> {b}: {len(shared)} shared ({len(leaf)} single-ident)")
        print(f"        {', '.join(leaf[:30])}{' ...' if len(leaf) > 30 else ''}")
    results, per_target = scan_cft(cft_root, vocab)
    print("\n== CFT cohomology files in scope (would be renamed into a live ns) ==")
    for t in TARGETS:
        print(f"   -> {t:<22} {per_target[t]} files")
    print(f"\n== CONFIRMED CLASH FILES (bare ref to a shared name, >=2 ns in scope): {len(results)} ==")
    by_ns = defaultdict(int)
    GENERIC = {"d", "map"}
    specific = []
    generic_only = []
    for rel, encl, opened, present in results:
        by_ns[encl] += 1
        if set(present) - GENERIC:
            specific.append((rel, encl, opened, present))
        else:
            generic_only.append((rel, encl, opened, present))
    for t in TARGETS:
        print(f"   in {t:<22} {by_ns[t]} files")
    print(f"\n   with a SPECIFIC clash name (cochainsMap*/cocycles*/map_comp/map_id): {len(specific)}")
    print(f"   flagged ONLY by generic d/map (possible local-var false positives): {len(generic_only)}")
    # dump the full campaign list
    with open(os.path.join(cft_root, "clash-files.txt"), "w", encoding="utf-8") as fh:
        for rel, encl, opened, present in results:
            fh.write(f"{rel}\t{encl}\topens={','.join(opened)}\trefs={','.join(present)}\n")
    print(f"\n   full list -> {os.path.join(cft_root, 'clash-files.txt')}")


if __name__ == "__main__":
    main()
