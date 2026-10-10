#!/usr/bin/env python3
"""
part_map.py — the authoritative part -> (Mathlib-style home, content namespace) table
for the upstream-ready reshape of CFT_clean.

This is the JUDGMENT layer of the reshape: file *placement* is decided per top-level
CFT part (12 of them), not per-module, so the whole 1268-module tree is driven by this
small table plus a handful of per-file overrides. Everything else (file moves, import
rewrites, namespace rewrites) is mechanical and derived from here by gen_mapping.py.

STATUS (2026-10-09): PROPOSED mapping, pending Edison sign-off on the content-namespace
names for the ~68% of the tree that has NO existing Mathlib home (class field theory).
The machinery is correct independent of the exact target strings; only these strings
encode taste. Verified against the symlinked Mathlib master:
  - RepresentationTheory/Homological/TateCohomology/Basic.lean   EXISTS
  - RepresentationTheory/Homological/GroupCohomology/            EXISTS
  - RepresentationTheory/Homological/FiniteCyclic.lean           EXISTS
  - NumberTheory/ClassFieldTheory/                               ABSENT (new home)

Keys are the first path segment under CFT/ (the "part"). Values:
  home_prefix : dotted module prefix the part's modules move UNDER, replacing "CFT.<Part>".
                e.g. CFT.TateNakayama.Theorem -> CFT.<home_prefix>.Theorem
                (we keep the "CFT." library root — Mathlib itself has dir Mathlib/ with no
                 `Mathlib` namespace; the root is a directory, not a universal namespace.)
  namespace   : the Mathlib CONTENT namespace that `CFT.<Part>` is rewritten to.
                "" means the part spans several content namespaces and must be resolved
                per-module (flagged by gen_mapping.py, not auto-renamed).
  has_home    : True if the target path already exists in Mathlib master (adopt its layout);
                False if this is a NEW Mathlib-STYLE home we are introducing (Edison's
                "create new file, mathlib style folder+name" case).
"""

# part -> (home_prefix, content_namespace, has_home)
PART_MAP = {
    # --- cohomology substrate: maps onto EXISTING Mathlib homes -----------------------
    "Foundations": (
        "RepresentationTheory.Homological.TateCohomology",
        "TateCohomology", True),
    "Cup": (
        "RepresentationTheory.Homological.GroupCohomology.Cup",
        "groupCohomology", True),
    "Cyclic": (
        "RepresentationTheory.Homological.GroupCohomology.FiniteCyclic",
        "groupCohomology", True),
    "TateNakayama": (
        "RepresentationTheory.Homological.TateCohomology.Nakayama",
        "TateCohomology", True),
    "Triviality": (
        "RepresentationTheory.Homological.GroupCohomology.Triviality",
        "groupCohomology", True),
    "HomologicalAlgebra": (
        "Algebra.Homology",
        "", True),  # spans several — resolve per-module
    # --- duality: partly cohomological, partly class-field; mixed ---------------------
    "Duality": (
        "RepresentationTheory.Homological.TateCohomology.Duality",
        "", True),  # mixed TateCohomology / ClassFieldTheory — resolve per-module
    # --- class field theory: NO existing Mathlib home -> new Mathlib-style homes -------
    "ClassFormations": (
        "NumberTheory.ClassFieldTheory.ClassFormations",
        "ClassFieldTheory", False),
    "FiniteReciprocity": (
        "NumberTheory.ClassFieldTheory.FiniteReciprocity",
        "ClassFieldTheory", False),
    # Profinite = Mathlib's continuous cohomology (same object, different model), home
    # Mathlib/RepresentationTheory/Homological/ContCohomology/ exists → adopt its name.
    # Verified collision-safe (0 real leaf-name clashes vs Mathlib's ContinuousCohomology).
    # (Edison sign-off 2026-10-09: use ContinuousCohomology, not a new ProfiniteCohomology ns.)
    "ProfiniteCohomology": (
        "RepresentationTheory.Homological.ContCohomology",
        "ContinuousCohomology", True),
    "ProfiniteCup": (
        "RepresentationTheory.Homological.ContCohomology.Cup",
        "ContinuousCohomology", True),
    # --- genuinely-upstreamable helpers: each file has its own Mathlib home -----------
    # ForMathlib modules are the ones MOST ready to upstream; they need per-file homes,
    # so they are NOT bulk-mapped here — gen_mapping.py flags each for individual placement.
    "ForMathlib": (
        None,  # None => do not bulk-map; require a per-file override
        "", None),
}

# Per-file overrides win over PART_MAP. Keyed by the full dotted module name.
# (Populated during rollout as ForMathlib / mixed-part modules are individually placed.)
FILE_OVERRIDES = {
    # "CFT.ForMathlib.FooBar": ("Mathlib-style.dotted.path", "ContentNamespace"),
}
