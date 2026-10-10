/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ForMathlib.Algebra.Category.ModuleCat.Topology.Limits
import CFT.ForMathlib.Algebra.Exact.Basic
import CFT.ForMathlib.Algebra.Homology.ConcreteCategory
import CFT.ForMathlib.Algebra.Homology.Embedding.Restriction
import CFT.ForMathlib.Algebra.Homology.ShortComplex.Basic
import CFT.ForMathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import CFT.ForMathlib.Algebra.Homology.ShortComplex.ModuleCat
import CFT.ForMathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
import CFT.ForMathlib.RepresentationTheory.Homological.ContCohomology.Inflation
import CFT.ForMathlib.RepresentationTheory.Homological.ContCohomology.LowDegree
import CFT.ForMathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import CFT.ForMathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
import CFT.ForMathlib.RepresentationTheory.Homological.TateCohomology.Topology
import CFT.ForMathlib.Topology.Algebra.ContinuousMonoidHom
import CFT.ForMathlib.Topology.Algebra.Group.Quotient

/-!
# `CFT.ForMathlib` — declarations that belong in Mathlib

Every module under `CFT/ForMathlib/` mirrors the Mathlib path it targets
(`CFT/ForMathlib/Algebra/Exact/Basic.lean` ↔ `Mathlib/Algebra/Exact/Basic.lean`),
uses Mathlib's namespaces and names, and carries a header naming the Mathlib PR it is staged
from.  Rule: a file here is either an open PR waiting to land (delete it on the bump that
contains the PR — the names are Mathlib's, so nothing downstream changes) or a candidate that
should become one.  Nothing else lives here.
-/
