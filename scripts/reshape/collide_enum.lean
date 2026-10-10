import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree
import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let gcPre := "groupCohomology."
  let ccPre := "ContinuousCohomology."
  let firstSeg (s : String) : String := (s.splitOn ".").headD s
  let (gc, cc) := env.constants.fold (init := (({} : Std.HashSet String), ({} : Std.HashSet String)))
    fun (gc, cc) n _ =>
      let s := n.toString
      if s.startsWith gcPre then
        (gc.insert (firstSeg (s.drop gcPre.length).toString), cc)
      else if s.startsWith ccPre then
        (gc, cc.insert (firstSeg (s.drop ccPre.length).toString))
      else (gc, cc)
  let inter := gc.toList.filter (fun x => cc.contains x && x != "")
  let sorted := inter.toArray.qsort (fun a b => a < b)
  IO.println s!"INTERSECTION_COUNT {sorted.size}"
  for x in sorted do IO.println s!"COLLIDE {x}"
