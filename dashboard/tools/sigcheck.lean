
-- ===== sweep signature check (appended by driver.py; never committed) =====
-- Fully qualified throughout: this block lands after arbitrary `open`s (e.g. `open Finsupp`
-- makes a bare `some` ambiguous between `Option.some` and `Finsupp.some`).
set_option pp.all true in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← Lean.getEnv
  let names := (env.constants.map₂.toList.map (·.1)).filter fun n =>
    !n.isInternalDetail && !(n.components.any fun c => c.toString.startsWith "_")
  let names := names.toArray.qsort fun a b => a.toString < b.toString
  let mut acc : Array String := #[]
  for n in names do
    match env.find? n with
    | Option.none => pure ()
    | Option.some ci =>
      let (th, vh) ← Lean.Elab.Command.liftTermElabM do
        let th := (toString (← Lean.Meta.ppExpr ci.type)).hash
        let vh ← match ci with
          | Lean.ConstantInfo.thmInfo _ => pure (0 : UInt64)
          | _ => match ci.value? with
            | Option.none => pure (0 : UInt64)
            | Option.some v => do
              let v' ← Lean.Meta.transform v (pre := fun e => do
                if (← Lean.Meta.isProof e) then
                  pure (Lean.TransformStep.done (Lean.mkConst `sweepProofErased))
                else pure Lean.TransformStep.continue)
              pure (toString (← Lean.Meta.ppExpr v')).hash
        pure (th, vh)
      acc := acc.push s!"SIG {n}#{th}#{vh}"
  Lean.logInfo (String.intercalate "\n" acc.toList)
