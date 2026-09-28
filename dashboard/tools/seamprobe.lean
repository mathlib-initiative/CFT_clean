-- ===== seam probe (paste after the imports of a PROBE COPY; never commit it into CFT/) =====
-- Which definitions does a default-transparency step depend on?  (TechDebt Part II §8, §C20)
--
-- Put one of these directly before the tactic you want to understand:
--   seam_change "tag" T   -- before `change T` / `show T`: unify T with the goal
--   seam_exact "tag" e    -- before `exact e`: unify the type of e with the goal
--   seam_rfl "tag"        -- before `rfl`: unify the two sides of the goal `a = b`
-- Each logs one line (the original tactic still runs afterwards):
--   SEAMPROBE tag OK-IMPLICIT            already unifies at `.implicit` (flag forced on)
--   SEAMPROBE tag NEEDS [c₁, …, cₙ]      exactly these constants must unfold beyond `.implicit`
--   SEAMPROBE tag FAIL-DEFAULT           does not unify even at `.default`
--   SEAMPROBE tag NOT-CAPTURED [...]     the recorded set is not enough (report it)
-- Method: unify at `.default` recording every constant unfolded that `.implicit` would not unfold
-- (`withCanUnfoldPred`), then drop the recorded constants one at a time, keeping a drop whenever
-- unification still succeeds at `.implicit` with the rest treated as `[implicit_reducible]`.
-- All checks force `backward.isDefEq.respectTransparency true`, so a flagged declaration's flag
-- does not hide the unfolding. Deep goals may exhaust the heartbeat budget: raise
-- `maxHeartbeats` on that declaration in the probe copy only.

section CFTSeamProbe
open Lean Meta Elab Tactic

/-- Run `x` with `backward.isDefEq.respectTransparency` forced on (the strict check). -/
def CFTSeam.strict {α} (x : MetaM α) : MetaM α :=
  withTheReader Core.Context
    (fun ctx => { ctx with options := ctx.options.setBool `backward.isDefEq.respectTransparency true }) x

/-- Unification of `a` and `b` at `.implicit` transparency, as if every constant in `S` were
tagged `[implicit_reducible]` (unfolds at `.implicit` and above, not at `.instances`). -/
def CFTSeam.test (a b : Expr) (S : NameSet) : MetaM Bool :=
  withoutModifyingState do
    modify fun s => { s with cache := {} }
    CFTSeam.strict <| withTransparency .implicit <|
      withCanUnfoldPred (fun cfg info => do
        if (← canUnfoldDefault cfg info) then return true
        return (cfg.transparency == .implicit || cfg.transparency == .default ||
          cfg.transparency == .all) && S.contains info.name) <|
      (try isDefEq a b catch _ => pure false)

/-- The same unification at `.default`, recording every constant unfolded that `.implicit`
would not have unfolded. -/
def CFTSeam.record (a b : Expr) : MetaM (Bool × NameSet) := do
  let ref ← IO.mkRef ({} : NameSet)
  let ok ← withoutModifyingState do
    modify fun s => { s with cache := {} }
    CFTSeam.strict <| withTransparency .default <|
      withCanUnfoldPred (fun cfg info => do
        let ok ← canUnfoldDefault cfg info
        if ok then
          unless (← canUnfoldDefault { cfg with transparency := .implicit } info) do
            ref.modify (·.insert info.name)
        return ok) <|
      (try isDefEq a b catch _ => pure false)
  return (ok, ← ref.get)

def CFTSeam.probe (tag : String) (a b : Expr) : MetaM Unit := do
  if ← CFTSeam.test a b {} then
    logInfo m!"SEAMPROBE {tag} OK-IMPLICIT"
    return
  let (ok, S0) ← CFTSeam.record a b
  if !ok then
    logInfo m!"SEAMPROBE {tag} FAIL-DEFAULT"
    return
  if !(← CFTSeam.test a b S0) then
    logInfo m!"SEAMPROBE {tag} NOT-CAPTURED {S0.toList}"
    return
  let mut S := S0
  for c in S0.toList.reverse do
    let S' := S.erase c
    if ← CFTSeam.test a b S' then S := S'
  logInfo m!"SEAMPROBE {tag} NEEDS {S.toList} (of {S0.size} recorded)"

syntax (name := cftSeamChange) "seam_change " str ppSpace term : tactic
syntax (name := cftSeamExact) "seam_exact " str ppSpace term : tactic
syntax (name := cftSeamRfl) "seam_rfl " str : tactic

elab_rules : tactic
  | `(tactic| seam_change $tag:str $t:term) => withMainContext do
      let tgt ← instantiateMVars (← getMainTarget)
      let e? ← try
          some <$> (Term.withoutErrToSorry <| Term.withSynthesize <|
            Term.elabTermEnsuringType t (← inferType tgt))
        catch ex =>
          logInfo m!"SEAMPROBE {tag.getString} ELAB-FAIL {ex.toMessageData}"
          pure none
      if let some e := e? then CFTSeam.probe tag.getString (← instantiateMVars e) tgt
  | `(tactic| seam_exact $tag:str $t:term) => withMainContext do
      let tgt ← instantiateMVars (← getMainTarget)
      let e? ← try
          some <$> (Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm t none)
        catch ex =>
          logInfo m!"SEAMPROBE {tag.getString} ELAB-FAIL {ex.toMessageData}"
          pure none
      if let some e := e? then
        CFTSeam.probe tag.getString (← instantiateMVars (← inferType e)) tgt
  | `(tactic| seam_rfl $tag:str) => withMainContext do
      let tgt ← instantiateMVars (← getMainTarget)
      match tgt.eq? with
      | some (_, a, b) => CFTSeam.probe tag.getString a b
      | none => logInfo m!"SEAMPROBE {tag.getString} NOT-EQ"

end CFTSeamProbe

