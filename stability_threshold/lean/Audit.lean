import Stability
import Lean.Util.CollectAxioms

/-!
Run with `lake env lean Audit.lean`. The transitive dependency check
covers every declaration in the Stability namespace, including lemmas
that do not occur in the dependency graph of the two main results.
-/
#print axioms Stability.theorem1
#print axioms Stability.theorem2
#print axioms Stability.lemma3
#print axioms Stability.lemma4
#print axioms Stability.claim1_cycle
#print axioms Stability.claim2
#print axioms Stability.Gadget.lemma5
#print axioms Stability.sparse_threshold

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.toList.map Prod.fst |>.filter (fun n => (`Stability).isPrefixOf n)
  if names.isEmpty then throwError "No declarations found"
  let (_, report) := ((names.forM CollectAxioms.collect).run env).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for ax in report.axioms do
    unless allowed.contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Checked {names.length} declarations in Stability. Axioms used {report.axioms}"
