import SsAuxFinal
import SsAuxLink
import SsAuxTail
import Lean

/- Check the two results independently of the project's shorthand definitions. -/
example : ∀ (α : Type) [DecidableEq α] (A : Finset (Finset α)),
    (∀ S ∈ A, S.card = 4) → 3061 ≤ A.card → 20 ≤ (A.biUnion id).card →
    191 ≤ (((A.powerset.filter (fun B => B.Nonempty)).image (fun B => B.biUnion id)).filter
      (fun S => 17 ≤ S.card)).card :=
  SsAux.largeSupportBound

example : ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)) (N : ℕ),
    3061 ≤ N → N ≤ 3876 → (∀ S ∈ F, ∀ T ∈ F, S ∪ T ∈ F) →
    (F.filter (fun S => S.card = 4)).card = N →
    Jafari.predicted N ≤ (F.filter (fun S => 17 ≤ S.card)).card :=
  SsAux.conjecture

-- Pin the comparison family and count as well as the inequality.
open Classical in
example (N : ℕ) : Jafari.predicted N =
    ((((((Finset.Icc 1 19).powersetCard 4).filter (fun S =>
        (((Finset.Icc 1 19).powersetCard 4).filter (fun T =>
          T.sup id < S.sup id ∨ (T.sup id = S.sup id ∧
            ∃ x ∈ T, x ∉ S ∧ ∀ y ∈ (T \ S) ∪ (S \ T), x ≤ y))).card < N)).powerset.filter
        (fun B => B.Nonempty)).image (fun B => B.biUnion id)).filter
      (fun S => 17 ≤ S.card)).card := by
  unfold Jafari.predicted Jafari.largeCount Jafari.generated Jafari.initialFamily
    Jafari.fourSets19 Jafari.maxLexLT
  congr!

#print axioms SsAux.largeSupportBound
#print axioms SsAux.conjecture

-- Use the same dependency traversal as #print axioms, sharing visited constants
-- across proofs. Include private and generated theorems, even without a print command.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut state : CollectAxioms.State := {}
  for m in env.header.moduleNames do
    unless m == `Jafari || m.toString.startsWith "SsAux" do continue
    let some idx := env.getModuleIdx? m | throwError "missing module {m}"
    let mut count : Nat := 0
    for ci in env.header.moduleData[idx.toNat]!.constants do
      if ci.isTheorem then
        state := ((CollectAxioms.collect ci.name).run env |>.run state).2
        let extra := state.axioms.filter fun a => ![`propext, `Classical.choice, `Quot.sound].contains a
        unless extra.isEmpty do
          throwError "{ci.name} depends on unexpected axioms: {extra.toList}"
        count := count + 1
    logInfo m!"audited {m} {count}"
  logInfo m!"Axioms: {state.axioms.toList}"
