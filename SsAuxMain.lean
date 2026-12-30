import Jafari
import SsAuxCert

/-!
# 補助命題 `Jafari.LargeSupportBound` の証明

命題の文面は既存リポジトリ fujisanYosuke/set-sum-k4-n17-lean の `Jafari.lean`（commit 68cff16）の定義をそのまま使う.
-/
namespace SsAux
open Finset

/-- `valid A (supp A) ∅ 17` の元は全て 17 点以上の生成和. -/
theorem valid_subset_large {α : Type*} [DecidableEq α] (A : Finset (Finset α)) :
    valid A (A.biUnion id) ∅ 17 ⊆ (Jafari.generated A).filter (fun S => 17 ≤ S.card) := by
  intro R hR
  obtain ⟨_, _, hc, hcov⟩ := mem_valid.mp hR
  have hne : R.Nonempty := card_pos.mp (by omega)
  refine mem_filter.mpr ⟨(Jafari.generated_iff_covered A R hne).mpr ?_, hc⟩
  intro x hx
  obtain ⟨E, hE, hxE, hER⟩ := hcov x hx (not_mem_empty x)
  exact ⟨E, hE, hER, hxE⟩

/-- 支持 20〜32 点の補助命題. -/
theorem middleSupportBound : Jafari.MiddleSupportBound := by
  intro α inst A hu hA hlo hhi
  have hst : State A (A.biUnion id) ∅ :=
    ⟨hu, fun E hE => subset_biUnion_of_mem id hE, empty_subset _, fun x hx _ => by
      obtain ⟨E, hE, hxE⟩ := mem_biUnion.mp hx
      exact ⟨E, hE, hxE⟩⟩
  have h := root_good (A.biUnion id).card hlo hhi α A (A.biUnion id) ∅ hst rfl hA (by simp)
  exact h.trans (card_le_card (valid_subset_large A))

/-- 補助命題（支持 20 点以上, 3061 辺以上 ⇒ 17 点以上の生成和が 191 個以上）. -/
theorem largeSupportBound : Jafari.LargeSupportBound :=
  Jafari.largeSupportBound_of_middle middleSupportBound

/-- 参考: 定義を展開した文面. -/
theorem largeSupportBound_explicit (α : Type) [DecidableEq α] (A : Finset (Finset α))
    (hu : ∀ S ∈ A, S.card = 4) (hA : 3061 ≤ A.card) (hs : 20 ≤ (A.biUnion id).card) :
    191 ≤ ((((A.powerset.filter (fun B => B.Nonempty)).image (fun B => B.biUnion id)).filter
      (fun S => 17 ≤ S.card)).card) :=
  largeSupportBound α A hu hA hs

/-- 19 点版だけを仮定すれば主予想の Lean 文面が従う（既存の条件付き定理との接続）. -/
theorem conjecture_of_minimum (h19 : Jafari.MinimumSupportBound) : Jafari.Conjecture :=
  Jafari.conjecture_of_support_bounds h19 largeSupportBound

#print axioms middleSupportBound
#print axioms largeSupportBound
#print axioms largeSupportBound_explicit
#print axioms conjecture_of_minimum

end SsAux
