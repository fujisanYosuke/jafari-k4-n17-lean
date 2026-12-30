import SsAux19

/-!
# 尾数 `Jafari.predicted` の値の確認

報告された「N = 3061 の尾数は 140」「191 に達するのは N = 3317」を, 既存リポジトリの Lean 定義
（`Jafari.predicted`）そのものについて証明する. 定義が退化していないことの検査を兼ねる.
-/
namespace SsAux
open Finset

/-- `N = 3061..3876` で, 点 19 のリンク補集合族はちょうど `N - 3060` 個. -/
theorem card_GI_eq {N : ℕ} (hlo : 3061 ≤ N) (hhi : N ≤ 3876) : (GI N).card = N - 3060 := by
  refine le_antisymm (card_GI_le (by omega) hhi) ?_
  have h := (Jafari.link_complements_comparison_data19 (Jafari.initialFamily N) (Icc 1 19) 19
    (by decide) (by decide) (Jafari.initialFamily_uniform N)
    (fun E hE => (mem_powersetCard.mp (mem_filter.mp hE).1).1)).2
  rw [Jafari.card_initialFamily N hhi] at h
  exact h

/-- 1 個だけの族の反復シャドウ. -/
theorem card_shadow_singleton {α : Type*} [DecidableEq α] (T : Finset α) (k : ℕ)
    (hk : k ≤ T.card) :
    ((Finset.shadow^[k]) ({T} : Finset (Finset α))).card = T.card.choose (T.card - k) := by
  have h : (Finset.shadow^[k]) ({T} : Finset (Finset α)) = T.powersetCard (T.card - k) := by
    ext t
    rw [Finset.mem_shadow_iterate_iff_exists_mem_card_add, mem_powersetCard]
    constructor
    · rintro ⟨s, hs, hts, hc⟩
      rw [mem_singleton] at hs
      subst hs
      exact ⟨hts, by omega⟩
    · rintro ⟨hts, hc⟩
      exact ⟨T, mem_singleton_self T, hts, by omega⟩
  rw [h, card_powersetCard]

/-- `N = 3061` の尾数は 140. -/
theorem predicted_3061 : Jafari.predicted 3061 = 140 := by
  rw [Jafari.predicted_eq_initial_shadow_sum 3061 (Icc 3 19) 19 le_rfl (by norm_num)
      (Icc_subset_Icc (by norm_num) le_rfl) (by decide) (uncovered_init (by norm_num))]
  change (∑ k ∈ Icc 13 15, ((Finset.shadow^[k]) (GI 3061)).card) + 19 = 140
  obtain ⟨T, hT⟩ := card_eq_one.mp (card_GI_eq (N := 3061) le_rfl (by norm_num))
  have hT15 : T.card = 15 :=
    (Jafari.link_complements_comparison_data19 (Jafari.initialFamily 3061) (Icc 1 19) 19
      (by decide) (by decide) (Jafari.initialFamily_uniform 3061)
      (fun E hE => (mem_powersetCard.mp (mem_filter.mp hE).1).1)).1 T
      (show T ∈ GI 3061 from hT ▸ mem_singleton_self T)
  have hsum : ∑ k ∈ Icc 13 15, ((Finset.shadow^[k]) (GI 3061)).card =
      ∑ k ∈ Icc 13 15, Nat.choose 15 (15 - k) := by
    apply sum_congr rfl
    intro k hk
    have hk15 := (mem_Icc.mp hk).2
    rw [hT, card_shadow_singleton T k (by omega), hT15]
  rw [hsum]
  decide

/-- `N ≤ 3316` では `{3,…,19}` が生成されないので, 尾数は 190 以下. -/
theorem predicted_le_190 {N : ℕ} (hN : N ≤ 3316) : Jafari.predicted N ≤ 190 := by
  have hnot : Icc 3 19 ∉ Jafari.generated (Jafari.initialFamily N) := by
    intro h
    obtain ⟨E, hE, hsub, h19⟩ :=
      (Jafari.generated_iff_covered _ _ ⟨19, by decide⟩).mp h 19 (by decide)
    exact (uncovered_init hN).2 E hE hsub h19
  have hsub : (Jafari.generated (Jafari.initialFamily N)).filter (fun S => 17 ≤ S.card) ⊆
      (((Icc 1 19 : Finset ℕ).powerset).filter (fun S => 17 ≤ S.card)).erase (Icc 3 19) := by
    intro S hS
    obtain ⟨hg, hc⟩ := mem_filter.mp hS
    refine mem_erase.mpr ⟨fun h => hnot (h ▸ hg), mem_filter.mpr ⟨mem_powerset.mpr ?_, hc⟩⟩
    refine (Jafari.generated_subset_support hg).trans (biUnion_subset.mpr ?_)
    exact fun E hE => (mem_powersetCard.mp (mem_filter.mp hE).1).1
  have h := card_le_card hsub
  have hmem : (Icc 3 19 : Finset ℕ) ∈
      ((Icc 1 19 : Finset ℕ).powerset).filter (fun S => 17 ≤ S.card) :=
    mem_filter.mpr ⟨mem_powerset.mpr (Icc_subset_Icc (by norm_num) le_rfl), by decide⟩
  rw [card_erase_of_mem hmem, Jafari.card_large_subsets19] at h
  exact h

/-- `N ≥ 3317` では尾数は 191. -/
theorem predicted_eq_191 {N : ℕ} (hlo : 3317 ≤ N) (hhi : N ≤ 3876) :
    Jafari.predicted N = 191 := by
  have hA : ∀ E ∈ Jafari.initialFamily N, E ⊆ Icc 1 19 :=
    fun E hE => (mem_powersetCard.mp (mem_filter.mp hE).1).1
  refine Jafari.largeCount_eq191_of_no_uncovered19 (Jafari.initialFamily N) (Icc 1 19)
    (by decide) hA ?_
  intro S x hS hs hx
  have h := (Jafari.exceptional_parameter_range19 (Jafari.initialFamily N) (Icc 1 19) S x
    (by decide) (Jafari.initialFamily_uniform N) hA
    (by rw [Jafari.card_initialFamily N hhi]; omega) hS hs hx).1
  rw [Jafari.card_initialFamily N hhi] at h
  omega

/-- 尾数が 191 になるのは, ちょうど `N ≥ 3317` のとき. -/
theorem predicted_eq_191_iff {N : ℕ} (hhi : N ≤ 3876) :
    Jafari.predicted N = 191 ↔ 3317 ≤ N := by
  constructor
  · intro h
    by_contra hlt
    have := predicted_le_190 (N := N) (by omega)
    omega
  · exact fun h => predicted_eq_191 h hhi

/-- 補助命題の「支持 20 点以上」は外せない: 支持 19 点・3061 辺で 17 点以上の和が 140 個の族がある. -/
theorem support19_example : ∃ A : Finset (Finset ℕ), Jafari.uniformFour A ∧ A.card = 3061 ∧
    (A.biUnion id).card = 19 ∧ Jafari.largeCount (Jafari.generated A) = 140 :=
  ⟨Jafari.initialFamily 3061, Jafari.initialFamily_uniform 3061,
    Jafari.card_initialFamily 3061 (by norm_num),
    Jafari.initial_support_card 3061 le_rfl (by norm_num), predicted_3061⟩

#print axioms predicted_3061
#print axioms predicted_eq_191_iff
#print axioms support19_example

end SsAux
