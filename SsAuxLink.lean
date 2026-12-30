import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset

/-!
# 20 点ケースのリンク上限の監査（独立レビュー 2026-12-25 の §4）

補助命題の証明には使わない. 現行路線の残り（K(s,2), K(s,3), 3w-8）が何を必要とするかを確かめるためのもの.
`W` はリンクの台（`w` 点）, `L` はリンク（3 点集合の族）.
-/
namespace SsAux
open Finset

variable {α : Type*} [DecidableEq α]

/-- `j` 点で塞げるリンクは高々 `C(w,3) - C(w-j,3)` 本. K(s,2), K(s,3) と同じ値が, マッチングの定理なしで出る. -/
theorem card_blocked_triples (W S : Finset α) (hS : S ⊆ W) (L : Finset (Finset α))
    (hL : L ⊆ W.powersetCard 3) (hb : ∀ T ∈ L, ¬ Disjoint T S) :
    L.card ≤ W.card.choose 3 - (W.card - S.card).choose 3 := by
  have hsub : L ⊆ W.powersetCard 3 \ (W \ S).powersetCard 3 := by
    intro T hT
    refine mem_sdiff.mpr ⟨hL hT, fun h => hb T hT ?_⟩
    exact disjoint_of_subset_left (mem_powersetCard.mp h).1 sdiff_disjoint
  have h1 : (W \ S).powersetCard 3 ⊆ W.powersetCard 3 := powersetCard_mono sdiff_subset
  have h := card_le_card hsub
  rwa [card_sdiff h1, card_powersetCard, card_powersetCard, card_sdiff hS] at h

/-- 異なる 2 点を含む 3 点集合は, 残り 1 点で決まる. -/
theorem exists_third {T : Finset α} (hT : T.card = 3) {x y : α} (hx : x ∈ T) (hy : y ∈ T)
    (hxy : x ≠ y) : ∃ z ∈ T, z ≠ x ∧ z ≠ y ∧ ({x, y, z} : Finset α) = T := by
  have hsub : ({x, y} : Finset α) ⊆ T := by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact hx
    · exact (mem_singleton.mp hu) ▸ hy
  have h1 : (T \ {x, y}).card = 1 := by rw [card_sdiff hsub, hT, card_pair hxy]
  obtain ⟨z, hz⟩ := card_eq_one.mp h1
  have hz' : z ∈ T \ {x, y} := hz ▸ mem_singleton_self z
  obtain ⟨hzT, hzn⟩ := mem_sdiff.mp hz'
  have hzx : z ≠ x := fun h => hzn (h ▸ mem_insert_self _ _)
  have hzy : z ≠ y := fun h => hzn (h ▸ mem_insert_of_mem (mem_singleton_self _))
  refine ⟨z, hzT, hzx, hzy, eq_of_subset_of_card_le ?_ ?_⟩
  · intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hzT
  · rw [hT, card_insert_of_not_mem, card_pair hzy.symm]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hxy, hzx.symm⟩

/-- 別の条件から出る上限 3w-8（道型）: 点対 ab, bc, cd の全てと交わる 3 点集合は高々 `3w-8` 本.
交差の仮定は要らない. `a = d` も許すので, 三角形型を含む. -/
theorem path_bound (W : Finset α) {a b c d : α} (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W)
    (hd : d ∈ W) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (L : Finset (Finset α)) (hL : L ⊆ W.powersetCard 3)
    (h : ∀ T ∈ L, (a ∈ T ∨ b ∈ T) ∧ (b ∈ T ∨ c ∈ T) ∧ (c ∈ T ∨ d ∈ T)) :
    L.card ≤ 3 * W.card - 8 := by
  have cthree : ∀ {x y z : α}, x ≠ y → x ≠ z → y ≠ z → ({x, y, z} : Finset α).card = 3 := by
    intro x y z hxy hxz hyz
    rw [card_insert_of_not_mem, card_pair hyz]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hxy, hxz⟩
  have sthree : ∀ {x y z : α}, x ∈ W → y ∈ W → z ∈ W → ({x, y, z} : Finset α) ⊆ W := by
    intro x y z hx hy hz u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hw : 3 ≤ W.card := cthree hab hac hbc ▸ card_le_card (sthree ha hb hc)
  let R1 := W \ {b, c}
  let R2 := W \ {b, d, c}
  let R3 := W \ {a, c, b}
  have hsub2 : ({b, c} : Finset α) ⊆ W := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  have hR1 : R1.card = W.card - 2 := by rw [card_sdiff hsub2, card_pair hbc]
  have hR2 : R2.card = W.card - 3 := by
    rw [card_sdiff (sthree hb hd hc), cthree hbd hbc hcd.symm]
  have hR3 : R3.card = W.card - 3 := by
    rw [card_sdiff (sthree ha hc hb), cthree hac hab hbc.symm]
  have hcover : L ⊆ (R1.image (fun z => ({b, c, z} : Finset α)) ∪
      R2.image (fun z => ({b, d, z} : Finset α))) ∪ R3.image (fun z => ({a, c, z} : Finset α)) := by
    intro T hT
    obtain ⟨hTW, hT3⟩ := mem_powersetCard.mp (hL hT)
    obtain ⟨h1, h2, h3⟩ := h T hT
    by_cases hbT : b ∈ T
    · by_cases hcT : c ∈ T
      · obtain ⟨z, hz, hzb, hzc, hzT⟩ := exists_third hT3 hbT hcT hbc
        refine mem_union_left _ (mem_union_left _ (mem_image.mpr
          ⟨z, mem_sdiff.mpr ⟨hTW hz, ?_⟩, hzT⟩))
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hzb, hzc⟩
      · have hdT : d ∈ T := h3.resolve_left hcT
        obtain ⟨z, hz, hzb, hzd, hzT⟩ := exists_third hT3 hbT hdT hbd
        refine mem_union_left _ (mem_union_right _ (mem_image.mpr
          ⟨z, mem_sdiff.mpr ⟨hTW hz, ?_⟩, hzT⟩))
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hzb, hzd, fun hzc => hcT (hzc ▸ hz)⟩
    · have haT : a ∈ T := h1.resolve_right hbT
      have hcT : c ∈ T := h2.resolve_left hbT
      obtain ⟨z, hz, hza, hzc, hzT⟩ := exists_third hT3 haT hcT hac
      refine mem_union_right _ (mem_image.mpr ⟨z, mem_sdiff.mpr ⟨hTW hz, ?_⟩, hzT⟩)
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hza, hzc, fun hzb => hbT (hzb ▸ hz)⟩
  have h1 := (card_le_card hcover).trans (card_union_le _ _)
  have h2 := card_union_le (R1.image (fun z => ({b, c, z} : Finset α)))
    (R2.image (fun z => ({b, d, z} : Finset α)))
  have i1 : (R1.image (fun z => ({b, c, z} : Finset α))).card ≤ R1.card := card_image_le
  have i2 : (R2.image (fun z => ({b, d, z} : Finset α))).card ≤ R2.card := card_image_le
  have i3 : (R3.image (fun z => ({a, c, z} : Finset α))).card ≤ R3.card := card_image_le
  omega

/-- 同じ上限（三角形型）: 点対 ab, bc, ca の全てと交わる 3 点集合は高々 `3w-8` 本. -/
theorem triangle_bound (W : Finset α) {a b c : α} (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (L : Finset (Finset α))
    (hL : L ⊆ W.powersetCard 3)
    (h : ∀ T ∈ L, (a ∈ T ∨ b ∈ T) ∧ (b ∈ T ∨ c ∈ T) ∧ (c ∈ T ∨ a ∈ T)) :
    L.card ≤ 3 * W.card - 8 :=
  path_bound W ha hb hc ha hab hac hbc hab.symm hac.symm L hL h

/-- 「交差族で共通点なしなら 3w-8 本以下」は w = 5 では偽: 10 本 > 7 本. -/
theorem three_w_sub_eight_fails_at_five :
    ∃ L : Finset (Finset (Fin 5)), (∀ T ∈ L, T.card = 3) ∧
      (∀ S ∈ L, ∀ T ∈ L, ¬ Disjoint S T) ∧ (¬ ∃ x, ∀ T ∈ L, x ∈ T) ∧ 3 * 5 - 8 < L.card :=
  ⟨univ.powersetCard 3, by decide, by decide, by decide, by decide⟩

#print axioms card_blocked_triples
#print axioms triangle_bound
#print axioms path_bound
#print axioms three_w_sub_eight_fails_at_five

end SsAux
