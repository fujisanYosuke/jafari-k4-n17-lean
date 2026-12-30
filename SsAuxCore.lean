import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Push

/-!
# 二枝再帰（最小次数点の「削除＋復元」）

独立レビュー（2026-12-25, Claude Opus 5.6）用の自前形式化. 既存リポジトリの宣言には依存しない.

* `SsAux.valid A Y P c` : `P ⊆ R ⊆ Y`, `c ≤ |R|`, `R \ P` の各点が `R` 内の辺で覆われる `R` の族.
* `SsAux.Good s e u c t` : `|Y| = s`, `e ≤ |A|`, `|P| ≤ u`, `Y \ P` の各点が非孤立なら `t ≤ |valid A Y P c|`.
* `SsAux.Good.step` : 二枝再帰.
-/
namespace SsAux
open Finset

variable {α : Type*} [DecidableEq α]

/-- `x` を含む辺の個数. -/
def deg (A : Finset (Finset α)) (x : α) : ℕ := (A.filter (fun E => x ∈ E)).card

/-- `s` 点台で `j` 点以下の集合に塞がれ得る点の次数の上限 `C(s-1,3) - C(s-1-j,3)`. -/
def gcap (s j : ℕ) : ℕ := (s - 1).choose 3 - (s - 1 - j).choose 3

/-- 数える対象の族. -/
def valid (A : Finset (Finset α)) (Y P : Finset α) (c : ℕ) : Finset (Finset α) :=
  Y.powerset.filter
    (fun R => P ⊆ R ∧ c ≤ R.card ∧ ∀ x ∈ R, x ∉ P → ∃ E ∈ A, x ∈ E ∧ E ⊆ R)

/-- 再帰の状態に課す仮定. -/
structure State (A : Finset (Finset α)) (Y P : Finset α) : Prop where
  unif : ∀ E ∈ A, E.card = 4
  sub : ∀ E ∈ A, E ⊆ Y
  prot : P ⊆ Y
  cov : ∀ x ∈ Y, x ∉ P → ∃ E ∈ A, x ∈ E

theorem mem_valid {A : Finset (Finset α)} {Y P R : Finset α} {c : ℕ} :
    R ∈ valid A Y P c ↔ R ⊆ Y ∧ P ⊆ R ∧ c ≤ R.card ∧
      ∀ x ∈ R, x ∉ P → ∃ E ∈ A, x ∈ E ∧ E ⊆ R := by
  unfold valid
  rw [mem_filter, mem_powerset]

/-- `j` 点以下の `S` が `x` の全辺と交わるなら, `x` の次数は `gcap` 以下. -/
theorem deg_le_of_blocked {A : Finset (Finset α)} {Y S : Finset α} {x : α}
    (hu : ∀ E ∈ A, E.card = 4) (hY : ∀ E ∈ A, E ⊆ Y) (hx : x ∈ Y) (hS : S ⊆ Y)
    (hxS : x ∉ S) {j : ℕ} (hj : S.card ≤ j)
    (hb : ∀ E ∈ A, x ∈ E → ¬ Disjoint E S) : deg A x ≤ gcap Y.card j := by
  have hxe : (Y.erase x).card = Y.card - 1 := card_erase_of_mem hx
  have hSsub : S ⊆ Y.erase x := fun y hy =>
    mem_erase.mpr ⟨fun h => hxS (h ▸ hy), hS hy⟩
  have h1 : (A.filter (fun E => x ∈ E)).card ≤
      ((Y.erase x).powersetCard 3 \ ((Y.erase x) \ S).powersetCard 3).card := by
    apply card_le_card_of_injOn (fun E => E.erase x)
    · intro E hE
      obtain ⟨hEA, hxE⟩ := mem_filter.mp hE
      apply mem_sdiff.mpr
      refine ⟨mem_powersetCard.mpr ⟨erase_subset_erase x (hY E hEA), ?_⟩, ?_⟩
      · rw [card_erase_of_mem hxE, hu E hEA]
      · intro hmem
        have hsub := (mem_powersetCard.mp hmem).1
        apply hb E hEA hxE
        rw [disjoint_left]
        intro y hyE hyS
        have hyx : y ≠ x := fun h => hxS (h ▸ hyS)
        exact (mem_sdiff.mp (hsub (mem_erase.mpr ⟨hyx, hyE⟩))).2 hyS
    · intro E hE F hF hEF
      have hxE := (mem_filter.mp hE).2
      have hxF := (mem_filter.mp hF).2
      have h := congrArg (insert x) hEF
      simpa only [insert_erase hxE, insert_erase hxF] using h
  have h2 : ((Y.erase x).powersetCard 3 \ ((Y.erase x) \ S).powersetCard 3).card =
      (Y.card - 1).choose 3 - (Y.card - 1 - S.card).choose 3 := by
    rw [card_sdiff (powersetCard_mono sdiff_subset), card_powersetCard, card_powersetCard,
      card_sdiff hSsub, hxe]
  have h3 : (Y.card - 1 - j).choose 3 ≤ (Y.card - 1 - S.card).choose 3 :=
    Nat.choose_le_choose 3 (by omega)
  unfold deg gcap
  omega

/-- 大きさ `j` 以下の部分集合の個数. -/
theorem card_small_subsets (W : Finset α) (j : ℕ) :
    (W.powerset.filter (fun S => S.card ≤ j)).card = ∑ i ∈ range (j + 1), W.card.choose i := by
  have h : W.powerset.filter (fun S => S.card ≤ j) =
      (range (j + 1)).biUnion (fun i => W.powersetCard i) := by
    ext S
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨S.card, by omega, h1, rfl⟩
    · rintro ⟨i, hi, h1, h2⟩
      exact ⟨h1, by omega⟩
  rw [h, card_biUnion]
  · exact sum_congr rfl (fun i _ => card_powersetCard i W)
  · intro i _ k _ hik
    exact pairwise_disjoint_powersetCard W hik

/-- 基底: 自由点の次数が全て `gcap` を超えるなら, `j` 点以下を除いた集合は全て数えられる. -/
theorem base_bound {A : Finset (Finset α)} {Y P : Finset α} {c j : ℕ} (h : State A Y P)
    (hc : c + j ≤ Y.card) (hdeg : ∀ x ∈ Y, x ∉ P → gcap Y.card j < deg A x) :
    ∑ i ∈ range (j + 1), (Y.card - P.card).choose i ≤ (valid A Y P c).card := by
  rw [← card_sdiff h.prot, ← card_small_subsets]
  apply card_le_card_of_injOn (fun S => Y \ S)
  · intro S hS
    obtain ⟨hSW, hSj⟩ := mem_filter.mp hS
    have hSW := mem_powerset.mp hSW
    have hSY : S ⊆ Y := hSW.trans sdiff_subset
    apply mem_valid.mpr
    refine ⟨sdiff_subset, ?_, ?_, ?_⟩
    · intro x hx
      exact mem_sdiff.mpr ⟨h.prot hx, fun hxS => (mem_sdiff.mp (hSW hxS)).2 hx⟩
    · have := card_sdiff hSY
      show c ≤ (Y \ S).card
      omega
    · intro x hx hxP
      obtain ⟨hxY, hxS⟩ := mem_sdiff.mp hx
      by_contra hno
      push_neg at hno
      have hle := deg_le_of_blocked h.unif h.sub hxY hSY hxS hSj (by
        intro E hE hxE hd
        exact hno E hE hxE
          (fun y hy => mem_sdiff.mpr ⟨h.sub E hE hy, disjoint_left.mp hd hy⟩))
      have := hdeg x hxY hxP
      omega
  · intro S hS T hT hST
    have hS' : S ⊆ Y := (mem_powerset.mp (mem_filter.mp hS).1).trans sdiff_subset
    have hT' : T ⊆ Y := (mem_powerset.mp (mem_filter.mp hT).1).trans sdiff_subset
    have h := congrArg (fun U => Y \ U) hST
    simpa only [sdiff_sdiff_eq_self hS', sdiff_sdiff_eq_self hT'] using h

/-- 分岐: 次数 `g` 以下の自由点があるとき, 最小次数点 `v` と同時に孤立する `q` 点を台から消す.
`v ∉ R` の枝と, `v` の辺を1本固定した `v ∈ R` の枝は互いに素で, どちらも小さい台の数え上げに帰着する. -/
theorem branch_bound {A : Finset (Finset α)} {Y P : Finset α} (h : State A Y P) {g : ℕ} (c : ℕ)
    (hlow : ∃ x ∈ Y, x ∉ P ∧ deg A x ≤ g) :
    ∃ (q : ℕ) (A' : Finset (Finset α)) (Y' P' : Finset α),
      1 ≤ q ∧ q ≤ 4 ∧ q ≤ Y.card ∧ State A' Y' P ∧ State A' Y' P' ∧
      Y'.card = Y.card - q ∧
      A.card - min g ((Y.card - q).choose (4 - q)) ≤ A'.card ∧
      P'.card ≤ P.card + (4 - q) ∧
      (valid A' Y' P c).card + (valid A' Y' P' (c - q)).card ≤ (valid A Y P c).card := by
  obtain ⟨x0, hx0Y, hx0P, hx0⟩ := hlow
  obtain ⟨v, hv, hmin⟩ := exists_min_image (Y \ P) (deg A) ⟨x0, mem_sdiff.mpr ⟨hx0Y, hx0P⟩⟩
  obtain ⟨hvY, hvP⟩ := mem_sdiff.mp hv
  have hvg : deg A v ≤ g := (hmin x0 (mem_sdiff.mpr ⟨hx0Y, hx0P⟩)).trans hx0
  -- 消失点の集合 Q
  obtain ⟨Q, hQdef⟩ : ∃ Q : Finset α,
      Q = (Y \ P).filter (fun w => ∀ E ∈ A, w ∈ E → v ∈ E) := ⟨_, rfl⟩
  have hvQ : v ∈ Q := by
    rw [hQdef]
    exact mem_filter.mpr ⟨hv, fun E _ h => h⟩
  have hQE : ∀ E ∈ A, v ∈ E → Q ⊆ E := by
    intro E hE hvE w hw
    rw [hQdef] at hw
    obtain ⟨hwYP, hwv⟩ := mem_filter.mp hw
    have hsub : A.filter (fun E => w ∈ E) ⊆ A.filter (fun E => v ∈ E) := by
      intro F hF
      obtain ⟨hFA, hwF⟩ := mem_filter.mp hF
      exact mem_filter.mpr ⟨hFA, hwv F hFA hwF⟩
    have heq := eq_of_subset_of_card_le hsub (hmin w hwYP)
    have hmem : E ∈ A.filter (fun E => w ∈ E) := heq.symm ▸ mem_filter.mpr ⟨hE, hvE⟩
    exact (mem_filter.mp hmem).2
  have hQY : Q ⊆ Y := by
    rw [hQdef]
    exact (filter_subset _ _).trans sdiff_subset
  have hQP : ∀ x ∈ Q, x ∉ P := by
    intro x hx
    rw [hQdef] at hx
    exact (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hQv : ∀ x ∈ Q, ∀ E ∈ A, x ∈ E → v ∈ E := by
    intro x hx
    rw [hQdef] at hx
    exact (mem_filter.mp hx).2
  obtain ⟨E0, hE0, hvE0⟩ := h.cov v hvY hvP
  have hQE0 := hQE E0 hE0 hvE0
  have hq1 : 1 ≤ Q.card := card_pos.mpr ⟨v, hvQ⟩
  have hq4 : Q.card ≤ 4 := (card_le_card hQE0).trans (h.unif E0 hE0).le
  obtain ⟨A', hA'def⟩ : ∃ A' : Finset (Finset α), A' = A.filter (fun E => v ∉ E) := ⟨_, rfl⟩
  have hA' : ∀ E, E ∈ A' ↔ E ∈ A ∧ v ∉ E := by
    intro E
    rw [hA'def, mem_filter]
  have hA'Y : ∀ E ∈ A', E ⊆ Y \ Q := by
    intro E hE y hy
    obtain ⟨hEA, hvE⟩ := (hA' E).mp hE
    exact mem_sdiff.mpr ⟨h.sub E hEA hy, fun hyQ => hvE (hQv y hyQ E hEA hy)⟩
  have hdegQ : deg A v ≤ (Y.card - Q.card).choose (4 - Q.card) := by
    rw [← card_sdiff hQY, ← card_powersetCard]
    apply card_le_card_of_injOn (fun E => E \ Q)
    · intro E hE
      obtain ⟨hEA, hvE⟩ := mem_filter.mp hE
      refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff (h.sub E hEA) Subset.rfl, ?_⟩
      rw [card_sdiff (hQE E hEA hvE), h.unif E hEA]
    · intro E hE F hF hEF
      obtain ⟨hEA, hvE⟩ := mem_filter.mp hE
      obtain ⟨hFA, hvF⟩ := mem_filter.mp hF
      have h' := congrArg (fun S => S ∪ Q) hEF
      simpa only [sdiff_union_of_subset (hQE E hEA hvE),
        sdiff_union_of_subset (hQE F hFA hvF)] using h'
  have hcard : deg A v + A'.card = A.card := by
    rw [hA'def]
    exact filter_card_add_filter_neg_card_eq_card (s := A) (fun E => v ∈ E)
  have hcov' : ∀ x ∈ Y \ Q, x ∉ P → ∃ E ∈ A', x ∈ E := by
    intro x hx hxP
    obtain ⟨hxY, hxQ⟩ := mem_sdiff.mp hx
    by_contra hno
    push_neg at hno
    apply hxQ
    rw [hQdef]
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxY, hxP⟩, ?_⟩
    intro E hE hxE
    by_contra hvE
    exact hno E ((hA' E).mpr ⟨hE, hvE⟩) hxE
  have hPY' : P ⊆ Y \ Q := fun x hx =>
    mem_sdiff.mpr ⟨h.prot hx, fun hxQ => hQP x hxQ hx⟩
  have hunif' : ∀ E ∈ A', E.card = 4 := fun E hE => h.unif E ((hA' E).mp hE).1
  refine ⟨Q.card, A', Y \ Q, P ∪ (E0 \ Q), hq1, hq4, card_le_card hQY,
    ⟨hunif', hA'Y, hPY', hcov'⟩, ⟨hunif', hA'Y, ?_, ?_⟩, card_sdiff hQY, ?_, ?_, ?_⟩
  · exact union_subset hPY' (sdiff_subset_sdiff (h.sub E0 hE0) Subset.rfl)
  · intro x hx hxP
    exact hcov' x hx (fun h' => hxP (mem_union_left _ h'))
  · have hm : deg A v ≤ min g ((Y.card - Q.card).choose (4 - Q.card)) := le_min hvg hdegQ
    omega
  · refine (card_union_le _ _).trans ?_
    rw [card_sdiff hQE0, h.unif E0 hE0]
  · -- 数え上げ
    have hinj : Set.InjOn (fun R : Finset α => R ∪ Q)
        (valid A' (Y \ Q) (P ∪ (E0 \ Q)) (c - Q.card) : Set (Finset α)) := by
      intro R hR S hS hRS
      have hRQ : Disjoint R Q := by
        have := (mem_valid.mp (mem_coe.mp hR)).1
        exact disjoint_left.mpr (fun x hx => (mem_sdiff.mp (this hx)).2)
      have hSQ : Disjoint S Q := by
        have := (mem_valid.mp (mem_coe.mp hS)).1
        exact disjoint_left.mpr (fun x hx => (mem_sdiff.mp (this hx)).2)
      have h' := congrArg (fun U => U \ Q) hRS
      simpa only [union_sdiff_cancel_right hRQ, union_sdiff_cancel_right hSQ] using h'
    rw [← card_image_of_injOn hinj, ← card_union_of_disjoint]
    · apply card_le_card
      apply union_subset
      · intro R hR
        obtain ⟨hRY, hPR, hcR, hcovR⟩ := mem_valid.mp hR
        refine mem_valid.mpr ⟨hRY.trans sdiff_subset, hPR, hcR, ?_⟩
        intro x hx hxP
        obtain ⟨E, hE, hxE, hER⟩ := hcovR x hx hxP
        exact ⟨E, ((hA' E).mp hE).1, hxE, hER⟩
      · intro R hR
        obtain ⟨S, hS, rfl⟩ := mem_image.mp hR
        obtain ⟨hSY, hPS, hcS, hcovS⟩ := mem_valid.mp hS
        have hSQ : Disjoint S Q :=
          disjoint_left.mpr (fun x hx => (mem_sdiff.mp (hSY hx)).2)
        have hE0S : E0 ⊆ S ∪ Q := by
          intro y hy
          by_cases hyQ : y ∈ Q
          · exact mem_union_right _ hyQ
          · exact mem_union_left _ (hPS (mem_union_right _ (mem_sdiff.mpr ⟨hy, hyQ⟩)))
        refine mem_valid.mpr ⟨union_subset (hSY.trans sdiff_subset) hQY,
          (subset_union_left.trans hPS).trans subset_union_left, ?_, ?_⟩
        · rw [card_union_of_disjoint hSQ]
          omega
        · intro x hx hxP
          by_cases hxE0 : x ∈ E0
          · exact ⟨E0, hE0, hxE0, hE0S⟩
          · have hxS : x ∈ S := by
              rcases mem_union.mp hx with h' | h'
              · exact h'
              · exact absurd (hQE0 h') hxE0
            have hxP' : x ∉ P ∪ (E0 \ Q) := by
              intro h'
              rcases mem_union.mp h' with h'' | h''
              · exact hxP h''
              · exact hxE0 (mem_sdiff.mp h'').1
            obtain ⟨E, hE, hxE, hES⟩ := hcovS x hxS hxP'
            exact ⟨E, ((hA' E).mp hE).1, hxE, hES.trans subset_union_left⟩
    · apply disjoint_left.mpr
      intro R hR hR'
      obtain ⟨S, _, rfl⟩ := mem_image.mp hR'
      have := (mem_valid.mp hR).1 (mem_union_right S hvQ)
      exact (mem_sdiff.mp this).2 hvQ

/-- 状態の下界についての主張. `|Y| = s`, `e ≤ |A|`, `|P| ≤ u` の全ての状態で `t ≤ |valid A Y P c|`. -/
def Good (s e u c t : ℕ) : Prop :=
  ∀ (α : Type) [DecidableEq α] (A : Finset (Finset α)) (Y P : Finset α),
    State A Y P → Y.card = s → e ≤ A.card → P.card ≤ u → t ≤ (valid A Y P c).card

theorem Good.zero (s e u c : ℕ) : Good s e u c 0 :=
  fun _ _ _ _ _ _ _ _ _ => Nat.zero_le _

theorem Good.one {s e u c : ℕ} (hc : c ≤ s) : Good s e u c 1 := by
  intro α _ A Y P h hs _ _
  apply card_pos.mpr
  refine ⟨Y, mem_valid.mpr ⟨Subset.rfl, h.prot, by omega, ?_⟩⟩
  intro x hx hxP
  obtain ⟨E, hE, hxE⟩ := h.cov x hx hxP
  exact ⟨E, hE, hxE, h.sub E hE⟩

/-- 辺数が `C(s,4)` を超える状態は存在しない. -/
theorem Good.vacuous {s e u c t : ℕ} (he : s.choose 4 < e) : Good s e u c t := by
  intro α _ A Y P h hs heA _
  exfalso
  have hsub : A ⊆ Y.powersetCard 4 := fun E hE =>
    mem_powersetCard.mpr ⟨h.sub E hE, h.unif E hE⟩
  have := card_le_card hsub
  rw [card_powersetCard, hs] at this
  omega

theorem Good.mono {s e u c t e' u' c' t' : ℕ} (h : Good s e u c t)
    (he : e ≤ e') (hu : u' ≤ u) (hc : c' ≤ c) (ht : t' ≤ t) : Good s e' u' c' t' := by
  intro α _ A Y P hst hs heA hP
  refine ht.trans ((h α A Y P hst hs (he.trans heA) (hP.trans hu)).trans (card_le_card ?_))
  intro R hR
  obtain ⟨h1, h2, h3, h4⟩ := mem_valid.mp hR
  exact mem_valid.mpr ⟨h1, h2, hc.trans h3, h4⟩

/-- 二枝再帰. -/
theorem Good.step {s e u c t : ℕ} (j : ℕ) (hcj : c + j ≤ s)
    (ht : t ≤ ∑ i ∈ range (j + 1), (s - u).choose i)
    (hq : ∀ q, 1 ≤ q → q ≤ 4 → q ≤ s → ∃ t₁ t₂, t ≤ t₁ + t₂ ∧
      Good (s - q) (e - min (gcap s j) ((s - q).choose (4 - q))) u c t₁ ∧
      Good (s - q) (e - min (gcap s j) ((s - q).choose (4 - q))) (u + (4 - q)) (c - q) t₂) :
    Good s e u c t := by
  intro α _ A Y P h hs he hP
  by_cases hlow : ∃ x ∈ Y, x ∉ P ∧ deg A x ≤ gcap s j
  · obtain ⟨q, A', Y', P', hq1, hq4, hqs, h1, h2, hY', hA', hP', hcount⟩ :=
      branch_bound h c hlow
    rw [hs] at hqs hY' hA'
    obtain ⟨t₁, t₂, ht12, hg1, hg2⟩ := hq q hq1 hq4 hqs
    have he' : e - min (gcap s j) ((s - q).choose (4 - q)) ≤ A'.card := by omega
    have b1 := hg1 α A' Y' P h1 hY' he' hP
    have b2 := hg2 α A' Y' P' h2 hY' he' (by omega)
    omega
  · push_neg at hlow
    have hb := base_bound (c := c) (j := j) h (by omega)
      (by intro x hx hxP; rw [hs]; exact hlow x hx hxP)
    refine ht.trans (le_trans ?_ hb)
    apply sum_le_sum
    intro i _
    exact Nat.choose_le_choose i (by omega)

#print axioms Good.step

end SsAux
