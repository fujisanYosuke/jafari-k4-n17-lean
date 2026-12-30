import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-! 2026-12-06 証明候補の対象。命題の定義は証明の宣言ではない。 -/
namespace Jafari
open Finset

variable {α : Type*} [DecidableEq α]

/-- 空部分族の和を加えない生成和族。重複した和は一度だけ数える。 -/
def generated (A : Finset (Finset α)) : Finset (Finset α) :=
  (A.powerset.filter (fun B => B.Nonempty)).image (fun B => B.biUnion id)

def largeCount (F : Finset (Finset α)) : Nat :=
  (F.filter (fun S => 17 ≤ S.card)).card

def uniformFour (A : Finset (Finset α)) : Prop :=
  ∀ S ∈ A, S.card = 4

def unionClosed (F : Finset (Finset α)) : Prop :=
  ∀ S ∈ F, ∀ T ∈ F, S ∪ T ∈ F

/-- 最大元を優先し、同じ場合は対称差の最小元を含む側を先とする。 -/
def maxLexLT (S T : Finset Nat) : Prop :=
  S.sup id < T.sup id ∨
  (S.sup id = T.sup id ∧ ∃ x ∈ S, x ∉ T ∧
    ∀ y ∈ (S \ T) ∪ (T \ S), x ≤ y)

/-- [19] の全4集合。原典と同じ1始まり。 -/
def fourSets19 : Finset (Finset Nat) := (Finset.Icc 1 19).powersetCard 4

noncomputable def initialFamily (N : Nat) : Finset (Finset Nat) := by
  classical
  exact fourSets19.filter (fun S =>
    (fourSets19.filter (fun T => maxLexLT T S)).card < N)

noncomputable def predicted (N : Nat) : Nat := largeCount (generated (initialFamily N))

/-- 原典 Conjecture 1.2 の指定区間。台の大きさには制限を置かない。 -/
def Conjecture : Prop :=
  ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)) (N : Nat),
    3061 ≤ N → N ≤ 3876 → unionClosed F →
    (F.filter (fun S => S.card = 4)).card = N → predicted N ≤ largeCount F

/-- 証明候補が扱う生成子版。原典版との同値性は別途証明する。 -/
def GeneratorConjecture : Prop :=
  ∀ (α : Type) [DecidableEq α] (A : Finset (Finset α)) (N : Nat),
    3061 ≤ N → N ≤ 3876 → uniformFour A → A.card = N →
    predicted N ≤ largeCount (generated A)

/-- 改訂証明冒頭の強い補助命題。主予想とは区別する。 -/
def LargeSupportBound : Prop :=
  ∀ (α : Type) [DecidableEq α] (A : Finset (Finset α)),
    uniformFour A → 3061 ≤ A.card → 20 ≤ (A.biUnion id).card →
    191 ≤ largeCount (generated A)

theorem mem_generated_iff (A : Finset (Finset α)) (S : Finset α) :
    S ∈ generated A ↔ ∃ B ⊆ A, B.Nonempty ∧ B.biUnion id = S := by
  simp [generated, and_assoc]

#print axioms mem_generated_iff

theorem generator_mem (A : Finset (Finset α)) {S : Finset α} (h : S ∈ A) :
    S ∈ generated A := by
  apply (mem_generated_iff A S).2
  refine ⟨{S}, ?_, by simp, by simp⟩
  simpa using h

theorem generated_mono {A B : Finset (Finset α)} (h : A ⊆ B) :
    generated A ⊆ generated B := by
  intro S hS
  obtain ⟨C, hC, hn, he⟩ := (mem_generated_iff A S).1 hS
  exact (mem_generated_iff B S).2 ⟨C, fun x hx => h (hC hx), hn, he⟩

theorem generated_unionClosed (A : Finset (Finset α)) : unionClosed (generated A) := by
  intro S hS T hT
  obtain ⟨B, hB, hnB, rfl⟩ := (mem_generated_iff A S).1 hS
  obtain ⟨C, hC, hnC, rfl⟩ := (mem_generated_iff A T).1 hT
  apply (mem_generated_iff A _).2
  refine ⟨B ∪ C, union_subset hB hC, hnB.mono subset_union_left, ?_⟩
  ext x
  simp only [mem_biUnion, mem_union, id_eq, or_and_right, exists_or]

#print axioms generator_mem
#print axioms generated_mono
#print axioms generated_unionClosed

/-- 同じ大きさの生成子の和は、新しい同サイズの集合を作らない。 -/
theorem four_layer_preserved (A : Finset (Finset α)) (hA : uniformFour A)
    {S : Finset α} (hS : S.card = 4) : S ∈ generated A ↔ S ∈ A := by
  constructor
  · intro h
    obtain ⟨B, hB, hn, he⟩ := (mem_generated_iff A S).1 h
    obtain ⟨T, hT⟩ := hn
    have htA := hB hT
    have htS : T ⊆ S := by
      rw [← he]
      exact subset_biUnion_of_mem id hT
    have heq : T = S := eq_of_subset_of_card_le htS (by rw [hS, hA T htA])
    simpa [heq] using htA
  · exact generator_mem A

#print axioms four_layer_preserved

theorem generated_subset_closed {A F : Finset (Finset α)}
    (hF : unionClosed F) (hAF : A ⊆ F) : generated A ⊆ F := by
  intro S hS
  obtain ⟨B, hB, hn, rfl⟩ := (mem_generated_iff A S).1 hS
  have aux : ∀ B : Finset (Finset α), B ⊆ F → B.Nonempty → B.biUnion id ∈ F := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | @insert T B hT ih =>
      intro hsub hn
      by_cases hb : B.Nonempty
      · rw [biUnion_insert]
        exact hF T (hsub (mem_insert_self _ _)) _
          (ih (fun x hx => hsub (mem_insert_of_mem hx)) hb)
      · have he : B = ∅ := not_nonempty_iff_eq_empty.mp hb
        simpa [he] using hsub (mem_insert_self T B)
  exact aux B (fun x hx => hAF (hB hx)) hn

omit [DecidableEq α] in
theorem largeCount_mono {F G : Finset (Finset α)} (h : F ⊆ G) :
    largeCount F ≤ largeCount G := by
  apply card_le_card
  intro S hS
  obtain ⟨hs, hc⟩ := mem_filter.mp hS
  exact mem_filter.mpr ⟨h hs, hc⟩

theorem conjecture_iff_generator : Conjecture ↔ GeneratorConjecture := by
  constructor
  · intro h α inst A N hlo hhi hu hn
    apply h α (generated A) N hlo hhi (generated_unionClosed A)
    have he : (generated A).filter (fun S => S.card = 4) = A := by
      ext S
      constructor
      · intro hs
        obtain ⟨hg, hc⟩ := mem_filter.mp hs
        exact (four_layer_preserved A hu hc).1 hg
      · intro hs
        exact mem_filter.mpr ⟨generator_mem A hs, hu S hs⟩
    rw [he, hn]
  · intro h α inst F N hlo hhi hc hn
    let A := F.filter (fun S => S.card = 4)
    have hu : uniformFour A := by
      intro S hs
      exact (mem_filter.mp hs).2
    have hg := h α A N hlo hhi hu hn
    exact hg.trans (largeCount_mono (generated_subset_closed hc (filter_subset _ _)))

#print axioms generated_subset_closed
#print axioms largeCount_mono
#print axioms conjecture_iff_generator

/-- 原典の自然数は正整数。Leanの0を明示的に除外する。 -/
def positiveFour (S : Finset Nat) : Prop := S.card = 4 ∧ ∀ x ∈ S, 1 ≤ x

/-- 自然数全体での先行集合。上限は固定19ではなく対象Sの最大元。 -/
noncomputable def predecessors (S : Finset Nat) : Finset (Finset Nat) := by
  classical
  exact ((Icc 1 (S.sup id)).powersetCard 4).filter (fun T => maxLexLT T S)

/-- 無限の正整数台での順位による初期部分。 -/
def globalInitial (N : Nat) (S : Finset Nat) : Prop :=
  positiveFour S ∧ (predecessors S).card < N

noncomputable local instance (S T : Finset Nat) : Decidable (maxLexLT S T) := Classical.propDecidable _

theorem maxLexLT_sup_le {S T : Finset Nat} (h : maxLexLT S T) :
    S.sup id ≤ T.sup id := by
  rcases h with h | ⟨h, _⟩
  · exact Nat.le_of_lt h
  · exact Nat.le_of_eq h

theorem mem_predecessors (S T : Finset Nat) :
    T ∈ predecessors S ↔ positiveFour T ∧ maxLexLT T S := by
  classical
  simp only [predecessors, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨hsub, hc⟩, hlt⟩
    exact ⟨⟨hc, fun x hx => (mem_Icc.mp (hsub hx)).1⟩, hlt⟩
  · rintro ⟨⟨hc, hp⟩, hlt⟩
    refine ⟨⟨?_, hc⟩, hlt⟩
    intro x hx
    exact mem_Icc.mpr ⟨hp x hx, (le_sup (f := id) hx).trans (maxLexLT_sup_le hlt)⟩

theorem predecessors_eq_on19 {S : Finset Nat} (hS : S ∈ fourSets19) :
    predecessors S = fourSets19.filter (fun T => maxLexLT T S) := by
  classical
  have hb : S.sup id ≤ 19 := by
    apply Finset.sup_le
    intro x hx
    exact (mem_Icc.mp ((mem_powersetCard.mp hS).1 hx)).2
  ext T
  rw [mem_predecessors, mem_filter]
  constructor
  · rintro ⟨⟨hc, hp⟩, hlt⟩
    refine ⟨mem_powersetCard.mpr ⟨?_, hc⟩, hlt⟩
    intro x hx
    exact mem_Icc.mpr ⟨hp x hx, ((le_sup (f := id) hx).trans
      (maxLexLT_sup_le hlt)).trans hb⟩
  · rintro ⟨ht, hlt⟩
    exact ⟨⟨(mem_powersetCard.mp ht).2,
      fun x hx => (mem_Icc.mp ((mem_powersetCard.mp ht).1 hx)).1⟩, hlt⟩

theorem card_fourSets19 : fourSets19.card = 3876 := by
  rw [fourSets19, card_powersetCard]
  decide

theorem outside19_has_many_predecessors {S : Finset Nat}
    (hp : positiveFour S) (hout : S ∉ fourSets19) : 3876 ≤ (predecessors S).card := by
  classical
  have hb : 19 < S.sup id := by
    apply Nat.lt_of_not_ge
    intro hs
    apply hout
    apply mem_powersetCard.mpr
    refine ⟨?_, hp.1⟩
    intro x hx
    exact mem_Icc.mpr ⟨hp.2 x hx, (le_sup (f := id) hx).trans hs⟩
  rw [← card_fourSets19]
  apply card_le_card
  intro T ht
  apply (mem_predecessors S T).2
  obtain ⟨hsub, hc⟩ := mem_powersetCard.mp ht
  refine ⟨⟨hc, fun x hx => (mem_Icc.mp (hsub hx)).1⟩, Or.inl ?_⟩
  have htmax : T.sup id ≤ 19 := Finset.sup_le (fun x hx => (mem_Icc.mp (hsub hx)).2)
  exact htmax.trans_lt hb

/-- 指定区間を含むN≤3876で、19点の制限は比較族を変えない。 -/
theorem initialFamily_iff_global (N : Nat) (hN : N ≤ 3876) (S : Finset Nat) :
    S ∈ initialFamily N ↔ globalInitial N S := by
  classical
  constructor
  · intro h
    obtain ⟨hs, hr⟩ := mem_filter.mp h
    refine ⟨⟨(mem_powersetCard.mp hs).2,
      fun x hx => (mem_Icc.mp ((mem_powersetCard.mp hs).1 hx)).1⟩, ?_⟩
    rwa [predecessors_eq_on19 hs]
  · rintro ⟨hp, hr⟩
    have hs : S ∈ fourSets19 := by
      by_cases hn : S ∈ fourSets19
      · exact hn
      · exact False.elim ((Nat.not_lt_of_ge (hN.trans
          (outside19_has_many_predecessors hp hn))) hr)
    apply mem_filter.mpr
    exact ⟨hs, by rwa [← predecessors_eq_on19 hs]⟩

#print axioms initialFamily_iff_global
#print axioms mem_predecessors
#print axioms card_fourSets19
#print axioms maxLexLT_sup_le
#print axioms predecessors_eq_on19
#print axioms outside19_has_many_predecessors

/-- 非空集合の生成性は、内部の生成子による各点の被覆と同値。 -/
theorem generated_iff_covered (A : Finset (Finset α)) (S : Finset α)
    (hn : S.Nonempty) :
    S ∈ generated A ↔ ∀ x ∈ S, ∃ E ∈ A, E ⊆ S ∧ x ∈ E := by
  classical
  constructor
  · intro hg x hx
    obtain ⟨B, hB, hb, he⟩ := (mem_generated_iff A S).1 hg
    have hxb : x ∈ B.biUnion id := he.symm ▸ hx
    obtain ⟨E, hE, hxE⟩ := mem_biUnion.mp hxb
    refine ⟨E, hB hE, ?_, hxE⟩
    rw [← he]
    exact subset_biUnion_of_mem id hE
  · intro hc
    let B := A.filter (fun E => E ⊆ S)
    have hb : B.Nonempty := by
      obtain ⟨x, hx⟩ := hn
      obtain ⟨E, hE, hsub, _⟩ := hc x hx
      exact ⟨E, mem_filter.mpr ⟨hE, hsub⟩⟩
    apply (mem_generated_iff A S).2
    refine ⟨B, filter_subset _ _, hb, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨E, hE, hxE⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hE).2 hxE
    · intro hx
      obtain ⟨E, hE, hsub, hxE⟩ := hc x hx
      exact mem_biUnion.mpr ⟨E, mem_filter.mpr ⟨hE, hsub⟩, hxE⟩

/-- 生成和は元の実台に含まれる。 -/
theorem generated_subset_support {A : Finset (Finset α)} {S : Finset α}
    (h : S ∈ generated A) : S ⊆ A.biUnion id := by
  obtain ⟨B, hB, _, rfl⟩ := (mem_generated_iff A S).1 h
  exact biUnion_subset_biUnion_of_subset_left id hB

/-- 点pを含まない生成和は、pに接続する生成子を除いても生成される。 -/
theorem generated_delete_point {A : Finset (Finset α)} {S : Finset α} {p : α}
    (h : S ∈ generated A) (hp : p ∉ S) :
    S ∈ generated (A.filter (fun E => p ∉ E)) := by
  obtain ⟨B, hB, hn, he⟩ := (mem_generated_iff A S).1 h
  apply (mem_generated_iff _ S).2
  refine ⟨B, ?_, hn, he⟩
  intro E hE
  refine mem_filter.mpr ⟨hB hE, ?_⟩
  intro hpE
  apply hp
  rw [← he]
  exact mem_biUnion.mpr ⟨E, hE, hpE⟩

#print axioms generated_iff_covered
#print axioms generated_subset_support
#print axioms generated_delete_point

def incident (A : Finset (Finset α)) (x : α) := A.filter (fun E => x ∈ E)

def remaining (A : Finset (Finset α)) (p : α) := A.filter (fun E => p ∉ E)

def vanished (A : Finset (Finset α)) (p : α) :=
  A.biUnion id \ (remaining A p).biUnion id

/-- 削除で消える点の接続辺は、削除点の接続辺に含まれる。 -/
theorem vanished_incident_subset {A : Finset (Finset α)} {p x : α}
    (hx : x ∈ vanished A p) : incident A x ⊆ incident A p := by
  intro E hE
  obtain ⟨hEA, hxE⟩ := mem_filter.mp hE
  apply mem_filter.mpr
  refine ⟨hEA, ?_⟩
  by_cases hp : p ∈ E
  · exact hp
  · exact False.elim ((mem_sdiff.mp hx).2
      (mem_biUnion.mpr ⟨E, mem_filter.mpr ⟨hEA, hp⟩, hxE⟩))

/-- 最小次数の条件により、消失点と削除点の接続辺族が一致する。 -/
theorem vanished_incident_eq {A : Finset (Finset α)} {p x : α}
    (hx : x ∈ vanished A p) (hdeg : (incident A p).card ≤ (incident A x).card) :
    incident A x = incident A p :=
  eq_of_subset_of_card_le (vanished_incident_subset hx) hdeg

/-- 保護された生成和は削除点を含まなければ消失点と交わらない。 -/
theorem protected_disjoint_vanished {A : Finset (Finset α)} {F : Finset α} {p : α}
    (hF : F ∈ generated A) (hp : p ∉ F) : Disjoint F (vanished A p) := by
  apply disjoint_left.mpr
  intro x hx hq
  exact (mem_sdiff.mp hq).2 (generated_subset_support (generated_delete_point hF hp) hx)

/-- 自由点で次数最小なら、各p辺が消失点全体を覆う。 -/
theorem vanished_subset_edge {A : Finset (Finset α)} {F E : Finset α} {p : α}
    (hprotect : Disjoint F (vanished A p))
    (hmin : ∀ x ∈ A.biUnion id, x ∉ F → (incident A p).card ≤ (incident A x).card)
    (hE : E ∈ A) (hpE : p ∈ E) : vanished A p ⊆ E := by
  intro x hx
  have hxF : x ∉ F := fun hf => disjoint_left.mp hprotect hf hx
  have heq := vanished_incident_eq hx (hmin x (mem_sdiff.mp hx).1 hxF)
  have he : E ∈ incident A x := heq.symm ▸ (mem_filter.mpr ⟨hE, hpE⟩ : E ∈ incident A p)
  exact (mem_filter.mp he).2

/-- 消失点数の上限4。最小次数の仮定を省略しない。 -/
theorem vanished_card_le_four {A : Finset (Finset α)} {F E : Finset α} {p : α}
    (hu : uniformFour A) (hprotect : Disjoint F (vanished A p))
    (hmin : ∀ x ∈ A.biUnion id, x ∉ F → (incident A p).card ≤ (incident A x).card)
    (hE : E ∈ A) (hpE : p ∈ E) : (vanished A p).card ≤ 4 := by
  have h := card_le_card (vanished_subset_edge hprotect hmin hE hpE)
  rwa [hu E hE] at h

#print axioms vanished_incident_subset
#print axioms vanished_incident_eq
#print axioms protected_disjoint_vanished
#print axioms vanished_subset_edge
#print axioms vanished_card_le_four

/-- 相異なる4集合の数は、実台の4部分集合の数以下。 -/
theorem edges_le_choose_support (A : Finset (Finset α)) (hu : uniformFour A) :
    A.card ≤ ((A.biUnion id).card).choose 4 := by
  rw [← card_powersetCard]
  apply card_le_card
  intro E hE
  exact mem_powersetCard.mpr ⟨subset_biUnion_of_mem id hE, hu E hE⟩

/-- 指定区間の入力族は実台19点未満にはならない。 -/
theorem support_at_least19 (A : Finset (Finset α)) (hu : uniformFour A)
    (he : 3061 ≤ A.card) : 19 ≤ (A.biUnion id).card := by
  apply Nat.le_of_not_lt
  intro hs
  have h18 : (A.biUnion id).card ≤ 18 := Nat.le_of_lt_succ hs
  have hb := he.trans ((edges_le_choose_support A hu).trans (Nat.choose_le_choose 4 h18))
  have hcalc : Nat.choose 18 4 = 3060 := by decide
  rw [hcalc] at hb
  exact (by decide : ¬ 3061 ≤ 3060) hb

/-- 削除点が実台にあれば消失点集合は非空。 -/
theorem point_mem_vanished {A : Finset (Finset α)} {p : α}
    (hp : p ∈ A.biUnion id) : p ∈ vanished A p := by
  apply mem_sdiff.mpr
  refine ⟨hp, ?_⟩
  intro hr
  obtain ⟨E, hE, hpE⟩ := mem_biUnion.mp hr
  exact (mem_filter.mp hE).2 hpE

theorem vanished_card_pos {A : Finset (Finset α)} {p : α}
    (hp : p ∈ A.biUnion id) : 1 ≤ (vanished A p).card :=
  card_pos.mpr ⟨p, point_mem_vanished hp⟩

#print axioms edges_le_choose_support
#print axioms support_at_least19
#print axioms point_mem_vanished
#print axioms vanished_card_pos

/-- 最大元を第1成分、正整数の順序を反転したcolexの逆順を第2成分とする。 -/
def maxLexKey (S : Finset Nat) : Nat ×ₗ (Finset.Colex Natᵒᵈ)ᵒᵈ :=
  toLex (S.sup id, Finset.Colex.toColex S)

theorem maxLexKey_injective : Function.Injective maxLexKey := by
  intro S T h
  have he := congrArg (fun z : Nat ×ₗ (Finset.Colex Natᵒᵈ)ᵒᵈ =>
    (ofLex z).2.ofColex) h
  exact he

theorem reverseColex_iff (S T : Finset Nat) :
    (Finset.Colex.toColex T : Finset.Colex Natᵒᵈ) < Finset.Colex.toColex S ↔
    ∃ x ∈ S, x ∉ T ∧ ∀ y ∈ (S \ T) ∪ (T \ S), x ≤ y := by
  classical
  rw [Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt]
  change (∃ a ∈ S, a ∉ T ∧ ∀ b ∈ T, b ∉ S → a < b) ↔ _
  constructor
  · rintro ⟨a, ha, hat, hlt⟩
    obtain ⟨x, hx, hxmin⟩ := exists_min_image (S \ T) id ⟨a, mem_sdiff.mpr ⟨ha, hat⟩⟩
    refine ⟨x, (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2, ?_⟩
    intro y hy
    rcases mem_union.mp hy with hy | hy
    · exact hxmin y hy
    · exact (hxmin a (mem_sdiff.mpr ⟨ha, hat⟩)).trans (Nat.le_of_lt
        (hlt y (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2))
  · rintro ⟨x, hx, hxt, hmin⟩
    refine ⟨x, hx, hxt, ?_⟩
    intro y hy hys
    have hle := hmin y (mem_union_right _ (mem_sdiff.mpr ⟨hy, hys⟩))
    exact lt_of_le_of_ne hle (fun he => hys (he ▸ hx))

theorem maxLexLT_iff_key (S T : Finset Nat) :
    maxLexLT S T ↔ maxLexKey S < maxLexKey T := by
  rw [maxLexKey, maxLexKey, Prod.Lex.toLex_lt_toLex]
  change _ ↔ S.sup id < T.sup id ∨ S.sup id = T.sup id ∧
    (Finset.Colex.toColex T : Finset.Colex Natᵒᵈ) < Finset.Colex.toColex S
  rw [reverseColex_iff]
  rfl

#print axioms maxLexKey_injective
#print axioms reverseColex_iff
#print axioms maxLexLT_iff_key

theorem rank_orderEmb {β : Type*} [LinearOrder β] (s : Finset β) (i : Fin s.card) :
    (s.filter (fun x => x < s.orderEmbOfFin rfl i)).card = i.val := by
  classical
  conv_lhs => arg 1; arg 2; rw [← map_orderEmbOfFin_univ s rfl]
  rw [filter_map, card_map]
  change (univ.filter (fun j : Fin s.card =>
    s.orderEmbOfFin rfl j < s.orderEmbOfFin rfl i)).card = i.val
  simp only [OrderEmbedding.lt_iff_lt]
  rw [filter_gt_eq_Iio, Fin.card_Iio]

theorem card_rank_initial {β : Type*} [LinearOrder β] (s : Finset β) (N : Nat)
    (hN : N ≤ s.card) :
    (s.filter (fun x => (s.filter (fun y => y < x)).card < N)).card = N := by
  classical
  conv_lhs => arg 1; arg 2; rw [← map_orderEmbOfFin_univ s rfl]
  rw [filter_map, card_map]
  change (univ.filter (fun i : Fin s.card =>
    (s.filter (fun y => y < s.orderEmbOfFin rfl i)).card < N)).card = N
  simp only [rank_orderEmb]
  by_cases hn : N = s.card
  · subst N
    simp
  · have hlt : N < s.card := lt_of_le_of_ne hN hn
    change (univ.filter (fun i : Fin s.card => i < ⟨N, hlt⟩)).card = N
    rw [filter_gt_eq_Iio, Fin.card_Iio]

#print axioms rank_orderEmb
#print axioms card_rank_initial

/-- max-lex比較族は、全指定区間で正確にN個の生成子を持つ。 -/
theorem card_initialFamily (N : Nat) (hN : N ≤ 3876) : (initialFamily N).card = N := by
  classical
  letI : LinearOrder (Finset Nat) := LinearOrder.lift' maxLexKey maxLexKey_injective
  have h := card_rank_initial fourSets19 N (by rwa [card_fourSets19])
  change (fourSets19.filter (fun S =>
    (fourSets19.filter (fun T => maxLexKey T < maxLexKey S)).card < N)).card = N at h
  have hrel : ∀ S T : Finset Nat, maxLexKey S < maxLexKey T ↔ maxLexLT S T := by
    intro S T
    exact (maxLexLT_iff_key S T).symm
  simpa only [initialFamily, hrel] using h

theorem initialFamily_uniform (N : Nat) : uniformFour (initialFamily N) := by
  classical
  intro S hS
  exact (mem_powersetCard.mp (mem_filter.mp hS).1).2

/-- 比較族の生成和に属する4集合も正確にN個。 -/
theorem generated_initial_four_count (N : Nat) (hN : N ≤ 3876) :
    ((generated (initialFamily N)).filter (fun S => S.card = 4)).card = N := by
  have he : (generated (initialFamily N)).filter (fun S => S.card = 4) = initialFamily N := by
    ext S
    constructor
    · intro hs
      obtain ⟨hg, hc⟩ := mem_filter.mp hs
      exact (four_layer_preserved _ (initialFamily_uniform N) hc).1 hg
    · intro hs
      exact mem_filter.mpr ⟨generator_mem _ hs, initialFamily_uniform N S hs⟩
  rw [he, card_initialFamily N hN]

#print axioms card_initialFamily
#print axioms initialFamily_uniform
#print axioms generated_initial_four_count

/-- 19点の部分集合のうち17点以上のものは191個。 -/
theorem card_large_subsets19 :
    (((Icc 1 19 : Finset Nat).powerset).filter (fun S => 17 ≤ S.card)).card = 191 := by
  let V : Finset Nat := Icc 1 19
  have hv : V.card = 19 := by decide
  have he : V.powerset.filter (fun S => 17 ≤ S.card) =
      (V.powersetCard 17 ∪ V.powersetCard 18) ∪ V.powersetCard 19 := by
    ext S
    simp only [mem_filter, mem_powerset, mem_union, mem_powersetCard]
    constructor
    · rintro ⟨hs, h17⟩
      have h19 : S.card ≤ 19 := hv ▸ card_le_card hs
      have hc : S.card = 17 ∨ S.card = 18 ∨ S.card = 19 := by omega
      rcases hc with hc | hc | hc
      · exact Or.inl (Or.inl ⟨hs, hc⟩)
      · exact Or.inl (Or.inr ⟨hs, hc⟩)
      · exact Or.inr ⟨hs, hc⟩
    · rintro ((⟨hs, hc⟩ | ⟨hs, hc⟩) | ⟨hs, hc⟩) <;> exact ⟨hs, by omega⟩
  have hd (a b : Nat) (hab : a ≠ b) : Disjoint (V.powersetCard a) (V.powersetCard b) := by
    apply disjoint_left.mpr
    intro S ha hb
    exact hab ((mem_powersetCard.mp ha).2.symm.trans (mem_powersetCard.mp hb).2)
  change (V.powerset.filter (fun S => 17 ≤ S.card)).card = 191
  rw [he, card_union_of_disjoint (disjoint_union_left.mpr ⟨hd 17 19 (by decide), hd 18 19 (by decide)⟩),
    card_union_of_disjoint (hd 17 18 (by decide))]
  simp only [card_powersetCard, hv]
  decide

/-- 19点上の任意の生成子族についての上界。 -/
theorem largeCount_on19_le (A : Finset (Finset Nat))
    (hA : ∀ E ∈ A, E ⊆ Icc 1 19) : largeCount (generated A) ≤ 191 := by
  rw [← card_large_subsets19]
  apply card_le_card
  intro S hs
  obtain ⟨hg, hc⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_, hc⟩
  exact (generated_subset_support hg).trans (biUnion_subset.mpr hA)

theorem predicted_le191 (N : Nat) : predicted N ≤ 191 := by
  apply largeCount_on19_le
  intro E hE
  exact (mem_powersetCard.mp (mem_filter.mp hE).1).1

#print axioms card_large_subsets19
#print axioms largeCount_on19_le
#print axioms predicted_le191

/-- N生成子から作れる非空部分族の和は高々2^N-1個。 -/
theorem generated_card_le (A : Finset (Finset α)) :
    (generated A).card ≤ 2 ^ A.card - 1 := by
  classical
  have he : A.powerset.filter (fun B => B.Nonempty) = A.powerset.erase ∅ := by
    ext B
    simp only [mem_filter, mem_erase, mem_powerset, nonempty_iff_ne_empty]
    exact and_comm
  calc
    (generated A).card ≤ (A.powerset.filter (fun B => B.Nonempty)).card := card_image_le
    _ = (A.powerset.erase ∅).card := congrArg Finset.card he
    _ = 2 ^ A.card - 1 := by rw [card_erase_of_mem (by simp), card_powerset]

theorem generated_largeCount_le_pow (A : Finset (Finset α)) :
    largeCount (generated A) ≤ 2 ^ A.card - 1 :=
  (card_filter_le _ _).trans (generated_card_le A)

/-- 未証明の19点ケース。外部定理を公理として登録しない。 -/
def MinimumSupportBound : Prop :=
  ∀ (α : Type) [DecidableEq α] (A : Finset (Finset α)) (N : Nat),
    3061 ≤ N → N ≤ 3876 → uniformFour A → A.card = N →
    (A.biUnion id).card = 19 → predicted N ≤ largeCount (generated A)

/-- 主予想への統合。二つの未証明下界を引数として要求する条件付き定理。 -/
theorem conjecture_of_support_bounds (h19 : MinimumSupportBound)
    (hlarge : LargeSupportBound) : Conjecture := by
  apply conjecture_iff_generator.mpr
  intro α inst A N hlo hhi hu hn
  have hedge : 3061 ≤ A.card := hn.symm ▸ hlo
  have hs := support_at_least19 A hu hedge
  by_cases heq : (A.biUnion id).card = 19
  · exact h19 α A N hlo hhi hu hn heq
  · have h20 : 20 ≤ (A.biUnion id).card := by omega
    exact (predicted_le191 N).trans (hlarge α A hu hedge h20)

#print axioms generated_card_le
#print axioms generated_largeCount_le_pow
#print axioms conjecture_of_support_bounds

/-- 19点台で、大きな集合は補集合側の高々2点集合に対応する。 -/
theorem large_iff_small_complement {V S : Finset α} (hV : V.card = 19) (hS : S ⊆ V) :
    17 ≤ S.card ↔ (V \ S).card ≤ 2 := by
  have hsum := card_sdiff_add_card_eq_card hS
  rw [hV] at hsum
  omega

/-- 生成和の補集合を小交差側で数えても、重複による個数の変化はない。 -/
theorem largeCount_eq_complement_count (A : Finset (Finset α)) (V : Finset α)
    (hV : V.card = 19) (hA : ∀ E ∈ A, E ⊆ V) :
    largeCount (generated A) =
      (((generated A).image (fun S => V \ S)).filter (fun T => T.card ≤ 2)).card := by
  classical
  have hsupp : ∀ S ∈ generated A, S ⊆ V := fun S hs =>
    (generated_subset_support hs).trans (biUnion_subset.mpr hA)
  have he : ((generated A).image (fun S => V \ S)).filter (fun T => T.card ≤ 2) =
      ((generated A).filter (fun S => 17 ≤ S.card)).image (fun S => V \ S) := by
    ext T
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨S, hS, rfl⟩, hc⟩
      exact ⟨S, ⟨hS, (large_iff_small_complement hV (hsupp S hS)).2 hc⟩, rfl⟩
    · rintro ⟨S, ⟨hS, hc⟩, rfl⟩
      exact ⟨⟨S, hS, rfl⟩, (large_iff_small_complement hV (hsupp S hS)).1 hc⟩
  rw [he]
  symm
  apply card_image_iff.mpr
  intro S hS T hT heq
  have h := congrArg (fun U => V \ U) heq
  simpa only [sdiff_sdiff_eq_self (hsupp S (mem_filter.mp hS).1),
    sdiff_sdiff_eq_self (hsupp T (mem_filter.mp hT).1)] using h

/-- 生成和の補集合は、選んだ非空部分族の補集合の共通部分。 -/
theorem mem_complement_generated (A : Finset (Finset α)) (V T : Finset α) :
    T ∈ (generated A).image (fun S => V \ S) ↔
    ∃ B ⊆ A, B.Nonempty ∧ T = V.filter (fun x => ∀ E ∈ B, x ∉ E) := by
  classical
  have hdeMorgan (B : Finset (Finset α)) :
      V \ B.biUnion id = V.filter (fun x => ∀ E ∈ B, x ∉ E) := by
    ext x
    simp
  constructor
  · intro ht
    obtain ⟨S, hs, rfl⟩ := mem_image.mp ht
    obtain ⟨B, hB, hn, rfl⟩ := (mem_generated_iff A S).1 hs
    exact ⟨B, hB, hn, hdeMorgan B⟩
  · rintro ⟨B, hB, hn, he⟩
    apply mem_image.mpr
    exact ⟨B.biUnion id, (mem_generated_iff _ _).2 ⟨B, hB, hn, rfl⟩,
      (hdeMorgan B).trans he.symm⟩

#print axioms large_iff_small_complement
#print axioms largeCount_eq_complement_count
#print axioms mem_complement_generated

/-- 指定区間では比較族の実台も正確に19点。 -/
theorem initial_support_card (N : Nat) (hlo : 3061 ≤ N) (hhi : N ≤ 3876) :
    ((initialFamily N).biUnion id).card = 19 := by
  have hn := card_initialFamily N hhi
  have hl := support_at_least19 (initialFamily N) (initialFamily_uniform N) (hn.symm ▸ hlo)
  have hsub : (initialFamily N).biUnion id ⊆ Icc 1 19 := by
    apply biUnion_subset.mpr
    intro E hE
    exact (mem_powersetCard.mp (mem_filter.mp hE).1).1
  have hv : (Icc 1 19 : Finset Nat).card = 19 := by decide
  exact le_antisymm (hv ▸ card_le_card hsub) hl

/-- 予測値を達成する許容和閉族の存在。最小性の下界とは別の主張。 -/
theorem comparison_attains (N : Nat) (hN : N ≤ 3876) :
    ∃ F : Finset (Finset Nat), unionClosed F ∧
      (F.filter (fun S => S.card = 4)).card = N ∧ largeCount F = predicted N := by
  exact ⟨generated (initialFamily N), generated_unionClosed _,
    generated_initial_four_count N hN, rfl⟩

/-- 19点台の4生成子は補集合側で15集合となる。 -/
theorem complement_generators_fifteen (A : Finset (Finset α)) (V : Finset α)
    (hV : V.card = 19) (hA : ∀ E ∈ A, E ⊆ V) (hu : uniformFour A) :
    ∀ T ∈ A.image (fun E => V \ E), T.card = 15 := by
  intro T ht
  obtain ⟨E, hE, rfl⟩ := mem_image.mp ht
  rw [card_sdiff (hA E hE), hV, hu E hE]

theorem complement_generators_card (A : Finset (Finset α)) (V : Finset α)
    (hA : ∀ E ∈ A, E ⊆ V) : (A.image (fun E => V \ E)).card = A.card := by
  apply card_image_iff.mpr
  intro E hE D hD he
  have h := congrArg (fun T => V \ T) he
  simpa only [sdiff_sdiff_eq_self (hA E hE), sdiff_sdiff_eq_self (hA D hD)] using h

#print axioms initial_support_card
#print axioms comparison_attains
#print axioms complement_generators_fifteen
#print axioms complement_generators_card

/-- 4集合族の台の大きさの粗い上界。 -/
theorem support_card_le_four_mul (A : Finset (Finset α)) (hu : uniformFour A) :
    (A.biUnion id).card ≤ 4 * A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert E A hE ih =>
    have he : E.card = 4 := hu E (mem_insert_self _ _)
    have ha : uniformFour A := fun S hs => hu S (mem_insert_of_mem hs)
    rw [biUnion_insert, card_insert_of_not_mem hE]
    have hb := card_union_le E (A.biUnion id)
    have hi := ih ha
    rw [he] at hb
    simp only [id_eq]
    omega

/-- 実台を変えずに、各辺に私有点を持つ部分被覆を選べる。 -/
theorem exists_private_cover (A : Finset (Finset α)) :
    ∃ C ⊆ A, C.biUnion id = A.biUnion id ∧
      ∀ E ∈ C, ∃ x ∈ E, ∀ D ∈ C, x ∈ D → D = E := by
  classical
  let P := A.powerset.filter (fun C => C.biUnion id = A.biUnion id)
  have ha : A ∈ P := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, rfl⟩
  obtain ⟨C, hC, hmin⟩ := exists_min_image P Finset.card ⟨A, ha⟩
  obtain ⟨hcA, hcU⟩ := mem_filter.mp hC
  refine ⟨C, mem_powerset.mp hcA, hcU, ?_⟩
  intro E he
  have hnot : ¬ E ⊆ (C.erase E).biUnion id := by
    intro hs
    have heq : (C.erase E).biUnion id = C.biUnion id := by
      apply le_antisymm (biUnion_subset_biUnion_of_subset_left id (erase_subset _ _))
      apply biUnion_subset.mpr
      intro D hd
      by_cases hdE : D = E
      · simpa [hdE] using hs
      · exact subset_biUnion_of_mem id (mem_erase.mpr ⟨hdE, hd⟩)
    have hp : C.erase E ∈ P := mem_filter.mpr ⟨mem_powerset.mpr
      ((erase_subset _ _).trans (mem_powerset.mp hcA)), heq.trans hcU⟩
    have hcard := hmin (C.erase E) hp
    have hlt := card_erase_lt_of_mem he
    omega
  obtain ⟨x, hx, hnx⟩ := not_subset.mp hnot
  refine ⟨x, hx, ?_⟩
  intro D hd hxd
  by_cases hde : D = E
  · exact hde
  · exact False.elim (hnx (mem_biUnion.mpr ⟨D, mem_erase.mpr ⟨hde, hd⟩, hxd⟩))

/-- 私有点を持つ被覆では、異なる削除辺集合が異なる和を与える。 -/
theorem private_cover_deletion_injective (C : Finset (Finset α))
    (hprivate : ∀ E ∈ C, ∃ x ∈ E, ∀ D ∈ C, x ∈ D → D = E) :
    Set.InjOn (fun D => (C \ D).biUnion id) (C.powerset : Set (Finset (Finset α))) := by
  intro D₁ h₁ D₂ h₂ heq
  have hdir : ∀ (B₁ B₂ : Finset (Finset α)), B₁ ⊆ C →
      (C \ B₁).biUnion id = (C \ B₂).biUnion id → B₁ ⊆ B₂ := by
    intro B₁ B₂ hb he E hE
    by_cases hEB : E ∈ B₂
    · exact hEB
    · obtain ⟨x, hx, hp⟩ := hprivate E (hb hE)
      have hx₂ : x ∈ (C \ B₂).biUnion id :=
        mem_biUnion.mpr ⟨E, mem_sdiff.mpr ⟨hb hE, hEB⟩, hx⟩
      rw [← he] at hx₂
      obtain ⟨D, hd, hxd⟩ := mem_biUnion.mp hx₂
      have hde := hp D (mem_sdiff.mp hd).1 hxd
      exact False.elim ((mem_sdiff.mp hd).2 (hde.symm ▸ hE))
  exact Subset.antisymm (hdir D₁ D₂ (mem_powerset.mp h₁) heq)
    (hdir D₂ D₁ (mem_powerset.mp h₂) heq.symm)

#print axioms support_card_le_four_mul
#print axioms exists_private_cover
#print axioms private_cover_deletion_injective

/-- 9要素から高々4要素を選ぶ方法は256通り。補集合との対称性で計数。 -/
theorem card_small_subsets_nine {β : Type*} [DecidableEq β] (K : Finset β)
    (hK : K.card = 9) : (K.powerset.filter (fun D => D.card ≤ 4)).card = 256 := by
  classical
  let L := K.powerset.filter (fun D => D.card ≤ 4)
  let H := K.powerset.filter (fun D => ¬ D.card ≤ 4)
  have himage : L.image (fun D => K \ D) = H := by
    ext D
    constructor
    · intro hd
      obtain ⟨E, he, rfl⟩ := mem_image.mp hd
      obtain ⟨heK, he4⟩ := mem_filter.mp he
      have hc := card_sdiff_add_card_eq_card (mem_powerset.mp heK)
      rw [hK] at hc
      exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, by omega⟩
    · intro hd
      obtain ⟨hdK, hd4⟩ := mem_filter.mp hd
      have hsub := mem_powerset.mp hdK
      have hc := card_sdiff_add_card_eq_card hsub
      rw [hK] at hc
      exact mem_image.mpr ⟨K \ D, mem_filter.mpr
        ⟨mem_powerset.mpr sdiff_subset, by omega⟩, Finset.sdiff_sdiff_eq_self hsub⟩
  have hinj : Set.InjOn (fun D => K \ D) (L : Set (Finset β)) := by
    intro D hD E hE he
    have hh := congrArg (fun B => K \ B) he
    simpa only [sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hD).1),
      sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hE).1)] using hh
  have heq : L.card = H.card := by rw [← himage, card_image_iff.mpr hinj]
  have hsum := filter_card_add_filter_neg_card_eq_card (s := K.powerset) (fun D : Finset β => D.card ≤ 4)
  have hp : K.powerset.card = 512 := by rw [card_powerset, hK]; decide
  change L.card + H.card = K.powerset.card at hsum
  change L.card = 256
  omega

#print axioms card_small_subsets_nine

/-- 実台33点以上の4集合族には、17点以上の生成和が256個以上ある。 -/
theorem large_support33_lower256 (A : Finset (Finset α)) (hu : uniformFour A)
    (hm : 33 ≤ (A.biUnion id).card) : 256 ≤ largeCount (generated A) := by
  classical
  obtain ⟨C, hcA, hcU, hp⟩ := exists_private_cover A
  have huC : uniformFour C := fun E he => hu E (hcA he)
  have hc9 : 9 ≤ C.card := by
    have hb := support_card_le_four_mul C huC
    rw [hcU] at hb
    omega
  obtain ⟨K, hkC, hk9⟩ := exists_subset_card_eq hc9
  let L := K.powerset.filter (fun D => D.card ≤ 4)
  have hL : L.card = 256 := card_small_subsets_nine K hk9
  rw [← hL]
  apply card_le_card_of_injOn (fun D => (C \ D).biUnion id)
  · intro D hd
    obtain ⟨hdK, hd4⟩ := mem_filter.mp hd
    have hdC : D ⊆ C := (mem_powerset.mp hdK).trans hkC
    have hn : (C \ D).Nonempty := by
      apply card_pos.mp
      have hs := card_sdiff_add_card_eq_card hdC
      omega
    have hdA : D ⊆ A := hdC.trans hcA
    have hDsmall := support_card_le_four_mul D (fun E he => hu E (hdA he))
    have hcover : C.biUnion id ⊆ (C \ D).biUnion id ∪ D.biUnion id := by
      intro x hx
      obtain ⟨E, he, hxE⟩ := mem_biUnion.mp hx
      by_cases hed : E ∈ D
      · exact mem_union_right _ (mem_biUnion.mpr ⟨E, hed, hxE⟩)
      · exact mem_union_left _ (mem_biUnion.mpr ⟨E, mem_sdiff.mpr ⟨he, hed⟩, hxE⟩)
    have hcard := (card_le_card hcover).trans (card_union_le _ _)
    rw [hcU] at hcard
    apply mem_filter.mpr
    refine ⟨(mem_generated_iff _ _).2 ⟨C \ D, sdiff_subset.trans hcA, hn, rfl⟩, ?_⟩
    omega
  · intro D hd E he hEq
    apply private_cover_deletion_injective C hp _ _ hEq
    · exact mem_powerset.mpr ((mem_powerset.mp (mem_filter.mp hd).1).trans hkC)
    · exact mem_powerset.mpr ((mem_powerset.mp (mem_filter.mp he).1).trans hkC)

#print axioms large_support33_lower256

attribute [-instance] instDecidableEqFin in
/-- 19点上の15集合族の2集合シャドウのKruskal–Katona下界。 -/
theorem shadow_pairs_lower (G C : Finset (Finset (Fin 19)))
    (hG : ∀ S ∈ G, S.card = 15) (hcard : C.card ≤ G.card)
    (hC : Finset.Colex.IsInitSeg C 15) :
    ((Finset.shadow^[13]) C).card ≤ ((Finset.shadow^[13]) G).card := by
  exact Finset.iterated_kk (n := 19) (r := 15) (k := 13) hG hcard hC

attribute [-instance] instDecidableEqFin in
/-- 同じ15集合族の単点シャドウの下界。 -/
theorem shadow_singletons_lower (G C : Finset (Finset (Fin 19)))
    (hG : ∀ S ∈ G, S.card = 15) (hcard : C.card ≤ G.card)
    (hC : Finset.Colex.IsInitSeg C 15) :
    ((Finset.shadow^[14]) C).card ≤ ((Finset.shadow^[14]) G).card := by
  exact Finset.iterated_kk (n := 19) (r := 15) (k := 14) hG hcard hC

/-- 任意の補集合族の中で実現する小集合の部分族は大きな生成和を下から数える。 -/
theorem small_intersections_count_lower (A H : Finset (Finset α)) (V : Finset α)
    (hV : V.card = 19) (hA : ∀ E ∈ A, E ⊆ V)
    (hH : H ⊆ (generated A).image (fun S => V \ S))
    (hsmall : ∀ T ∈ H, T.card ≤ 2) : H.card ≤ largeCount (generated A) := by
  rw [largeCount_eq_complement_count A V hV hA]
  apply card_le_card
  intro T ht
  exact mem_filter.mpr ⟨hH ht, hsmall T ht⟩

#print axioms shadow_pairs_lower
#print axioms shadow_singletons_lower
#print axioms small_intersections_count_lower

def protectedLarge (A : Finset (Finset α)) (F : Finset α) : Finset (Finset α) :=
  (generated A).filter (fun S => 17 ≤ S.card ∧ F ⊆ S)

/-- 削除点を含まない枝と、指定したp辺を含む枝は重複せず加算できる。 -/
theorem deletion_two_branch_lower (A : Finset (Finset α)) (F E : Finset α) (p : α)
    (hpE : p ∈ E) :
    (protectedLarge (remaining A p) F).card + (protectedLarge A (F ∪ E)).card ≤
      (protectedLarge A F).card := by
  have hleft : protectedLarge (remaining A p) F ⊆ protectedLarge A F := by
    intro S hs
    obtain ⟨hg, hc⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨generated_mono (filter_subset _ _) hg, hc⟩
  have hright : protectedLarge A (F ∪ E) ⊆ protectedLarge A F := by
    intro S hs
    obtain ⟨hg, hc, hf⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hg, hc, subset_union_left.trans hf⟩
  have hd : Disjoint (protectedLarge (remaining A p) F) (protectedLarge A (F ∪ E)) := by
    apply disjoint_left.mpr
    intro S hl hr
    have hpS := (mem_filter.mp hr).2.2 (mem_union_right F hpE)
    have hpR := generated_subset_support (mem_filter.mp hl).1 hpS
    obtain ⟨D, hd, hpd⟩ := mem_biUnion.mp hpR
    exact (mem_filter.mp hd).2 hpd
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset hleft hright)

theorem remaining_incident_partition (A : Finset (Finset α)) (p : α) :
    (incident A p).card + (remaining A p).card = A.card := by
  exact filter_card_add_filter_neg_card_eq_card (s := A) (fun E => p ∈ E)

/-- 次数区間の上端Hから残存辺数の下限e-Hを得る。 -/
theorem remaining_card_lower (A : Finset (Finset α)) (p : α) (e H : Nat)
    (he : e ≤ A.card) (hH : (incident A p).card ≤ H) :
    e - H ≤ (remaining A p).card := by
  have hp := remaining_incident_partition A p
  omega

#print axioms deletion_two_branch_lower
#print axioms remaining_incident_partition
#print axioms remaining_card_lower

/-- 残る中間台20〜32点の下界。命題の定義であって仮定の追加ではない。 -/
def MiddleSupportBound : Prop :=
  ∀ (α : Type) [DecidableEq α] (A : Finset (Finset α)),
    uniformFour A → 3061 ≤ A.card → 20 ≤ (A.biUnion id).card →
    (A.biUnion id).card ≤ 32 → 191 ≤ largeCount (generated A)

theorem largeSupportBound_of_middle (hmid : MiddleSupportBound) : LargeSupportBound := by
  intro α inst A hu he hlo
  by_cases hhi : (A.biUnion id).card ≤ 32
  · exact hmid α A hu he hlo hhi
  · have h33 : 33 ≤ (A.biUnion id).card := by omega
    exact (by decide : 191 ≤ 256).trans (large_support33_lower256 A hu h33)

theorem conjecture_of_minimum_middle (h19 : MinimumSupportBound)
    (hmid : MiddleSupportBound) : Conjecture :=
  conjecture_of_support_bounds h19 (largeSupportBound_of_middle hmid)

#print axioms largeSupportBound_of_middle
#print axioms conjecture_of_minimum_middle

/-- 全辺がQを含む4集合族の個数は、Qを除いた(4-|Q|)集合の個数以下。 -/
theorem fixed_core_card_bound (B : Finset (Finset α)) (V Q : Finset α)
    (hu : uniformFour B) (hV : ∀ E ∈ B, E ⊆ V) (hQ : ∀ E ∈ B, Q ⊆ E) :
    B.card ≤ (V \ Q).card.choose (4 - Q.card) := by
  rw [← card_powersetCard]
  apply card_le_card_of_injOn (fun E => E \ Q)
  · intro E hE
    apply mem_powersetCard.mpr
    refine ⟨sdiff_subset_sdiff (hV E hE) Subset.rfl, ?_⟩
    rw [card_sdiff (hQ E hE), hu E hE]
  · intro E hE D hD heq
    have h := congrArg (fun S => S ∪ Q) heq
    simpa only [sdiff_union_of_subset (hQ E hE), sdiff_union_of_subset (hQ D hD)] using h

/-- 消失点数qに応じた削除点次数の上界 C(m-q,4-q)。 -/
theorem incident_vanished_choose_bound (A : Finset (Finset α)) (F : Finset α) (p : α)
    (hu : uniformFour A) (hp : Disjoint F (vanished A p))
    (hmin : ∀ x ∈ A.biUnion id, x ∉ F → (incident A p).card ≤ (incident A x).card) :
    (incident A p).card ≤
      ((A.biUnion id).card - (vanished A p).card).choose (4 - (vanished A p).card) := by
  have h := fixed_core_card_bound (incident A p) (A.biUnion id) (vanished A p)
    (fun E he => hu E (mem_filter.mp he).1)
    (fun E he => subset_biUnion_of_mem id (mem_filter.mp he).1)
    (fun E he => vanished_subset_edge hp hmin (mem_filter.mp he).1 (mem_filter.mp he).2)
  rwa [card_sdiff (show vanished A p ⊆ A.biUnion id from sdiff_subset)] at h

/-- 残存族の実台の個数は元の実台から消失点数を引いたもの。 -/
theorem remaining_support_card (A : Finset (Finset α)) (p : α) :
    ((remaining A p).biUnion id).card = (A.biUnion id).card - (vanished A p).card := by
  have hs : (remaining A p).biUnion id ⊆ A.biUnion id :=
    biUnion_subset_biUnion_of_subset_left id (filter_subset _ _)
  have hv := card_sdiff_add_card_eq_card hs
  change (vanished A p).card + ((remaining A p).biUnion id).card = (A.biUnion id).card at hv
  omega

#print axioms fixed_core_card_bound
#print axioms incident_vanished_choose_bound
#print axioms remaining_support_card

/-- S内でxを含む4集合の全体。 -/
def fourStar (S : Finset α) (x : α) := (S.powersetCard 4).filter (fun E => x ∈ E)

theorem card_fourStar (S : Finset α) (x : α) (hx : x ∈ S) :
    (fourStar S x).card = (S.card - 1).choose 3 := by
  classical
  have he : ((S.erase x).powersetCard 3).image (insert x) = fourStar S x := by
    ext E
    constructor
    · intro hE
      obtain ⟨D, hD, rfl⟩ := mem_image.mp hE
      obtain ⟨hdS, hd3⟩ := mem_powersetCard.mp hD
      have hxd : x ∉ D := fun h => (mem_erase.mp (hdS h)).1 rfl
      apply mem_filter.mpr
      exact ⟨mem_powersetCard.mpr ⟨insert_subset hx (hdS.trans (erase_subset _ _)),
        by rw [card_insert_of_not_mem hxd, hd3]⟩, mem_insert_self _ _⟩
    · intro hE
      obtain ⟨heS, hxe⟩ := mem_filter.mp hE
      obtain ⟨hsub, hc⟩ := mem_powersetCard.mp heS
      apply mem_image.mpr
      refine ⟨E.erase x, mem_powersetCard.mpr ⟨?_, ?_⟩, insert_erase hxe⟩
      · intro y hy
        exact mem_erase.mpr ⟨(mem_erase.mp hy).1, hsub (mem_erase.mp hy).2⟩
      · rw [card_erase_of_mem hxe, hc]
  rw [← he, card_image_iff.mpr ?_, card_powersetCard, card_erase_of_mem hx]
  intro D hD E hE heq
  have hd : x ∉ D := fun h => (mem_erase.mp ((mem_powersetCard.mp hD).1 h)).1 rfl
  have he : x ∉ E := fun h => (mem_erase.mp ((mem_powersetCard.mp hE).1 h)).1 rfl
  have h := congrArg (fun T => T.erase x) heq
  simpa [hd, he] using h

def uncovered (A : Finset (Finset α)) (S : Finset α) (x : α) : Prop :=
  x ∈ S ∧ ∀ E ∈ A, E ⊆ S → x ∉ E

theorem uncovered_star_missing (A : Finset (Finset α)) (V S : Finset α) (x : α)
    (hS : S ⊆ V) (hx : uncovered A S x) : fourStar S x ⊆ V.powersetCard 4 \ A := by
  intro E hE
  obtain ⟨heS, hxe⟩ := mem_filter.mp hE
  obtain ⟨hsub, hc⟩ := mem_powersetCard.mp heS
  exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hsub.trans hS, hc⟩,
    fun heA => hx.2 E heA hsub hxe⟩

theorem missing_four_bound19 (A : Finset (Finset α)) (V : Finset α)
    (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (he : 3061 ≤ A.card) : (V.powersetCard 4 \ A).card ≤ 815 := by
  have hs : A ⊆ V.powersetCard 4 := fun E hE => mem_powersetCard.mpr ⟨hA E hE, hu E hE⟩
  rw [card_sdiff hs, card_powersetCard, hV]
  have hc : Nat.choose 19 4 = 3876 := by decide
  rw [hc]
  omega

theorem fourStar_large (S : Finset α) (x : α) (hx : x ∈ S) (hS : 17 ≤ S.card) :
    560 ≤ (fourStar S x).card := by
  rw [card_fourStar S x hx]
  have h : 16 ≤ S.card - 1 := by omega
  exact (by decide : 560 = Nat.choose 16 3) ▸ Nat.choose_le_choose 3 h

#print axioms card_fourStar
#print axioms uncovered_star_missing
#print axioms missing_four_bound19
#print axioms fourStar_large
/-- 欠落4集合が560個未満なら、17点以上の各部分集合は生成される。 -/
theorem generated_of_few_missing (A : Finset (Finset α)) (V S : Finset α)
    (hS : S ⊆ V) (hs : 17 ≤ S.card)
    (hm : (V.powersetCard 4 \ A).card < 560) : S ∈ generated A := by
  classical
  have hn : S.Nonempty := card_pos.mp (by omega)
  apply (generated_iff_covered A S hn).mpr
  intro x hx
  by_contra h
  have hu : uncovered A S x := by
    refine ⟨hx, ?_⟩
    intro E he heS hxe
    exact h ⟨E, he, heS, hxe⟩
  have hb := card_le_card (uncovered_star_missing A V S x hS hu)
  have hl := fourStar_large S x hx hs
  omega

/-- 19点上の3317個以上の4集合は、17点以上の全部分集合を生成する。 -/
theorem dense19_generates_large (A : Finset (Finset α)) (V S : Finset α)
    (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (he : 3317 ≤ A.card) (hS : S ⊆ V) (hs : 17 ≤ S.card) :
    S ∈ generated A := by
  apply generated_of_few_missing A V S hS hs
  have ha : A ⊆ V.powersetCard 4 := fun E hE =>
    mem_powersetCard.mpr ⟨hA E hE, hu E hE⟩
  rw [card_sdiff ha, card_powersetCard, hV]
  have hc : Nat.choose 19 4 = 3876 := by decide
  rw [hc]
  omega

/-- 19点上で異なる2点に対応する星の共通部分は136個以下。 -/
theorem star_inter_bound19 (V S T : Finset α) (x y : α)
    (hV : V.card = 19) (hS : S ⊆ V) (hT : T ⊆ V) (hxy : x ≠ y)
    (hx : x ∈ V) (hy : y ∈ V) :
    (fourStar S x ∩ fourStar T y).card ≤ 136 := by
  have hb := fixed_core_card_bound (fourStar S x ∩ fourStar T y) V {x, y}
    (by intro E he; exact (mem_powersetCard.mp (mem_filter.mp (mem_inter.mp he).1).1).2)
    (by intro E he; exact (mem_powersetCard.mp (mem_filter.mp (mem_inter.mp he).1).1).1.trans hS)
    (by intro E he; simp only [insert_subset_iff, singleton_subset_iff];
        exact ⟨(mem_filter.mp (mem_inter.mp he).1).2,
          (mem_filter.mp (mem_inter.mp he).2).2⟩)
  have hq : ({x, y} : Finset α) ⊆ V := by
    simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨hx, hy⟩
  have hc : ({x, y} : Finset α).card = 2 := by simp [hxy]
  rw [card_sdiff hq, hV, hc] at hb
  exact hb

/-- 3061辺以上の19点族では、大きな部分集合で未被覆になり得る点は一意。 -/
theorem uncovered_unique19 (A : Finset (Finset α)) (V S T : Finset α) (x y : α)
    (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (he : 3061 ≤ A.card) (hS : S ⊆ V) (hT : T ⊆ V)
    (hs : 17 ≤ S.card) (ht : 17 ≤ T.card)
    (hx : uncovered A S x) (hy : uncovered A T y) : x = y := by
  by_contra hxy
  have h1 := fourStar_large S x hx.1 hs
  have h2 := fourStar_large T y hy.1 ht
  have hi := star_inter_bound19 V S T x y hV hS hT hxy (hS hx.1) (hT hy.1)
  have hm := missing_four_bound19 A V hV hu hA he
  have hb := card_le_card (union_subset (uncovered_star_missing A V S x hS hx)
    (uncovered_star_missing A V T y hT hy))
  have hc := card_union_add_card_inter (fourStar S x) (fourStar T y)
  omega

/-- 一つの未被覆点を固定すると、他の大集合の生成条件はその点の被覆だけになる。 -/
theorem generated_iff_exceptional_covered19
    (A : Finset (Finset α)) (V S T : Finset α) (x : α)
    (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (he : 3061 ≤ A.card) (hS : S ⊆ V) (hT : T ⊆ V)
    (hs : 17 ≤ S.card) (ht : 17 ≤ T.card) (hx : uncovered A S x) :
    T ∈ generated A ↔ (x ∈ T → ∃ E ∈ A, E ⊆ T ∧ x ∈ E) := by
  classical
  have hn : T.Nonempty := card_pos.mp (by omega)
  rw [generated_iff_covered A T hn]
  constructor
  · intro h hxt; exact h x hxt
  · intro h y hy
    by_cases hxy : x = y
    · subst y; exact h hy
    · by_contra hnot
      have huy : uncovered A T y := ⟨hy, by
        intro E hE hET hyE
        exact hnot ⟨E, hE, hET, hyE⟩⟩
      exact hxy (uncovered_unique19 A V S T x y hV hu hA he hS hT hs ht hx huy)

#print axioms generated_iff_exceptional_covered19
#print axioms star_inter_bound19
#print axioms uncovered_unique19
#print axioms generated_of_few_missing
#print axioms dense19_generates_large
/-- 点xを含む辺からxを除いて得られるリンク。 -/
def pointLink (A : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  (incident A x).image (fun E => E.erase x)

theorem card_pointLink (A : Finset (Finset α)) (x : α) :
    (pointLink A x).card = (incident A x).card := by
  classical
  apply card_image_iff.mpr
  intro E hE D hD heq
  have h := congrArg (insert x) heq
  simpa only [insert_erase (mem_filter.mp hE).2,
    insert_erase (mem_filter.mp hD).2] using h

/-- 19点族のリンクには少なくとも辺数から3060を引いた個数がある。 -/
theorem pointLink_lower19 (A : Finset (Finset α)) (V : Finset α) (x : α)
    (hV : V.card = 19) (hx : x ∈ V) (hu : uniformFour A)
    (hA : ∀ E ∈ A, E ⊆ V) : A.card - 3060 ≤ (pointLink A x).card := by
  have hs : remaining A x ⊆ (V.erase x).powersetCard 4 := by
    intro E hE
    obtain ⟨heA, hxe⟩ := mem_filter.mp hE
    apply mem_powersetCard.mpr
    refine ⟨?_, hu E heA⟩
    intro y hy
    exact mem_erase.mpr ⟨by intro heq; subst y; exact hxe hy, hA E heA hy⟩
  have hb := card_le_card hs
  rw [card_powersetCard, card_erase_of_mem hx, hV] at hb
  have hc : Nat.choose (19 - 1) 4 = 3060 := by decide
  rw [hc] at hb
  rw [card_pointLink]
  have hp := remaining_incident_partition A x
  omega

/-- xの被覆条件を、xを除いた集合がリンクの元を含む条件へ変換する。 -/
theorem covered_iff_link_subset (A : Finset (Finset α)) (T : Finset α) (x : α)
    (hx : x ∈ T) :
    (∃ E ∈ A, E ⊆ T ∧ x ∈ E) ↔ ∃ D ∈ pointLink A x, D ⊆ T.erase x := by
  constructor
  · rintro ⟨E, he, hET, hxe⟩
    refine ⟨E.erase x, mem_image.mpr ⟨E, mem_filter.mpr ⟨he, hxe⟩, rfl⟩, ?_⟩
    intro y hy
    exact mem_erase.mpr ⟨(mem_erase.mp hy).1, hET (mem_erase.mp hy).2⟩
  · rintro ⟨D, hd, hDT⟩
    obtain ⟨E, he, rfl⟩ := mem_image.mp hd
    obtain ⟨heA, hxe⟩ := mem_filter.mp he
    refine ⟨E, heA, ?_, hxe⟩
    intro y hy
    by_cases hxy : y = x
    · simpa [hxy] using hx
    · exact (mem_erase.mp (hDT (mem_erase.mpr ⟨hxy, hy⟩))).2

/-- 4一様族のリンクは、xを除いた台上の3集合族。 -/
theorem pointLink_triples (A : Finset (Finset α)) (V : Finset α) (x : α)
    (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V) :
    ∀ D ∈ pointLink A x, D ⊆ V.erase x ∧ D.card = 3 := by
  intro D hd
  obtain ⟨E, he, rfl⟩ := mem_image.mp hd
  obtain ⟨heA, hxe⟩ := mem_filter.mp he
  constructor
  · intro y hy
    exact mem_erase.mpr ⟨(mem_erase.mp hy).1, hA E heA (mem_erase.mp hy).2⟩
  · rw [card_erase_of_mem hxe, hu E heA]

theorem generated_iff_link19
    (A : Finset (Finset α)) (V S T : Finset α) (x : α)
    (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (he : 3061 ≤ A.card) (hS : S ⊆ V) (hT : T ⊆ V)
    (hs : 17 ≤ S.card) (ht : 17 ≤ T.card) (hx : uncovered A S x) (hxt : x ∈ T) :
    T ∈ generated A ↔ ∃ D ∈ pointLink A x, D ⊆ T.erase x := by
  rw [generated_iff_exceptional_covered19 A V S T x hV hu hA he hS hT hs ht hx]
  simp only [hxt, true_implies]
  exact covered_iff_link_subset A T x hxt

/-- 18点上の3集合を含む条件を、補集合族の反復シャドウへ移す。 -/
theorem link_subset_iff_complement_shadow
    (L : Finset (Finset α)) (W U : Finset α) (k : ℕ)
    (hW : W.card = 18) (hL : ∀ D ∈ L, D ⊆ W ∧ D.card = 3)
    (hU : U ⊆ W) (hc : U.card = 3 + k) :
    (∃ D ∈ L, D ⊆ U) ↔
      W \ U ∈ (Finset.shadow^[k]) (L.image (fun D => W \ D)) := by
  classical
  rw [Finset.mem_shadow_iterate_iff_exists_mem_card_add]
  constructor
  · rintro ⟨D, hd, hdu⟩
    refine ⟨W \ D, mem_image.mpr ⟨D, hd, rfl⟩, sdiff_subset_sdiff Subset.rfl hdu, ?_⟩
    rw [card_sdiff (hL D hd).1, card_sdiff hU, hW, (hL D hd).2, hc]
    have hb := card_le_card hU
    rw [hW, hc] at hb
    omega
  · rintro ⟨Q, hq, hsub, _⟩
    obtain ⟨D, hd, rfl⟩ := mem_image.mp hq
    refine ⟨D, hd, ?_⟩
    intro x hx
    by_contra hxu
    exact (mem_sdiff.mp (hsub (mem_sdiff.mpr ⟨(hL D hd).1 hx, hxu⟩))).2 hx

/-- 例外点を含む大集合の生成を、リンク補集合族のシャドウ所属と同値にする。 -/
theorem generated_iff_shadow19
    (A : Finset (Finset α)) (V S T : Finset α) (x : α) (k : ℕ)
    (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (he : 3061 ≤ A.card) (hS : S ⊆ V) (hT : T ⊆ V)
    (hs : 17 ≤ S.card) (ht : 17 ≤ T.card) (hx : uncovered A S x)
    (hxt : x ∈ T) (hc : T.card = 4 + k) :
    T ∈ generated A ↔ (V.erase x) \ (T.erase x) ∈
      (Finset.shadow^[k]) ((pointLink A x).image (fun D => (V.erase x) \ D)) := by
  rw [generated_iff_link19 A V S T x hV hu hA he hS hT hs ht hx hxt]
  apply link_subset_iff_complement_shadow
  · rw [card_erase_of_mem (hT hxt), hV]
  · exact pointLink_triples A V x hu hA
  · intro y hy
    exact mem_erase.mpr ⟨(mem_erase.mp hy).1, hT (mem_erase.mp hy).2⟩
  · rw [card_erase_of_mem hxt, hc]; omega

#print axioms generated_iff_shadow19
#print axioms link_subset_iff_complement_shadow
#print axioms pointLink_triples
#print axioms generated_iff_link19
#print axioms card_pointLink
#print axioms pointLink_lower19
#print axioms covered_iff_link_subset
/-- リンクを含む各層の個数は、補集合族の反復シャドウの個数と一致する。 -/
theorem card_link_layer_eq_shadow
    (L : Finset (Finset α)) (W : Finset α) (k : ℕ)
    (hW : W.card = 18) (hL : ∀ D ∈ L, D ⊆ W ∧ D.card = 3) (hk : k ≤ 15) :
    ((W.powersetCard (3 + k)).filter (fun U => ∃ D ∈ L, D ⊆ U)).card =
      ((Finset.shadow^[k]) (L.image (fun D => W \ D))).card := by
  classical
  let F := (W.powersetCard (3 + k)).filter (fun U => ∃ D ∈ L, D ⊆ U)
  have hi : Set.InjOn (fun U => W \ U) (F : Set (Finset α)) := by
    intro U hu V hv heq
    have huW := (mem_powersetCard.mp (mem_filter.mp hu).1).1
    have hvW := (mem_powersetCard.mp (mem_filter.mp hv).1).1
    have hh := congrArg (fun Q => W \ Q) heq
    simpa only [Finset.sdiff_sdiff_eq_self huW, Finset.sdiff_sdiff_eq_self hvW] using hh
  have him : F.image (fun U => W \ U) =
      (Finset.shadow^[k]) (L.image (fun D => W \ D)) := by
    ext Q
    constructor
    · intro hq
      obtain ⟨U, hu, rfl⟩ := mem_image.mp hq
      obtain ⟨huc, hlu⟩ := mem_filter.mp hu
      obtain ⟨huW, huc⟩ := mem_powersetCard.mp huc
      exact (link_subset_iff_complement_shadow L W U k hW hL huW huc).mp hlu
    · intro hq
      obtain ⟨R, hr, hQR, hc⟩ :=
        Finset.mem_shadow_iterate_iff_exists_mem_card_add.mp hq
      obtain ⟨D, hd, rfl⟩ := mem_image.mp hr
      have hQW : Q ⊆ W := hQR.trans sdiff_subset
      have hdc : (W \ D).card = 15 := by
        rw [card_sdiff (hL D hd).1, hW, (hL D hd).2]
      have huc : (W \ Q).card = 3 + k := by
        rw [card_sdiff hQW, hW]
        omega
      refine mem_image.mpr ⟨W \ Q, ?_, Finset.sdiff_sdiff_eq_self hQW⟩
      apply mem_filter.mpr
      refine ⟨mem_powersetCard.mpr ⟨sdiff_subset, huc⟩, ?_⟩
      apply (link_subset_iff_complement_shadow L W (W \ Q) k hW hL sdiff_subset huc).mpr
      simpa only [Finset.sdiff_sdiff_eq_self hQW] using hq
  rw [← him, card_image_iff.mpr hi]

/-- 例外点のリンクの各大きな層は生成和族へ単射する。 -/
theorem link_layer_le_largeCount19
    (A : Finset (Finset α)) (V S : Finset α) (x : α) (k : ℕ)
    (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (he : 3061 ≤ A.card) (hS : S ⊆ V) (hs : 17 ≤ S.card)
    (hx : uncovered A S x) (hk : 13 ≤ k) :
    (((V.erase x).powersetCard (3 + k)).filter
      (fun U => ∃ D ∈ pointLink A x, D ⊆ U)).card ≤ largeCount (generated A) := by
  classical
  apply card_le_card_of_injOn (fun U => insert x U)
  · intro U huF
    obtain ⟨huc, hlu⟩ := mem_filter.mp huF
    obtain ⟨huW, huc⟩ := mem_powersetCard.mp huc
    have hxu : x ∉ U := fun h => (mem_erase.mp (huW h)).1 rfl
    have hTV : insert x U ⊆ V := insert_subset (hS hx.1) (huW.trans (erase_subset _ _))
    have htc : 17 ≤ (insert x U).card := by rw [card_insert_of_not_mem hxu, huc]; omega
    apply mem_filter.mpr
    refine ⟨?_, htc⟩
    apply (generated_iff_link19 A V S (insert x U) x hV hu hA he hS hTV hs htc hx
      (mem_insert_self _ _)).mpr
    simpa only [erase_insert hxu] using hlu
  · intro U huF T htF heq
    have huW := (mem_powersetCard.mp (mem_filter.mp huF).1).1
    have htW := (mem_powersetCard.mp (mem_filter.mp htF).1).1
    have hxu : x ∉ U := fun h => (mem_erase.mp (huW h)).1 rfl
    have hxt : x ∉ T := fun h => (mem_erase.mp (htW h)).1 rfl
    have hh := congrArg (fun Q => Q.erase x) heq
    simpa only [erase_insert hxu, erase_insert hxt] using hh

/-- リンク補集合族のシャドウの個数は、実際の大きな生成和の下界になる。 -/
theorem shadow_le_largeCount19
    (A : Finset (Finset α)) (V S : Finset α) (x : α) (k : ℕ)
    (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (he : 3061 ≤ A.card) (hS : S ⊆ V) (hs : 17 ≤ S.card)
    (hx : uncovered A S x) (hk : 13 ≤ k) (hk' : k ≤ 15) :
    ((Finset.shadow^[k]) ((pointLink A x).image (fun D => (V.erase x) \ D))).card
      ≤ largeCount (generated A) := by
  have hw : (V.erase x).card = 18 := by rw [card_erase_of_mem (hS hx.1), hV]
  rw [← card_link_layer_eq_shadow (pointLink A x) (V.erase x) k hw
    (pointLink_triples A V x hu hA) hk']
  exact link_layer_le_largeCount19 A V S x k hV hu hA he hS hs hx hk

#print axioms shadow_le_largeCount19
#print axioms link_layer_le_largeCount19
#print axioms card_link_layer_eq_shadow
theorem link_layer_le_card_layer19
    (A : Finset (Finset α)) (V S : Finset α) (x : α) (k : ℕ)
    (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (he : 3061 ≤ A.card) (hS : S ⊆ V) (hs : 17 ≤ S.card)
    (hx : uncovered A S x) (hk : 13 ≤ k) :
    (((V.erase x).powersetCard (3 + k)).filter
      (fun U => ∃ D ∈ pointLink A x, D ⊆ U)).card ≤ ((generated A).filter (fun T => T.card = 4 + k)).card := by
  classical
  apply card_le_card_of_injOn (fun U => insert x U)
  · intro U huF
    obtain ⟨huc, hlu⟩ := mem_filter.mp huF
    obtain ⟨huW, huc⟩ := mem_powersetCard.mp huc
    have hxu : x ∉ U := fun h => (mem_erase.mp (huW h)).1 rfl
    have hTV : insert x U ⊆ V := insert_subset (hS hx.1) (huW.trans (erase_subset _ _))
    have htc : 17 ≤ (insert x U).card := by rw [card_insert_of_not_mem hxu, huc]; omega
    apply mem_filter.mpr
    refine ⟨?_, by rw [card_insert_of_not_mem hxu, huc]; omega⟩
    apply (generated_iff_link19 A V S (insert x U) x hV hu hA he hS hTV hs htc hx
      (mem_insert_self _ _)).mpr
    simpa only [erase_insert hxu] using hlu
  · intro U huF T htF heq
    have huW := (mem_powersetCard.mp (mem_filter.mp huF).1).1
    have htW := (mem_powersetCard.mp (mem_filter.mp htF).1).1
    have hxu : x ∉ U := fun h => (mem_erase.mp (huW h)).1 rfl
    have hxt : x ∉ T := fun h => (mem_erase.mp (htW h)).1 rfl
    have hh := congrArg (fun Q => Q.erase x) heq
    simpa only [erase_insert hxu, erase_insert hxt] using hh


#print axioms link_layer_le_card_layer19
/-- 17,18,19点の層を重複なく合算したシャドウ下界。 -/
theorem shadow_sum_le_largeCount19
    (A : Finset (Finset α)) (V S : Finset α) (x : α)
    (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (he : 3061 ≤ A.card) (hS : S ⊆ V) (hs : 17 ≤ S.card)
    (hx : uncovered A S x) :
    (∑ k ∈ Icc 13 15,
      ((Finset.shadow^[k]) ((pointLink A x).image (fun D => (V.erase x) \ D))).card)
      ≤ largeCount (generated A) := by
  classical
  have hw : (V.erase x).card = 18 := by rw [card_erase_of_mem (hS hx.1), hV]
  calc
    _ ≤ ∑ k ∈ Icc 13 15, ((generated A).filter (fun T => T.card = 4 + k)).card := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hk
      rw [← card_link_layer_eq_shadow (pointLink A x) (V.erase x) k hw
        (pointLink_triples A V x hu hA) hhi]
      exact link_layer_le_card_layer19 A V S x k hV hu hA he hS hs hx hlo
    _ = ∑ k ∈ Icc 13 15,
        (((generated A).filter (fun T => 17 ≤ T.card)).filter (fun T => T.card - 4 = k)).card := by
      apply sum_congr rfl
      intro k hk
      apply congrArg Finset.card
      apply Finset.ext
      intro T
      simp only [mem_filter]
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hk
      constructor
      · rintro ⟨ha, hc⟩
        exact ⟨⟨ha, by omega⟩, by omega⟩
      · rintro ⟨⟨ha, hc⟩, hd⟩
        exact ⟨ha, by omega⟩
    _ = (((generated A).filter (fun T => 17 ≤ T.card)).filter
        (fun T => T.card - 4 ∈ Icc 13 15)).card :=
      sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ largeCount (generated A) := card_filter_le _ _

#print axioms shadow_sum_le_largeCount19
/-- 未被覆点の次数は256以下。境界値256を含む。 -/
theorem uncovered_degree_le256 (A : Finset (Finset α)) (V S : Finset α) (x : α)
    (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (hS : S ⊆ V) (hs : 17 ≤ S.card) (hx : uncovered A S x) :
    (incident A x).card ≤ 256 := by
  have hd : Disjoint (incident A x) (fourStar S x) := by
    apply disjoint_left.mpr
    intro E he hf
    exact hx.2 E (mem_filter.mp he).1
      (mem_powersetCard.mp (mem_filter.mp hf).1).1 (mem_filter.mp he).2
  have hb : incident A x ∪ fourStar S x ⊆ fourStar V x := by
    intro E he
    rcases mem_union.mp he with he | he
    · exact mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨hA E (mem_filter.mp he).1, hu E (mem_filter.mp he).1⟩, (mem_filter.mp he).2⟩
    · obtain ⟨hc, hxe⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨(mem_powersetCard.mp hc).1.trans hS, (mem_powersetCard.mp hc).2⟩, hxe⟩
  have hc := card_le_card hb
  rw [card_union_of_disjoint hd, card_fourStar V x (hS hx.1), hV] at hc
  have hn : Nat.choose (19 - 1) 3 = 816 := by decide
  rw [hn] at hc
  have hl := fourStar_large S x hx.1 hs
  omega

/-- 次数257以上なら、その点を含む17点以上の部分集合内で被覆できる。 -/
theorem degree257_covered (A : Finset (Finset α)) (V S : Finset α) (x : α)
    (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (hS : S ⊆ V) (hs : 17 ≤ S.card) (hx : x ∈ S)
    (hd : 257 ≤ (incident A x).card) : ∃ E ∈ A, E ⊆ S ∧ x ∈ E := by
  classical
  by_contra hn
  have hh : uncovered A S x := ⟨hx, by
    intro E he hES hxe
    exact hn ⟨E, he, hES, hxe⟩⟩
  have hb := uncovered_degree_le256 A V S x hV hu hA hS hs hh
  omega

/-- 次数256以下の点がなければ、全部分集合の大きな層が生成される。 -/
theorem no_low_degree_generates19 (A : Finset (Finset α)) (V S : Finset α)
    (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (hd : ∀ x ∈ V, 257 ≤ (incident A x).card)
    (hS : S ⊆ V) (hs : 17 ≤ S.card) : S ∈ generated A := by
  apply (generated_iff_covered A S (card_pos.mp (by omega))).mpr
  intro x hx
  exact degree257_covered A V S x hV hu hA hS hs hx (hd x (hS hx))

#print axioms uncovered_degree_le256
#print axioms degree257_covered
#print axioms no_low_degree_generates19
theorem card_large_subsets_of_card19 (V : Finset α) (hv : V.card = 19) :
    (V.powerset.filter (fun S => 17 ≤ S.card)).card = 191 := by
  have he : V.powerset.filter (fun S => 17 ≤ S.card) =
      (V.powersetCard 17 ∪ V.powersetCard 18) ∪ V.powersetCard 19 := by
    ext S
    simp only [mem_filter, mem_powerset, mem_union, mem_powersetCard]
    constructor
    · rintro ⟨hs, h17⟩
      have h19 : S.card ≤ 19 := hv ▸ card_le_card hs
      have hc : S.card = 17 ∨ S.card = 18 ∨ S.card = 19 := by omega
      rcases hc with hc | hc | hc
      · exact Or.inl (Or.inl ⟨hs, hc⟩)
      · exact Or.inl (Or.inr ⟨hs, hc⟩)
      · exact Or.inr ⟨hs, hc⟩
    · rintro ((⟨hs, hc⟩ | ⟨hs, hc⟩) | ⟨hs, hc⟩) <;> exact ⟨hs, by omega⟩
  have hd (a b : Nat) (hab : a ≠ b) : Disjoint (V.powersetCard a) (V.powersetCard b) := by
    apply disjoint_left.mpr
    intro S ha hb
    exact hab ((mem_powersetCard.mp ha).2.symm.trans (mem_powersetCard.mp hb).2)
  change (V.powerset.filter (fun S => 17 ≤ S.card)).card = 191
  rw [he, card_union_of_disjoint (disjoint_union_left.mpr ⟨hd 17 19 (by decide), hd 18 19 (by decide)⟩),
    card_union_of_disjoint (hd 17 18 (by decide))]
  simp only [card_powersetCard, hv]
  decide
#print axioms card_large_subsets_of_card19
/-- 例外点なし分岐：全点の次数が257以上なら191個の下界。 -/
theorem no_low_degree_lower191 (A : Finset (Finset α)) (V : Finset α)
    (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (hd : ∀ x ∈ V, 257 ≤ (incident A x).card) :
    191 ≤ largeCount (generated A) := by
  rw [← card_large_subsets_of_card19 V hV]
  apply card_le_card
  intro S hs
  obtain ⟨hSV, hsc⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨no_low_degree_generates19 A V S hV hu hA hd
    (mem_powerset.mp hSV) hsc, hsc⟩

#print axioms no_low_degree_lower191
/-- 3061辺以上では、次数256以下の点は高々一つ。 -/
theorem low_degree_unique19 (A : Finset (Finset α)) (V : Finset α) (x y : α)
    (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (he : 3061 ≤ A.card) (hx : x ∈ V) (hy : y ∈ V)
    (hdx : (incident A x).card ≤ 256) (hdy : (incident A y).card ≤ 256) : x = y := by
  by_contra hxy
  have hi : incident (remaining A x) y ⊆ incident A y := by
    intro E hE
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hE).1).1, (mem_filter.mp hE).2⟩
  have hr : remaining (remaining A x) y ⊆ ((V.erase x).erase y).powersetCard 4 := by
    intro E hE
    obtain ⟨hEx, hye⟩ := mem_filter.mp hE
    obtain ⟨heA, hxe⟩ := mem_filter.mp hEx
    refine mem_powersetCard.mpr ⟨?_, hu E heA⟩
    intro z hz
    apply mem_erase.mpr
    refine ⟨?_, mem_erase.mpr ⟨?_, hA E heA hz⟩⟩
    · intro h; subst z; exact hye hz
    · intro h; subst z; exact hxe hz
  have hb := card_le_card hr
  have hyx : y ∈ V.erase x := mem_erase.mpr ⟨Ne.symm hxy, hy⟩
  rw [card_powersetCard, card_erase_of_mem hyx, card_erase_of_mem hx, hV] at hb
  have hn : Nat.choose (19 - 1 - 1) 4 = 2380 := by decide
  rw [hn] at hb
  have hc := card_le_card hi
  have hp := remaining_incident_partition A x
  have hq := remaining_incident_partition (remaining A x) y
  omega

#print axioms low_degree_unique19
/-- 例外点なしを否定存在で述べた分岐は、比較族の下界を満たす。 -/
theorem comparison_of_no_exception19 (A : Finset (Finset α)) (V : Finset α) (N : ℕ)
    (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (hn : ¬ ∃ x ∈ V, (incident A x).card ≤ 256) :
    predicted N ≤ largeCount (generated A) := by
  apply (predicted_le191 N).trans
  apply no_low_degree_lower191 A V hV hu hA
  intro x hx
  have hh : ¬ (incident A x).card ≤ 256 := fun h => hn ⟨x, hx, h⟩
  omega

#print axioms comparison_of_no_exception19
theorem link_layer_le_containing_layer19
    (A : Finset (Finset α)) (V S : Finset α) (x : α) (k : ℕ)
    (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (he : 3061 ≤ A.card) (hS : S ⊆ V) (hs : 17 ≤ S.card)
    (hx : uncovered A S x) (hk : 13 ≤ k) :
    (((V.erase x).powersetCard (3 + k)).filter
      (fun U => ∃ D ∈ pointLink A x, D ⊆ U)).card ≤ ((generated A).filter (fun T => x ∈ T ∧ T.card = 4 + k)).card := by
  classical
  apply card_le_card_of_injOn (fun U => insert x U)
  · intro U huF
    obtain ⟨huc, hlu⟩ := mem_filter.mp huF
    obtain ⟨huW, huc⟩ := mem_powersetCard.mp huc
    have hxu : x ∉ U := fun h => (mem_erase.mp (huW h)).1 rfl
    have hTV : insert x U ⊆ V := insert_subset (hS hx.1) (huW.trans (erase_subset _ _))
    have htc : 17 ≤ (insert x U).card := by rw [card_insert_of_not_mem hxu, huc]; omega
    apply mem_filter.mpr
    refine ⟨?_, ⟨mem_insert_self _ _, by rw [card_insert_of_not_mem hxu, huc]; omega⟩⟩
    apply (generated_iff_link19 A V S (insert x U) x hV hu hA he hS hTV hs htc hx
      (mem_insert_self _ _)).mpr
    simpa only [erase_insert hxu] using hlu
  · intro U huF T htF heq
    have huW := (mem_powersetCard.mp (mem_filter.mp huF).1).1
    have htW := (mem_powersetCard.mp (mem_filter.mp htF).1).1
    have hxu : x ∉ U := fun h => (mem_erase.mp (huW h)).1 rfl
    have hxt : x ∉ T := fun h => (mem_erase.mp (htW h)).1 rfl
    have hh := congrArg (fun Q => Q.erase x) heq
    simpa only [erase_insert hxu, erase_insert hxt] using hh


theorem shadow_sum_le_containing19
    (A : Finset (Finset α)) (V S : Finset α) (x : α)
    (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (he : 3061 ≤ A.card) (hS : S ⊆ V) (hs : 17 ≤ S.card)
    (hx : uncovered A S x) :
    (∑ k ∈ Icc 13 15,
      ((Finset.shadow^[k]) ((pointLink A x).image (fun D => (V.erase x) \ D))).card)
      ≤ (((generated A).filter (fun T => 17 ≤ T.card)).filter (fun T => x ∈ T)).card := by
  classical
  have hw : (V.erase x).card = 18 := by rw [card_erase_of_mem (hS hx.1), hV]
  calc
    _ ≤ ∑ k ∈ Icc 13 15, ((generated A).filter (fun T => x ∈ T ∧ T.card = 4 + k)).card := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hk
      rw [← card_link_layer_eq_shadow (pointLink A x) (V.erase x) k hw
        (pointLink_triples A V x hu hA) hhi]
      exact link_layer_le_containing_layer19 A V S x k hV hu hA he hS hs hx hlo
    _ = ∑ k ∈ Icc 13 15,
        ((((generated A).filter (fun T => 17 ≤ T.card)).filter (fun T => x ∈ T)).filter (fun T => T.card - 4 = k)).card := by
      apply sum_congr rfl
      intro k hk
      apply congrArg Finset.card
      apply Finset.ext
      intro T
      simp only [mem_filter]
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hk
      constructor
      · rintro ⟨ha, hxt, hc⟩
        exact ⟨⟨⟨ha, by omega⟩, hxt⟩, by omega⟩
      · rintro ⟨⟨⟨ha, hc⟩, hxt⟩, hd⟩
        exact ⟨ha, hxt, by omega⟩
    _ = ((((generated A).filter (fun T => 17 ≤ T.card)).filter (fun T => x ∈ T)).filter
        (fun T => T.card - 4 ∈ Icc 13 15)).card :=
      sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ (((generated A).filter (fun T => 17 ≤ T.card)).filter (fun T => x ∈ T)).card := card_filter_le _ _


#print axioms link_layer_le_containing_layer19
#print axioms shadow_sum_le_containing19
theorem card_large_subsets18 (W : Finset α) (hw : W.card = 18) :
    (W.powerset.filter (fun T => 17 ≤ T.card)).card = 19 := by
  have hf : W.powerset.filter (fun T => 17 ≤ T.card) = W.powersetCard 17 ∪ W.powersetCard 18 := by
    ext T
    simp only [mem_filter, mem_powerset, mem_union, mem_powersetCard]
    constructor
    · rintro ⟨ht, hc⟩
      have hb := card_le_card ht
      rw [hw] at hb
      by_cases hh : T.card = 17
      · exact Or.inl ⟨ht, hh⟩
      · exact Or.inr ⟨ht, by omega⟩
    · rintro (⟨ht, hc⟩ | ⟨ht, hc⟩) <;> exact ⟨ht, by omega⟩
  have hd : Disjoint (W.powersetCard 17) (W.powersetCard 18) := by
    apply disjoint_left.mpr
    intro T ht hu
    have h1 := (mem_powersetCard.mp ht).2
    have h2 := (mem_powersetCard.mp hu).2
    omega
  rw [hf, card_union_of_disjoint hd, card_powersetCard, card_powersetCard, hw]
  decide

theorem avoiding_exception_lower19
    (A : Finset (Finset α)) (V S : Finset α) (x : α)
    (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (he : 3061 ≤ A.card) (hS : S ⊆ V) (hs : 17 ≤ S.card)
    (hx : uncovered A S x) :
    19 ≤ (((generated A).filter (fun T => 17 ≤ T.card)).filter (fun T => x ∉ T)).card := by
  have hw : (V.erase x).card = 18 := by rw [card_erase_of_mem (hS hx.1), hV]
  rw [← card_large_subsets18 (V.erase x) hw]
  apply card_le_card
  intro T ht
  obtain ⟨htW, htc⟩ := mem_filter.mp ht
  have htW := mem_powerset.mp htW
  have hxt : x ∉ T := fun h => (mem_erase.mp (htW h)).1 rfl
  have hg : T ∈ generated A := by
    apply (generated_iff_exceptional_covered19 A V S T x hV hu hA he hS
      (htW.trans (erase_subset _ _)) hs htc hx).mpr
    exact fun h => (hxt h).elim
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hg, htc⟩, hxt⟩

theorem exceptional_total_lower19
    (A : Finset (Finset α)) (V S : Finset α) (x : α)
    (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (he : 3061 ≤ A.card) (hS : S ⊆ V) (hs : 17 ≤ S.card)
    (hx : uncovered A S x) :
    19 + (∑ k ∈ Icc 13 15,
      ((Finset.shadow^[k]) ((pointLink A x).image (fun D => (V.erase x) \ D))).card)
      ≤ largeCount (generated A) := by
  have h1 := shadow_sum_le_containing19 A V S x hV hu hA he hS hs hx
  have h2 := avoiding_exception_lower19 A V S x hV hu hA he hS hs hx
  have hp := filter_card_add_filter_neg_card_eq_card
    (s := (generated A).filter (fun T => 17 ≤ T.card)) (fun T => x ∈ T)
  unfold largeCount
  omega

#print axioms card_large_subsets18
#print axioms avoiding_exception_lower19
#print axioms exceptional_total_lower19
/-- 3061辺以上なら、任意の台上の点のリンク補集合族は空でない。 -/
theorem link_complements_nonempty19 (A : Finset (Finset α)) (V : Finset α) (x : α)
    (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (he : 3061 ≤ A.card) (hx : x ∈ V) :
    ((pointLink A x).image (fun D => (V.erase x) \ D)).Nonempty := by
  have hb := pointLink_lower19 A V x hV hx hu hA
  have hn : (pointLink A x).Nonempty := card_pos.mp (by omega)
  obtain ⟨D, hd⟩ := hn
  exact ⟨_, mem_image.mpr ⟨D, hd, rfl⟩⟩

#print axioms link_complements_nonempty19

/-- 例外点リンクの各層の個数は、xを含む生成和の同サイズ層の個数に等しい。 -/
theorem link_layer_eq_card_layer19
    (A : Finset (Finset α)) (V S : Finset α) (x : α) (k : ℕ)
    (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (he : 3061 ≤ A.card) (hS : S ⊆ V) (hs : 17 ≤ S.card)
    (hx : uncovered A S x) (hk : 13 ≤ k) :
    (((V.erase x).powersetCard (3 + k)).filter
      (fun U => ∃ D ∈ pointLink A x, D ⊆ U)).card =
      ((generated A).filter (fun T => T.card = 4 + k ∧ x ∈ T)).card := by
  classical
  let F : Finset (Finset α) :=
    ((V.erase x).powersetCard (3 + k)).filter
      (fun U => ∃ D ∈ pointLink A x, D ⊆ U)
  let R : Finset (Finset α) :=
    (generated A).filter (fun T => T.card = 4 + k ∧ x ∈ T)
  have hxV : x ∈ V := hS hx.1
  have himage : F.image (fun U => insert x U) = R := by
    ext T
    constructor
    · intro hT
      obtain ⟨U, huF, rfl⟩ := mem_image.mp hT
      obtain ⟨huc, hlu⟩ := mem_filter.mp huF
      obtain ⟨huW, huc⟩ := mem_powersetCard.mp huc
      have hxu : x ∉ U := fun h => (mem_erase.mp (huW h)).1 rfl
      have hTV : insert x U ⊆ V := insert_subset hxV (huW.trans (erase_subset _ _))
      have htc : 17 ≤ (insert x U).card := by
        rw [card_insert_of_not_mem hxu, huc]; omega
      apply mem_filter.mpr
      refine ⟨?_, by rw [card_insert_of_not_mem hxu, huc]; omega, mem_insert_self _ _⟩
      apply (generated_iff_link19 A V S (insert x U) x hV hu hA he hS hTV hs htc hx
        (mem_insert_self _ _)).mpr
      simpa only [erase_insert hxu] using hlu
    · intro hT
      obtain ⟨hg, hc, hxt⟩ := mem_filter.mp hT
      have hTV : T ⊆ V := (generated_subset_support hg).trans (biUnion_subset.mpr hA)
      have ht : 17 ≤ T.card := by omega
      have hlu := (generated_iff_link19 A V S T x hV hu hA he hS hTV hs ht hx hxt).mp hg
      refine mem_image.mpr ⟨T.erase x, ?_, insert_erase hxt⟩
      apply mem_filter.mpr
      refine ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · intro y hy
        exact mem_erase.mpr ⟨(mem_erase.mp hy).1, hTV (mem_erase.mp hy).2⟩
      · rw [card_erase_of_mem hxt, hc]; omega
      · simpa only [erase_insert] using hlu
  have hinj : Set.InjOn (fun U => insert x U) (F : Set (Finset α)) := by
    intro U huF T htF heq
    have huW := (mem_powersetCard.mp (mem_filter.mp huF).1).1
    have htW := (mem_powersetCard.mp (mem_filter.mp htF).1).1
    have hxu : x ∉ U := fun h => (mem_erase.mp (huW h)).1 rfl
    have hxt : x ∉ T := fun h => (mem_erase.mp (htW h)).1 rfl
    have hh := congrArg (fun Q => Q.erase x) heq
    simpa only [erase_insert hxu, erase_insert hxt] using hh
  change F.card = R.card
  rw [← himage, card_image_iff.mpr hinj]

/-- 19点・例外点ありで、全体の大きな生成和をxを含む層と残存族の大きな生成和へ重複なく分解する。 -/
theorem largeCount_eq_shadow_sum_add_remaining19
    (A : Finset (Finset α)) (V S : Finset α) (x : α)
    (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (he : 3061 ≤ A.card) (hS : S ⊆ V) (hs : 17 ≤ S.card)
    (hx : uncovered A S x) :
    largeCount (generated A) =
      (∑ k ∈ Icc 13 15,
        ((Finset.shadow^[k]) ((pointLink A x).image (fun D => (V.erase x) \ D))).card)
      + largeCount (generated (remaining A x)) := by
  classical
  let C : Finset (Finset α) := (generated A).filter (fun T => 17 ≤ T.card ∧ x ∈ T)
  let D : Finset (Finset α) := (generated A).filter (fun T => 17 ≤ T.card ∧ x ∉ T)
  have hsplit : largeCount (generated A) = C.card + D.card := by
    rw [largeCount]
    change ((generated A).filter (fun T => 17 ≤ T.card)).card = C.card + D.card
    rw [← filter_card_add_filter_neg_card_eq_card
      (s := (generated A).filter (fun T => 17 ≤ T.card)) (p := fun T => x ∈ T)]
    have hC : ((generated A).filter (fun T => 17 ≤ T.card)).filter (fun T => x ∈ T) = C := by
      ext T; simp [C, and_assoc]
    have hDf : ((generated A).filter (fun T => 17 ≤ T.card)).filter
        (fun T => ¬ x ∈ T) = D := by
      ext T; simp [D, and_assoc]
    rw [hC, hDf]
  have hcont : C.card =
      (∑ k ∈ Icc 13 15,
        ((Finset.shadow^[k]) ((pointLink A x).image (fun D => (V.erase x) \ D))).card) := by
    have hval : ∀ T ∈ C, T.card - 4 ∈ Icc 13 15 := by
      intro T hT
      obtain ⟨hg, hc17, hxt⟩ := mem_filter.mp hT
      have hTV : T ⊆ V := (generated_subset_support hg).trans (biUnion_subset.mpr hA)
      have hc19 : T.card ≤ 19 := hV ▸ card_le_card hTV
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hright : C.filter (fun T => T.card - 4 ∈ Icc 13 15) = C :=
      Finset.filter_eq_self.mpr hval
    have hfib := sum_card_fiberwise_eq_card_filter C (Icc 13 15) (fun T => T.card - 4)
    have hlayer : ∀ k ∈ Icc 13 15,
        ((Finset.shadow^[k]) ((pointLink A x).image (fun D => (V.erase x) \ D))).card =
          (C.filter (fun T => T.card - 4 = k)).card := by
      intro k hk
      have hw : (V.erase x).card = 18 := by rw [card_erase_of_mem (hS hx.1), hV]
      rw [← card_link_layer_eq_shadow (pointLink A x) (V.erase x) k hw
        (pointLink_triples A V x hu hA) (mem_Icc.mp hk).2]
      rw [link_layer_eq_card_layer19 A V S x k hV hu hA he hS hs hx (mem_Icc.mp hk).1]
      have hk13 : 13 ≤ k := (mem_Icc.mp hk).1
      apply congrArg Finset.card
      ext T
      simp only [C, mem_filter]
      constructor
      · rintro ⟨hg, hc, hxt⟩
        exact ⟨⟨hg, by omega, hxt⟩, by omega⟩
      · rintro ⟨⟨hg, hc, hxt⟩, hk'⟩
        have h4 : 4 ≤ T.card := by omega
        have hcard : T.card = k + 4 := Nat.eq_add_of_sub_eq h4 hk'
        exact ⟨hg, by omega, hxt⟩
    calc C.card = (C.filter (fun T => T.card - 4 ∈ Icc 13 15)).card :=
          (congrArg Finset.card hright).symm
      _ = ∑ k ∈ Icc 13 15, (C.filter (fun T => T.card - 4 = k)).card := hfib.symm
      _ = ∑ k ∈ Icc 13 15,
            ((Finset.shadow^[k]) ((pointLink A x).image (fun D => (V.erase x) \ D))).card := by
          apply sum_congr rfl
          intro k hk
          exact (hlayer k hk).symm
  have hD : D.card = largeCount (generated (remaining A x)) := by
    have hrem : D = (generated (remaining A x)).filter (fun T => 17 ≤ T.card) := by
      ext T
      constructor
      · intro hT
        obtain ⟨hg, hc, hxnot⟩ := mem_filter.mp hT
        exact mem_filter.mpr ⟨by
          simpa only [remaining] using generated_delete_point hg hxnot, hc⟩
      · intro hT
        obtain ⟨hg, hc⟩ := mem_filter.mp hT
        have hxnot : x ∉ T := by
          intro hxT
          obtain ⟨E, hE, hxE⟩ := mem_biUnion.mp (generated_subset_support hg hxT)
          exact (mem_filter.mp hE).2 hxE
        exact mem_filter.mpr ⟨generated_mono (filter_subset _ _) hg, hc, hxnot⟩
    rw [hrem, largeCount]
  rw [hsplit, hcont, hD]

/-- 3061辺以上の19点族は、全点次数257以上か、次数256以下の点が一意に存在するかのいずれか。 -/
theorem exception_dichotomy19 (A : Finset (Finset α)) (V : Finset α)
    (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (he : 3061 ≤ A.card) :
    (∀ x ∈ V, 257 ≤ (incident A x).card) ∨
      (∃ x ∈ V, (incident A x).card ≤ 256 ∧
        ∀ y ∈ V, (incident A y).card ≤ 256 → y = x) := by
  classical
  by_cases h : ∃ x ∈ V, (incident A x).card ≤ 256
  · right
    obtain ⟨x, hxV, hxd⟩ := h
    refine ⟨x, hxV, hxd, ?_⟩
    intro y hyV hyd
    exact low_degree_unique19 A V y x hV hu hA he hyV hxV hyd hxd
  · left
    intro x hxV
    have hh : ¬ (incident A x).card ≤ 256 := fun hc => h ⟨x, hxV, hc⟩
    omega

/-- 3317辺以上の19点族では全191個の大集合が生成され、比較下界を満たす。 -/
theorem predicted_le_largeCount_of_dense19 (A : Finset (Finset α)) (V : Finset α)
    (N : Nat) (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (he : 3317 ≤ A.card) :
    predicted N ≤ largeCount (generated A) := by
  have hall : (generated A).filter (fun S => 17 ≤ S.card) =
      V.powerset.filter (fun S => 17 ≤ S.card) := by
    ext S
    constructor
    · intro hS
      obtain ⟨hg, hc⟩ := mem_filter.mp hS
      exact mem_filter.mpr ⟨mem_powerset.mpr
        ((generated_subset_support hg).trans (biUnion_subset.mpr hA)), hc⟩
    · intro hS
      obtain ⟨hSV, hc⟩ := mem_filter.mp hS
      exact mem_filter.mpr
        ⟨dense19_generates_large A V S hV hu hA he (mem_powerset.mp hSV) hc, hc⟩
  have hcount : largeCount (generated A) = 191 := by
    rw [largeCount, hall, card_large_subsets_of_card19 V hV]
  exact (predicted_le191 N).trans hcount.symm.le

/-- xを含む大きな部分集合の個数を、xを除いた台上の部分集合の個数へ移す。 -/
theorem card_subset_ge_point (V : Finset α) (x : α) (n : Nat) (hx : x ∈ V) :
    ((V.powerset.filter (fun S => n + 1 ≤ S.card)).filter
      (fun S => x ∈ S)).card =
      ((V.erase x).powerset.filter (fun T => n ≤ T.card)).card := by
  classical
  let G : Finset (Finset α) :=
    (V.erase x).powerset.filter (fun T => n ≤ T.card)
  have himage : G.image (fun T => insert x T) =
      (V.powerset.filter (fun S => n + 1 ≤ S.card)).filter (fun S => x ∈ S) := by
    ext S
    constructor
    · intro hS
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hS
      obtain ⟨hTW, hTn⟩ := mem_filter.mp hT
      have hTW : T ⊆ V := (mem_powerset.mp hTW).trans (erase_subset _ _)
      have hxT : x ∉ T := fun h => (mem_erase.mp (mem_powerset.mp (mem_filter.mp hT).1 h)).1 rfl
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
        (insert_subset hx hTW), by rw [card_insert_of_not_mem hxT]; omega⟩,
        mem_insert_self _ _⟩
    · intro hS
      obtain ⟨hS1, hxS⟩ := mem_filter.mp hS
      obtain ⟨hSV, hSn⟩ := mem_filter.mp hS1
      have hSV : S ⊆ V := mem_powerset.mp hSV
      refine mem_image.mpr ⟨S.erase x, ?_, insert_erase hxS⟩
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr ?_, ?_⟩
      · intro y hy
        exact mem_erase.mpr ⟨(mem_erase.mp hy).1, hSV (mem_erase.mp hy).2⟩
      · rw [card_erase_of_mem hxS]; omega
  have hinj : Set.InjOn (fun T => insert x T) (G : Set (Finset α)) := by
    intro T hT U hU heq
    have hTW := mem_powerset.mp (mem_filter.mp hT).1
    have hUW := mem_powerset.mp (mem_filter.mp hU).1
    have hxT : x ∉ T := fun h => (mem_erase.mp (hTW h)).1 rfl
    have hxU : x ∉ U := fun h => (mem_erase.mp (hUW h)).1 rfl
    have hh := congrArg (fun Q => Q.erase x) heq
    simpa only [erase_insert hxT, erase_insert hxU] using hh
  rw [← himage, card_image_iff.mpr hinj]

/-- 18点台で17点以上の部分集合は19個。 -/
theorem card_powerset_ge17_of_card18 (W : Finset α) (hW : W.card = 18) :
    (W.powerset.filter (fun T => 17 ≤ T.card)).card = 19 := by
  classical
  have he : W.powerset.filter (fun T => 17 ≤ T.card) =
      W.powersetCard 17 ∪ W.powersetCard 18 := by
    ext S
    simp only [mem_filter, mem_powerset, mem_union, mem_powersetCard]
    constructor
    · rintro ⟨hs, h17⟩
      have h18 : S.card ≤ 18 := hW ▸ card_le_card hs
      rcases Nat.eq_or_lt_of_le h17 with hc | hc
      · exact Or.inl ⟨hs, hc.symm⟩
      · exact Or.inr ⟨hs, by omega⟩
    · rintro (⟨hs, hc⟩ | ⟨hs, hc⟩) <;> exact ⟨hs, by omega⟩
  have hd (a b : Nat) (hab : a ≠ b) :
      Disjoint (W.powersetCard a) (W.powersetCard b) := by
    apply disjoint_left.mpr
    intro S ha hb
    exact hab ((mem_powersetCard.mp ha).2.symm.trans (mem_powersetCard.mp hb).2)
  rw [he, card_union_of_disjoint (hd 17 18 (by decide))]
  simp only [card_powersetCard, hW]
  decide

/-- 18点台で16点以上の部分集合は172個。 -/
theorem card_powerset_ge16_of_card18 (W : Finset α) (hW : W.card = 18) :
    (W.powerset.filter (fun T => 16 ≤ T.card)).card = 172 := by
  classical
  have he : W.powerset.filter (fun T => 16 ≤ T.card) =
      (W.powersetCard 16 ∪ W.powersetCard 17) ∪ W.powersetCard 18 := by
    ext S
    simp only [mem_filter, mem_powerset, mem_union, mem_powersetCard]
    constructor
    · rintro ⟨hs, h16⟩
      have h18 : S.card ≤ 18 := hW ▸ card_le_card hs
      rcases Nat.eq_or_lt_of_le h16 with hc | hc
      · exact Or.inl (Or.inl ⟨hs, hc.symm⟩)
      rcases Nat.eq_or_lt_of_le (by omega : 17 ≤ S.card) with hc2 | hc2
      · exact Or.inl (Or.inr ⟨hs, hc2.symm⟩)
      · exact Or.inr ⟨hs, by omega⟩
    · rintro ((⟨hs, hc⟩ | ⟨hs, hc⟩) | ⟨hs, hc⟩) <;> exact ⟨hs, by omega⟩
  have hd (a b : Nat) (hab : a ≠ b) :
      Disjoint (W.powersetCard a) (W.powersetCard b) := by
    apply disjoint_left.mpr
    intro S ha hb
    exact hab ((mem_powersetCard.mp ha).2.symm.trans (mem_powersetCard.mp hb).2)
  rw [he, card_union_of_disjoint
    (disjoint_union_left.mpr ⟨hd 16 18 (by decide), hd 17 18 (by decide)⟩),
    card_union_of_disjoint (hd 16 17 (by decide))]
  simp only [card_powersetCard, hW]
  decide

/-- 19点台で17点以上かつxを含む部分集合は172個。 -/
theorem card_large_containing_point19 (V : Finset α) (x : α)
    (hV : V.card = 19) (hx : x ∈ V) :
    ((V.powerset.filter (fun S => 17 ≤ S.card)).filter (fun S => x ∈ S)).card = 172 := by
  have hw : (V.erase x).card = 18 := by rw [card_erase_of_mem hx, hV]
  have h := card_subset_ge_point V x 16 hx
  rw [show 16 + 1 = 17 by norm_num] at h
  rw [h, card_powerset_ge16_of_card18 (V.erase x) hw]

/-- 19点台で17点以上かつxを含まない部分集合は19個。 -/
theorem card_large_avoiding_point19 (V : Finset α) (x : α)
    (hV : V.card = 19) (hx : x ∈ V) :
    ((V.powerset.filter (fun S => 17 ≤ S.card)).filter (fun S => x ∉ S)).card = 19 := by
  have hw : (V.erase x).card = 18 := by rw [card_erase_of_mem hx, hV]
  have he : (V.powerset.filter (fun S => 17 ≤ S.card)).filter (fun S => x ∉ S) =
      (V.erase x).powerset.filter (fun T => 17 ≤ T.card) := by
    ext S
    simp only [mem_filter, mem_powerset, subset_erase]
    tauto
  rw [he, card_powerset_ge17_of_card18 (V.erase x) hw]

/-- 19点台で未被覆の証人が存在しなければ191個すべてが生成される。 -/
theorem largeCount_eq191_of_no_uncovered19 (A : Finset (Finset α)) (V : Finset α)
    (hV : V.card = 19) (hA : ∀ E ∈ A, E ⊆ V)
    (hno : ∀ S x, S ⊆ V → 17 ≤ S.card → ¬ uncovered A S x) :
    largeCount (generated A) = 191 := by
  classical
  have hall : (generated A).filter (fun S => 17 ≤ S.card) =
      V.powerset.filter (fun S => 17 ≤ S.card) := by
    ext S
    constructor
    · intro hS
      obtain ⟨hg, hc⟩ := mem_filter.mp hS
      exact mem_filter.mpr ⟨mem_powerset.mpr
        ((generated_subset_support hg).trans (biUnion_subset.mpr hA)), hc⟩
    · intro hS
      obtain ⟨hSV, hc⟩ := mem_filter.mp hS
      have hSV : S ⊆ V := mem_powerset.mp hSV
      have hn : S.Nonempty := card_pos.mp (by omega)
      apply mem_filter.mpr
      refine ⟨(generated_iff_covered A S hn).mpr ?_, hc⟩
      intro x hx
      by_contra hcov
      have hu : uncovered A S x := by
        refine ⟨hx, ?_⟩
        intro E hE hES hxE
        exact hcov ⟨E, hE, hES, hxE⟩
      exact hno S x hSV hc hu
  rw [largeCount, hall, card_large_subsets_of_card19 V hV]

/-- 例外点あり19点分岐で残る数値目標だけを切り出した命題。 -/
def ExceptionalShadowBound19 : Prop :=
  ∀ (α : Type) [DecidableEq α] (A : Finset (Finset α)) (V S : Finset α) (x : α)
    (N : Nat),
    3061 ≤ N → N ≤ 3876 → uniformFour A → A.card = N →
    V.card = 19 → (∀ E ∈ A, E ⊆ V) → S ⊆ V → 17 ≤ S.card →
    uncovered A S x →
    predicted N ≤
      (∑ k ∈ Icc 13 15,
        ((Finset.shadow^[k]) ((pointLink A x).image (fun D => (V.erase x) \ D))).card) +
      largeCount (generated (remaining A x))

/-- 19点の例外点あり分岐の数値目標から MinimumSupportBound への統合。 -/
theorem minimumSupportBound_of_exceptionalShadow19
    (hexc : ExceptionalShadowBound19) : MinimumSupportBound := by
  intro α inst A N hlo hhi hu hn hsupp
  classical
  let V : Finset α := A.biUnion id
  have hA : ∀ E ∈ A, E ⊆ V := fun E hE => subset_biUnion_of_mem id hE
  by_cases hwit : ∃ (S : Finset α) (x : α), S ⊆ V ∧ 17 ≤ S.card ∧ uncovered A S x
  · obtain ⟨S, x, hSV, hs, hx⟩ := hwit
    have he : 3061 ≤ A.card := hn.symm ▸ hlo
    have hdec := largeCount_eq_shadow_sum_add_remaining19 A V S x hsupp hu hA he hSV hs hx
    have hex := hexc α A V S x N hlo hhi hu hn hsupp hA hSV hs hx
    rw [hdec]
    exact hex
  · have hno : ∀ S x, S ⊆ V → 17 ≤ S.card → ¬ uncovered A S x := by
      intro S x hSV hs hx
      exact hwit ⟨S, x, hSV, hs, hx⟩
    rw [largeCount_eq191_of_no_uncovered19 A V hsupp hA hno]
    exact predicted_le191 N

#print axioms link_layer_eq_card_layer19
#print axioms largeCount_eq_shadow_sum_add_remaining19
#print axioms exception_dichotomy19
#print axioms predicted_le_largeCount_of_dense19
#print axioms card_subset_ge_point
#print axioms card_powerset_ge17_of_card18
#print axioms card_powerset_ge16_of_card18
#print axioms card_large_containing_point19
#print axioms card_large_avoiding_point19
#print axioms largeCount_eq191_of_no_uncovered19
#print axioms minimumSupportBound_of_exceptionalShadow19

/-- The remaining family generates all 19 large subsets avoiding the exceptional point. -/
theorem remaining_largeCount_eq19_of_uncovered19
    (A : Finset (Finset α)) (V S : Finset α) (x : α)
    (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (he : 3061 ≤ A.card) (hS : S ⊆ V) (hs : 17 ≤ S.card)
    (hx : uncovered A S x) :
    largeCount (generated (remaining A x)) = 19 := by
  classical
  have hxV : x ∈ V := hS hx.1
  have hdx := uncovered_degree_le256 A V S x hV hu hA hS hs hx
  have hB : ∀ E ∈ remaining A x, E ⊆ V.erase x := by
    intro E hE
    obtain ⟨hEA, hxE⟩ := mem_filter.mp hE
    exact subset_erase.mpr ⟨hA E hEA, hxE⟩
  have hall : (generated (remaining A x)).filter (fun T => 17 ≤ T.card) =
      (V.erase x).powerset.filter (fun T => 17 ≤ T.card) := by
    ext T
    constructor
    · intro hT
      obtain ⟨hg, hc⟩ := mem_filter.mp hT
      exact mem_filter.mpr ⟨mem_powerset.mpr
        ((generated_subset_support hg).trans (biUnion_subset.mpr hB)), hc⟩
    · intro hT
      obtain ⟨hTW, hc⟩ := mem_filter.mp hT
      have hTW : T ⊆ V.erase x := mem_powerset.mp hTW
      have hTV : T ⊆ V := hTW.trans (erase_subset x V)
      apply mem_filter.mpr
      refine ⟨(generated_iff_covered (remaining A x) T (card_pos.mp (by omega))).mpr ?_, hc⟩
      intro y hy
      have hyx : y ≠ x := (mem_erase.mp (hTW hy)).1
      have hdy : 257 ≤ (incident A y).card := by
        by_contra hn
        have hlow : (incident A y).card ≤ 256 := by omega
        exact hyx (low_degree_unique19 A V x y hV hu hA he hxV (hTV hy) hdx hlow).symm
      obtain ⟨E, hEA, hET, hyE⟩ :=
        degree257_covered A V T y hV hu hA hTV hc hy hdy
      refine ⟨E, mem_filter.mpr ⟨hEA, ?_⟩, hET, hyE⟩
      intro hxE
      exact (mem_erase.mp (hTW (hET hxE))).1 rfl
  rw [largeCount, hall]
  apply card_powerset_ge17_of_card18
  rw [card_erase_of_mem hxV, hV]

/-- In the exceptional branch the exact count is the shadow sum plus 19. -/
theorem largeCount_eq_shadow_sum_add19
    (A : Finset (Finset α)) (V S : Finset α) (x : α)
    (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (he : 3061 ≤ A.card) (hS : S ⊆ V) (hs : 17 ≤ S.card)
    (hx : uncovered A S x) :
    largeCount (generated A) =
      (∑ k ∈ Icc 13 15,
        ((Finset.shadow^[k]) ((pointLink A x).image (fun D => (V.erase x) \ D))).card) + 19 := by
  rw [largeCount_eq_shadow_sum_add_remaining19 A V S x hV hu hA he hS hs hx,
    remaining_largeCount_eq19_of_uncovered19 A V S x hV hu hA he hS hs hx]

#print axioms remaining_largeCount_eq19_of_uncovered19
#print axioms largeCount_eq_shadow_sum_add19

/-- 未被覆の証人がある分岐では比較パラメータは必ず1〜256に入る。 -/
theorem exceptional_parameter_range19 (A : Finset (Finset α)) (V S : Finset α) (x : α)
    (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (he : 3061 ≤ A.card) (hS : S ⊆ V) (hs : 17 ≤ S.card)
    (hx : uncovered A S x) :
    A.card ≤ 3316 ∧ 1 ≤ A.card - 3060 ∧ A.card - 3060 ≤ 256 := by
  have hl := pointLink_lower19 A V x hV (hS hx.1) hu hA
  rw [card_pointLink] at hl
  have hu := uncovered_degree_le256 A V S x hV hu hA hS hs hx
  omega

/-- リンク補集合族の個数はリンクの個数と一致する。 -/
theorem card_link_complements19 (A : Finset (Finset α)) (V : Finset α) (x : α)
    (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V) :
    ((pointLink A x).image (fun D => (V.erase x) \ D)).card = (pointLink A x).card := by
  apply card_image_iff.mpr
  intro D hd E he heq
  have h := congrArg (fun Q => (V.erase x) \ Q) heq
  simpa only [Finset.sdiff_sdiff_eq_self (pointLink_triples A V x hu hA D hd).1,
    Finset.sdiff_sdiff_eq_self (pointLink_triples A V x hu hA E he).1] using h

/-- 比較に使うGは15一様で、個数はr=N−3060以上。 -/
theorem link_complements_comparison_data19 (A : Finset (Finset α)) (V : Finset α) (x : α)
    (hV : V.card = 19) (hx : x ∈ V) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V) :
    (∀ Q ∈ (pointLink A x).image (fun D => (V.erase x) \ D), Q.card = 15) ∧
    A.card - 3060 ≤ ((pointLink A x).image (fun D => (V.erase x) \ D)).card := by
  constructor
  · intro Q hq
    obtain ⟨D, hd, rfl⟩ := mem_image.mp hq
    obtain ⟨hDW, hc⟩ := pointLink_triples A V x hu hA D hd
    rw [card_sdiff hDW, card_erase_of_mem hx, hV, hc]
  · rw [card_link_complements19 A V x hu hA]
    exact pointLink_lower19 A V x hV hx hu hA

attribute [-instance] instDecidableEqFin in
/-- 18点上の15集合colex初期区間との2集合シャドウ比較。 -/
theorem shadow_pairs_lower18 (G C : Finset (Finset (Fin 18)))
    (hG : ∀ S ∈ G, S.card = 15) (hcard : C.card ≤ G.card)
    (hC : Finset.Colex.IsInitSeg C 15) :
    ((Finset.shadow^[13]) C).card ≤ ((Finset.shadow^[13]) G).card := by
  exact Finset.iterated_kk (n := 18) (r := 15) (k := 13) hG hcard hC

#print axioms exceptional_parameter_range19
#print axioms card_link_complements19
#print axioms link_complements_comparison_data19
#print axioms shadow_pairs_lower18
/-- N≥3317では全点の次数が257以上となり、例外点は存在しない。 -/
theorem dense19_degree257 (A : Finset (Finset α)) (V : Finset α)
    (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (he : 3317 ≤ A.card) : ∀ x ∈ V, 257 ≤ (incident A x).card := by
  intro x hx
  have hh := pointLink_lower19 A V x hV hx hu hA
  rw [card_pointLink] at hh
  omega

/-- 比較族自身への分解等式の適用。未被覆の証人は別途必要。 -/
theorem predicted_eq_initial_shadow_sum (N : ℕ) (S : Finset ℕ) (x : ℕ)
    (hlo : 3061 ≤ N) (hhi : N ≤ 3316)
    (hS : S ⊆ Icc 1 19) (hs : 17 ≤ S.card)
    (hx : uncovered (initialFamily N) S x) :
    predicted N =
      (∑ k ∈ Icc 13 15,
        ((Finset.shadow^[k]) ((pointLink (initialFamily N) x).image
          (fun D => ((Icc 1 19).erase x) \ D))).card) + 19 := by
  have hn : (initialFamily N).card = N := card_initialFamily N (by omega)
  exact largeCount_eq_shadow_sum_add19 (initialFamily N) (Icc 1 19) S x
    (by decide) (initialFamily_uniform N)
    (fun E hE => (mem_powersetCard.mp (mem_filter.mp hE).1).1)
    (by omega) hS hs hx

#print axioms dense19_degree257
#print axioms predicted_eq_initial_shadow_sum
/-- 15一様族の14回シャドウは、台の各点の単集合からなる。 -/
theorem singleton_shadow_eq_support_image (G : Finset (Finset α))
    (hu : ∀ E ∈ G, E.card = 15) :
    (Finset.shadow^[14]) G = (G.biUnion id).image (fun x => ({x} : Finset α)) := by
  classical
  ext T
  rw [Finset.mem_shadow_iterate_iff_exists_mem_card_add]
  constructor
  · rintro ⟨E, he, hTE, hc⟩
    have ht : T.card = 1 := by rw [hu E he] at hc; omega
    obtain ⟨x, rfl⟩ := card_eq_one.mp ht
    exact mem_image.mpr ⟨x, mem_biUnion.mpr ⟨E, he, hTE (mem_singleton_self _)⟩, rfl⟩
  · intro ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    obtain ⟨E, he, hxe⟩ := mem_biUnion.mp hx
    exact ⟨E, he, singleton_subset_iff.mpr hxe, by rw [hu E he, card_singleton]⟩

/-- 単点シャドウの下界にはKKを使わず、台上の15集合の総数で足りる。 -/
theorem card_le_choose_singleton_shadow (G : Finset (Finset α))
    (hu : ∀ E ∈ G, E.card = 15) :
    G.card ≤ (((Finset.shadow^[14]) G).card).choose 15 := by
  classical
  have hc : ((Finset.shadow^[14]) G).card = (G.biUnion id).card := by
    rw [singleton_shadow_eq_support_image G hu]
    apply card_image_iff.mpr
    intro x hx y hy heq
    exact singleton_injective heq
  rw [hc, ← card_powersetCard]
  apply card_le_card
  intro E he
  exact mem_powersetCard.mpr ⟨subset_biUnion_of_mem id he, hu E he⟩

/-- 単点シャドウの4区分。次数rの境界は1、16、136。 -/
theorem singleton_shadow_four_ranges (G : Finset (Finset α))
    (hu : ∀ E ∈ G, E.card = 15) (hne : G.Nonempty) :
    15 ≤ ((Finset.shadow^[14]) G).card ∧
    (2 ≤ G.card → 16 ≤ ((Finset.shadow^[14]) G).card) ∧
    (17 ≤ G.card → 17 ≤ ((Finset.shadow^[14]) G).card) ∧
    (137 ≤ G.card → 18 ≤ ((Finset.shadow^[14]) G).card) := by
  have hb := card_le_choose_singleton_shadow G hu
  have hp : 0 < G.card := card_pos.mpr hne
  have h15 : 15 ≤ ((Finset.shadow^[14]) G).card := by
    by_contra hn
    have hh : ((Finset.shadow^[14]) G).card < 15 := by omega
    rw [Nat.choose_eq_zero_of_lt hh] at hb
    omega
  refine ⟨h15, ?_, ?_, ?_⟩
  · intro hg
    by_contra hn
    have hh : ((Finset.shadow^[14]) G).card = 15 := by omega
    rw [hh] at hb
    norm_num at hb
    omega
  · intro hg
    by_contra hn
    have hh : ((Finset.shadow^[14]) G).card ≤ 16 := by omega
    have hm := Nat.choose_le_choose 15 hh
    have hc : Nat.choose 16 15 = 16 := by decide
    rw [hc] at hm
    omega
  · intro hg
    by_contra hn
    have hh : ((Finset.shadow^[14]) G).card ≤ 17 := by omega
    have hm := Nat.choose_le_choose 15 hh
    have hc : Nat.choose 17 15 = 136 := by decide
    rw [hc] at hm
    omega

#print axioms singleton_shadow_eq_support_image
#print axioms card_le_choose_singleton_shadow
#print axioms singleton_shadow_four_ranges
end Jafari
