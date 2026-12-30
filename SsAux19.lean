import Jafari
import Mathlib.Tactic.Push

/-!
# 19 点の例外分岐 `Jafari.ExceptionalShadowBound19` の証明

GitHub の main（commit 68cff16）では未証明だった命題の, 独立な証明.
max-lex 初期族の点 19 のリンク補集合族を `Fin 18` へ順序を反転して移すと colex 初期区間になる.
あとは Mathlib の反復 Kruskal–Katona（`Finset.iterated_kk`）で比較する.
-/
namespace SsAux
open Finset

section Transport
variable {α : Type*} [DecidableEq α]

/-- 埋め込み `g : Fin n ↪ α` に沿って族を `Fin n` 上へ引き戻す. -/
def pull {n : ℕ} (g : Fin n ↪ α) (G : Finset (Finset α)) : Finset (Finset (Fin n)) :=
  univ.filter (fun s => s.map g ∈ G)

theorem mem_pull {n : ℕ} {g : Fin n ↪ α} {G : Finset (Finset α)} {s : Finset (Fin n)} :
    s ∈ pull g G ↔ s.map g ∈ G := by
  simp [pull]

/-- 引き戻しは反復シャドウの個数を変えない. -/
theorem card_shadow_pull {n : ℕ} (g : Fin n ↪ α) (G : Finset (Finset α))
    (hG : ∀ T ∈ G, T ⊆ univ.map g) (k : ℕ) :
    ((Finset.shadow^[k]) (pull g G)).card = ((Finset.shadow^[k]) G).card := by
  have h : ((Finset.shadow^[k]) (pull g G)).image (fun s => s.map g) =
      (Finset.shadow^[k]) G := by
    ext T
    rw [mem_image, Finset.mem_shadow_iterate_iff_exists_mem_card_add]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨s, hs, hts, hc⟩ := Finset.mem_shadow_iterate_iff_exists_mem_card_add.mp ht
      exact ⟨s.map g, mem_pull.mp hs, map_subset_map.mpr hts, by rw [card_map, card_map, hc]⟩
    · rintro ⟨S, hS, hTS, hc⟩
      obtain ⟨s, _, rfl⟩ := subset_map_iff.mp (hG S hS)
      obtain ⟨t, hts, rfl⟩ := subset_map_iff.mp hTS
      refine ⟨t, Finset.mem_shadow_iterate_iff_exists_mem_card_add.mpr
        ⟨s, mem_pull.mpr hS, hts, ?_⟩, rfl⟩
      rwa [card_map, card_map] at hc
  rw [← h, card_image_of_injective _ (map_injective g)]

end Transport

/-! ### max-lex 初期族の性質 -/

theorem mem_init_iff (N : ℕ) (E : Finset ℕ) :
    E ∈ Jafari.initialFamily N ↔ E ∈ Jafari.fourSets19 ∧ (Jafari.predecessors E).card < N := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := mem_filter.mp h
    exact ⟨h1, by rwa [Jafari.predecessors_eq_on19 h1]⟩
  · rintro ⟨h1, h2⟩
    exact mem_filter.mpr ⟨h1, by rwa [← Jafari.predecessors_eq_on19 h1]⟩

theorem maxLexLT_trans {S T U : Finset ℕ} (h1 : Jafari.maxLexLT S T) (h2 : Jafari.maxLexLT T U) :
    Jafari.maxLexLT S U :=
  (Jafari.maxLexLT_iff_key _ _).mpr
    (lt_trans ((Jafari.maxLexLT_iff_key _ _).mp h1) ((Jafari.maxLexLT_iff_key _ _).mp h2))

/-- 初期族は max-lex 順で下に閉じている. -/
theorem init_down {N : ℕ} {E F : Finset ℕ} (hE : E ∈ Jafari.initialFamily N)
    (hF : F ∈ Jafari.fourSets19) (h : Jafari.maxLexLT F E) : F ∈ Jafari.initialFamily N := by
  rw [mem_init_iff] at hE ⊢
  refine ⟨hF, lt_of_le_of_lt (card_le_card ?_) hE.2⟩
  intro T hT
  rw [Jafari.mem_predecessors] at hT ⊢
  exact ⟨hT.1, maxLexLT_trans hT.2 h⟩

/-- `N ≥ 3060` なら 18 点上の 4 集合は全て初期族に入る. -/
theorem init_low {N : ℕ} (hN : 3060 ≤ N) {E : Finset ℕ} (hE : E ∈ (Icc 1 18).powersetCard 4) :
    E ∈ Jafari.initialFamily N := by
  rw [mem_init_iff]
  obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hE
  have hE4 : E ∈ Jafari.fourSets19 :=
    mem_powersetCard.mpr ⟨hsub.trans (Icc_subset_Icc le_rfl (by norm_num)), hc⟩
  refine ⟨hE4, ?_⟩
  have hsubset : Jafari.predecessors E ⊆ ((Icc 1 18).powersetCard 4).erase E := by
    intro T hT
    obtain ⟨hp, hlt⟩ := (Jafari.mem_predecessors E T).mp hT
    refine mem_erase.mpr ⟨?_, mem_powersetCard.mpr ⟨?_, hp.1⟩⟩
    · rintro rfl
      exact lt_irrefl _ ((Jafari.maxLexLT_iff_key _ _).mp hlt)
    · intro y hy
      have h1 : y ≤ T.sup id := le_sup (f := id) hy
      have h2 := Jafari.maxLexLT_sup_le hlt
      have h3 : E.sup id ≤ 18 := Finset.sup_le (fun z hz => (mem_Icc.mp (hsub hz)).2)
      exact mem_Icc.mpr ⟨hp.2 y hy, by omega⟩
  have h := card_le_card hsubset
  have h18 : ((Icc 1 18 : Finset ℕ).powersetCard 4).card = 3060 := by
    rw [card_powersetCard]
    decide
  rw [card_erase_of_mem hE, h18] at h
  omega

/-- `N ≤ 3316` なら, 初期族の辺で 19 を含むものは 1 か 2 を含む. -/
theorem uncovered_init {N : ℕ} (hN : N ≤ 3316) :
    Jafari.uncovered (Jafari.initialFamily N) (Icc 3 19) 19 := by
  refine ⟨by decide, ?_⟩
  intro E hE hsub h19
  rw [mem_init_iff] at hE
  obtain ⟨_, hr⟩ := hE
  have hEsup : E.sup id = 19 :=
    le_antisymm (Finset.sup_le fun z hz => (mem_Icc.mp (hsub hz)).2) (le_sup (f := id) h19)
  have hsubset : Jafari.fourSets19 \ Jafari.fourStar (Icc 3 19) 19 ⊆ Jafari.predecessors E := by
    intro T hT
    obtain ⟨hT4, hTs⟩ := mem_sdiff.mp hT
    obtain ⟨hTsub, hTc⟩ := mem_powersetCard.mp hT4
    rw [Jafari.mem_predecessors]
    refine ⟨⟨hTc, fun y hy => (mem_Icc.mp (hTsub hy)).1⟩, ?_⟩
    by_cases h : 19 ∈ T
    · right
      have hTsup : T.sup id = 19 :=
        le_antisymm (Finset.sup_le fun z hz => (mem_Icc.mp (hTsub hz)).2) (le_sup (f := id) h)
      refine ⟨by rw [hTsup, hEsup], ?_⟩
      have hex : ∃ y ∈ T, y < 3 := by
        by_contra hno
        push_neg at hno
        apply hTs
        exact mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨fun y hy => mem_Icc.mpr ⟨hno y hy, (mem_Icc.mp (hTsub hy)).2⟩, hTc⟩, h⟩
      obtain ⟨m, hm, hmin⟩ := exists_min_image T id ⟨19, h⟩
      obtain ⟨y0, hy0, hy3⟩ := hex
      have hm3 : m < 3 := lt_of_le_of_lt (hmin y0 hy0) hy3
      refine ⟨m, hm, fun hmE => ?_, ?_⟩
      · have := (mem_Icc.mp (hsub hmE)).1
        omega
      · intro z hz
        rcases mem_union.mp hz with hz | hz
        · exact hmin z (mem_sdiff.mp hz).1
        · have := (mem_Icc.mp (hsub (mem_sdiff.mp hz).1)).1
          omega
    · left
      rw [hEsup]
      refine lt_of_le_of_lt (Finset.sup_le (a := 18) ?_) (by norm_num)
      intro y hy
      have h1 := (mem_Icc.mp (hTsub hy)).2
      have h2 : y ≠ 19 := fun h' => h (h' ▸ hy)
      show y ≤ 18
      omega
  have hstar : (Jafari.fourStar (Icc 3 19) 19).card = 560 := by
    rw [Jafari.card_fourStar _ _ (by decide)]
    decide
  have hs4 : Jafari.fourStar (Icc 3 19) 19 ⊆ Jafari.fourSets19 := by
    intro T hT
    obtain ⟨hT1, hT2⟩ := mem_powersetCard.mp (mem_filter.mp hT).1
    exact mem_powersetCard.mpr ⟨hT1.trans (Icc_subset_Icc (by norm_num) le_rfl), hT2⟩
  have h := card_le_card hsubset
  rw [card_sdiff hs4, Jafari.card_fourSets19, hstar] at h
  omega

/-- 19 を除いた台 `{1,…,18}`. -/
def W18 : Finset ℕ := (Icc 1 19).erase 19

theorem mem_W18 {y : ℕ} : y ∈ W18 ↔ 1 ≤ y ∧ y ≤ 18 := by
  unfold W18
  rw [mem_erase, mem_Icc]
  omega

/-- 順序を反転する埋め込み `i ↦ 18 - i`. -/
def rev18 : Fin 18 ↪ ℕ where
  toFun i := 18 - i.val
  inj' i j h := by
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    simp only at h
    omega

theorem rev18_apply (i : Fin 18) : rev18 i = 18 - i.val := rfl

theorem map_rev18_univ : (univ : Finset (Fin 18)).map rev18 = W18 := by
  ext y
  rw [mem_map, mem_W18]
  constructor
  · rintro ⟨i, _, rfl⟩
    have := i.isLt
    rw [rev18_apply]
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨⟨18 - y, by omega⟩, mem_univ _, ?_⟩
    rw [rev18_apply]
    show 18 - (18 - y) = y
    omega

theorem map_rev18_subset (s : Finset (Fin 18)) : s.map rev18 ⊆ W18 := by
  rw [← map_rev18_univ]
  exact map_subset_map.mpr (subset_univ s)

/-- 初期族の点 19 のリンク補集合族. -/
noncomputable def GI (N : ℕ) : Finset (Finset ℕ) :=
  (Jafari.pointLink (Jafari.initialFamily N) 19).image (fun D => W18 \ D)

/-- `Fin 18` の集合 `s` に対応する, 19 を含む辺. -/
def edgeOf (s : Finset (Fin 18)) : Finset ℕ := insert 19 (W18 \ s.map rev18)

theorem not_mem_19 (s : Finset (Fin 18)) : 19 ∉ W18 \ s.map rev18 := by
  intro h
  have := (mem_W18.mp (mem_sdiff.mp h).1).2
  omega

theorem mem_pull_GI {N : ℕ} {s : Finset (Fin 18)} :
    s ∈ pull rev18 (GI N) ↔ edgeOf s ∈ Jafari.initialFamily N := by
  rw [mem_pull]
  unfold GI edgeOf
  constructor
  · intro h
    obtain ⟨D, hD, hDs⟩ := mem_image.mp h
    obtain ⟨E, hE, rfl⟩ := mem_image.mp hD
    obtain ⟨hEI, h19⟩ := mem_filter.mp hE
    have hEsub : E ⊆ Icc 1 19 := (mem_powersetCard.mp ((mem_init_iff N E).mp hEI).1).1
    have hDsub : E.erase 19 ⊆ W18 := erase_subset_erase 19 hEsub
    have h' : W18 \ s.map rev18 = E.erase 19 := by
      rw [← hDs]
      exact Finset.sdiff_sdiff_eq_self hDsub
    rw [h', insert_erase h19]
    exact hEI
  · intro h
    refine mem_image.mpr
      ⟨W18 \ s.map rev18, ?_, Finset.sdiff_sdiff_eq_self (map_rev18_subset s)⟩
    refine mem_image.mpr ⟨_, mem_filter.mpr ⟨h, mem_insert_self _ _⟩, ?_⟩
    exact erase_insert (not_mem_19 s)

theorem card_edgeOf (s : Finset (Fin 18)) : (edgeOf s).card = 19 - s.card := by
  have h18 : W18.card = 18 := by decide
  have hs : s.card ≤ 18 := by simpa using card_le_univ s
  unfold edgeOf
  rw [card_insert_of_not_mem (not_mem_19 s), card_sdiff (map_rev18_subset s), card_map, h18]
  omega

theorem edgeOf_subset (s : Finset (Fin 18)) : edgeOf s ⊆ Icc 1 19 := by
  intro y hy
  rcases mem_insert.mp hy with rfl | hy
  · decide
  · have := mem_W18.mp (mem_sdiff.mp hy).1
    exact mem_Icc.mpr ⟨this.1, by omega⟩

theorem sup_edgeOf (s : Finset (Fin 18)) : (edgeOf s).sup id = 19 :=
  le_antisymm (Finset.sup_le fun _ hz => (mem_Icc.mp (edgeOf_subset s hz)).2)
    (le_sup (f := id) (mem_insert_self _ _))

/-- colex で小さい集合は, max-lex で先に来る辺に対応する. -/
theorem edgeOf_lt {s t : Finset (Fin 18)}
    (h : Finset.Colex.toColex t < Finset.Colex.toColex s) :
    Jafari.maxLexLT (edgeOf t) (edgeOf s) := by
  obtain ⟨a, has, hat, hlt⟩ := Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt.mp h
  obtain ⟨m, hm, hmax⟩ := exists_max_image (s \ t) id ⟨a, mem_sdiff.mpr ⟨has, hat⟩⟩
  obtain ⟨hms, hmt⟩ := mem_sdiff.mp hm
  have ham : a ≤ m := hmax a (mem_sdiff.mpr ⟨has, hat⟩)
  refine Or.inr ⟨by rw [sup_edgeOf, sup_edgeOf], rev18 m, ?_, ?_, ?_⟩
  · apply mem_insert_of_mem
    refine mem_sdiff.mpr ⟨map_rev18_subset s (mem_map_of_mem rev18 hms), ?_⟩
    intro h'
    exact hmt ((mem_map' rev18).mp h')
  · intro h'
    rcases mem_insert.mp h' with h' | h'
    · have := (mem_W18.mp (map_rev18_subset s (mem_map_of_mem rev18 hms))).2
      omega
    · exact (mem_sdiff.mp h').2 (mem_map_of_mem rev18 hms)
  · -- 対称差の元は全て `rev18 m` 以上
    have key : ∀ b : Fin 18, b ≤ m → rev18 m ≤ rev18 b := by
      intro b hb
      rw [rev18_apply, rev18_apply]
      have : b.val ≤ m.val := hb
      omega
    intro y hy
    rcases mem_union.mp hy with hy | hy
    · obtain ⟨h1, h2⟩ := mem_sdiff.mp hy
      have hy19 : y ≠ 19 := fun h' => h2 (h' ▸ mem_insert_self _ _)
      have h1' := (mem_insert.mp h1).resolve_left hy19
      obtain ⟨hyW, hyt⟩ := mem_sdiff.mp h1'
      have hys : y ∈ s.map rev18 := by
        by_contra hno
        exact h2 (mem_insert_of_mem (mem_sdiff.mpr ⟨hyW, hno⟩))
      obtain ⟨b, hb, rfl⟩ := mem_map.mp hys
      exact key b (hmax b (mem_sdiff.mpr ⟨hb, fun hbt => hyt (mem_map_of_mem rev18 hbt)⟩))
    · obtain ⟨h1, h2⟩ := mem_sdiff.mp hy
      have hy19 : y ≠ 19 := fun h' => h2 (h' ▸ mem_insert_self _ _)
      have h1' := (mem_insert.mp h1).resolve_left hy19
      obtain ⟨hyW, hys⟩ := mem_sdiff.mp h1'
      have hyt : y ∈ t.map rev18 := by
        by_contra hno
        exact h2 (mem_insert_of_mem (mem_sdiff.mpr ⟨hyW, hno⟩))
      obtain ⟨b, hb, rfl⟩ := mem_map.mp hyt
      exact key b ((hlt b hb (fun hbs => hys (mem_map_of_mem rev18 hbs))).le.trans ham)

theorem card_of_mem_pull {N : ℕ} {s : Finset (Fin 18)} (hs : s ∈ pull rev18 (GI N)) :
    s.card = 15 := by
  have h := Jafari.initialFamily_uniform N _ (mem_pull_GI.mp hs)
  rw [card_edgeOf] at h
  omega

/-- 初期族のリンク補集合族は `Fin 18` 上で colex 初期区間になる. -/
theorem isInitSeg_pull (N : ℕ) : Finset.Colex.IsInitSeg (pull rev18 (GI N)) 15 := by
  refine ⟨fun s hs => card_of_mem_pull (mem_coe.mp hs), ?_⟩
  intro s t hs ht
  obtain ⟨hlt, hc⟩ := ht
  rw [mem_pull_GI] at hs ⊢
  refine init_down hs ?_ (edgeOf_lt hlt)
  exact mem_powersetCard.mpr ⟨edgeOf_subset t, by rw [card_edgeOf, hc]⟩

/-- 初期族で点 19 を含む辺は高々 `N - 3060` 本. -/
theorem card_GI_le {N : ℕ} (hlo : 3060 ≤ N) (hhi : N ≤ 3876) : (GI N).card ≤ N - 3060 := by
  have h1 : (GI N).card ≤ (Jafari.incident (Jafari.initialFamily N) 19).card :=
    card_image_le.trans (Jafari.card_pointLink _ _).le
  have h2 := Jafari.remaining_incident_partition (Jafari.initialFamily N) 19
  rw [Jafari.card_initialFamily N hhi] at h2
  have h3 : ((Icc 1 18 : Finset ℕ).powersetCard 4).card ≤
      (Jafari.remaining (Jafari.initialFamily N) 19).card := by
    apply card_le_card
    intro E hE
    refine mem_filter.mpr ⟨init_low hlo hE, ?_⟩
    intro h19
    have := (mem_Icc.mp ((mem_powersetCard.mp hE).1 h19)).2
    omega
  have h18 : ((Icc 1 18 : Finset ℕ).powersetCard 4).card = 3060 := by
    rw [card_powersetCard]
    decide
  omega

/-- 反復シャドウの比較（Kruskal–Katona の移送）. -/
theorem shadow_compare {α : Type*} [DecidableEq α] {N : ℕ} (hlo : 3060 ≤ N) (hhi : N ≤ 3876)
    (W : Finset α) (hW : W.card = 18) (G : Finset (Finset α)) (hG : ∀ T ∈ G, T ⊆ W ∧ T.card = 15)
    (hcard : N - 3060 ≤ G.card) (k : ℕ) :
    ((Finset.shadow^[k]) (GI N)).card ≤ ((Finset.shadow^[k]) G).card := by
  let g : Fin 18 ↪ α :=
    (W.equivFinOfCardEq hW).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hg : (univ : Finset (Fin 18)).map g = W := by
    ext y
    rw [mem_map]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact ((W.equivFinOfCardEq hW).symm i).2
    · intro hy
      refine ⟨W.equivFinOfCardEq hW ⟨y, hy⟩, mem_univ _, ?_⟩
      simp [g]
  have hGW : ∀ T ∈ G, T ⊆ univ.map g := fun T hT => hg.symm ▸ (hG T hT).1
  have hGIW : ∀ T ∈ GI N, T ⊆ univ.map rev18 := by
    intro T hT
    obtain ⟨D, _, rfl⟩ := mem_image.mp hT
    rw [map_rev18_univ]
    exact sdiff_subset
  rw [← card_shadow_pull rev18 (GI N) hGIW k, ← card_shadow_pull g G hGW k]
  have hsized : ((pull g G : Finset (Finset (Fin 18))) : Set (Finset (Fin 18))).Sized 15 := by
    intro s hs
    have := (hG _ (mem_pull.mp (mem_coe.mp hs))).2
    rwa [card_map] at this
  have hle : (pull rev18 (GI N)).card ≤ (pull g G).card := by
    have h1 := card_shadow_pull rev18 (GI N) hGIW 0
    have h2 := card_shadow_pull g G hGW 0
    simp only [Function.iterate_zero, id_eq] at h1 h2
    rw [h1, h2]
    exact (card_GI_le hlo hhi).trans hcard
  have hkk := Finset.iterated_kk (n := 18) (r := 15) (k := k) hsized hle (isInitSeg_pull N)
  convert hkk

/-- 19 点の例外分岐. -/
theorem exceptionalShadowBound19 : Jafari.ExceptionalShadowBound19 := by
  intro α inst A V S x N hlo hhi hu hn hV hA hS hs hx
  have he : 3061 ≤ A.card := by omega
  have hN : N ≤ 3316 := by
    have := (Jafari.exceptional_parameter_range19 A V S x hV hu hA he hS hs hx).1
    omega
  have hxV : x ∈ V := hS hx.1
  have hdata := Jafari.link_complements_comparison_data19 A V x hV hxV hu hA
  rw [Jafari.predicted_eq_initial_shadow_sum N (Icc 3 19) 19 hlo hN
      (Icc_subset_Icc (by norm_num) le_rfl) (by decide) (uncovered_init hN),
    Jafari.remaining_largeCount_eq19_of_uncovered19 A V S x hV hu hA he hS hs hx]
  apply Nat.add_le_add_right
  apply sum_le_sum
  intro k _
  refine shadow_compare (by omega) hhi (V.erase x) ?_ _ ?_ ?_ k
  · rw [card_erase_of_mem hxV, hV]
  · intro T hT
    refine ⟨?_, hdata.1 T hT⟩
    obtain ⟨D, _, rfl⟩ := mem_image.mp hT
    exact sdiff_subset
  · rw [← hn]
    exact hdata.2

/-- 19 点版の下界. -/
theorem minimumSupportBound : Jafari.MinimumSupportBound :=
  Jafari.minimumSupportBound_of_exceptionalShadow19 exceptionalShadowBound19

#print axioms exceptionalShadowBound19
#print axioms minimumSupportBound

end SsAux
