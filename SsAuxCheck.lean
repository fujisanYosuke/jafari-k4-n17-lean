import SsAuxCore

/-!
# 証明書の検査器とその健全性

表の各行（主張 `Good s e u c t` と, その導出に使う `j`, 分割 `t₁`, 参照行番号）を 1 つの自然数に詰め,
二分木に置く. 検査器 `okRow` は Bool 値の計算で, `okRow_sound` が全行の `Good` を導く.
計算はカーネル（`decide +kernel`）で行い, `native_decide` は使わない.
-/
namespace SsAux
open Finset

/-- 乗法的漸化式による二項係数（カーネル計算用）. -/
def chooseF (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => chooseF n k * (n - k) / (k + 1)

theorem chooseF_eq (n k : ℕ) : chooseF n k = n.choose k := by
  induction k with
  | zero => simp [chooseF]
  | succ k ih =>
    rw [chooseF, ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]

/-- `binSum a j = Σ_{i ≤ j} C(a,i)`. -/
def binSum (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => binSum a j + chooseF a (j + 1)

theorem binSum_eq (a j : ℕ) : binSum a j = ∑ i ∈ range (j + 1), a.choose i := by
  induction j with
  | zero => simp [binSum]
  | succ j ih => rw [binSum, ih, chooseF_eq, sum_range_succ _ (j + 1)]

def minB (a b : ℕ) : ℕ := bif Nat.ble a b then a else b

theorem minB_eq (a b : ℕ) : minB a b = min a b := by
  unfold minB
  cases h : Nat.ble a b with
  | true => rw [cond_true, min_eq_left (Nat.le_of_ble_eq_true h)]
  | false =>
    have : ¬ a ≤ b := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; exact Bool.noConfusion h
    rw [cond_false, min_eq_right (by omega)]

/-- 行番号で引ける二分木. -/
inductive Tree where
  | leaf (v : ℕ) : Tree
  | node (p : ℕ) (l r : Tree) : Tree

def Tree.get : Tree → ℕ → ℕ
  | .leaf v, _ => v
  | .node p l r, n => bif Nat.blt n p then l.get n else r.get n

/-- 行に詰めた第 `i` 欄（12 ビットずつ）.
0:s 1:e 2:u 3:c 4:t 5:j 6-9:t₁(q=1..4) 10-17: 参照行（q ごとに 2 個）. -/
def fld (r i : ℕ) : ℕ := r / 4096 ^ i % 4096

/-- 子の主張 `Good s e u c t` が自明規則または第 `idx` 行から従うか. -/
def okChild (T : Tree) (n idx s e u c t : ℕ) : Bool :=
  Nat.ble t 0 || (Nat.ble t 1 && Nat.ble c s) || Nat.blt (chooseF s 4) e ||
    (Nat.blt idx n && Nat.beq (fld (T.get idx) 0) s && Nat.ble (fld (T.get idx) 1) e &&
      Nat.ble u (fld (T.get idx) 2) && Nat.ble c (fld (T.get idx) 3) &&
      Nat.ble t (fld (T.get idx) 4))

/-- 行 `r` の, 消失点数 `q` の場合の検査. -/
def okQ (T : Tree) (n r q : ℕ) : Bool :=
  Nat.blt (fld r 0) q ||
    (okChild T n (fld r (8 + 2 * q)) (fld r 0 - q)
        (fld r 1 - minB (chooseF (fld r 0 - 1) 3 - chooseF (fld r 0 - 1 - fld r 5) 3)
          (chooseF (fld r 0 - q) (4 - q)))
        (fld r 2) (fld r 3) (fld r (5 + q)) &&
      okChild T n (fld r (9 + 2 * q)) (fld r 0 - q)
        (fld r 1 - minB (chooseF (fld r 0 - 1) 3 - chooseF (fld r 0 - 1 - fld r 5) 3)
          (chooseF (fld r 0 - q) (4 - q)))
        (fld r 2 + (4 - q)) (fld r 3 - q) (fld r 4 - fld r (5 + q)))

def okRow (T : Tree) (n r : ℕ) : Bool :=
  Nat.ble (fld r 3 + fld r 5) (fld r 0) && Nat.ble (fld r 4) (binSum (fld r 0 - fld r 2) (fld r 5)) &&
    okQ T n r 1 && okQ T n r 2 && okQ T n r 3 && okQ T n r 4

def okRange (T : Tree) (n lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => okRow T n (T.get (lo + k)) && okRange T n lo k

theorem okRange_spec {T : Tree} {n lo k : ℕ} (h : okRange T n lo k = true) :
    ∀ i, lo ≤ i → i < lo + k → okRow T n (T.get i) = true := by
  induction k with
  | zero => intro i h1 h2; omega
  | succ k ih =>
    intro i h1 h2
    rw [okRange, Bool.and_eq_true] at h
    by_cases hi : i = lo + k
    · rw [hi]; exact h.1
    · exact ih h.2 i h1 (by omega)

/-- 行 `r` の表す主張. -/
def RowGood (r : ℕ) : Prop := Good (fld r 0) (fld r 1) (fld r 2) (fld r 3) (fld r 4)

theorem okChild_sound {T : Tree} {n idx s e u c t : ℕ}
    (h : okChild T n idx s e u c t = true)
    (hrow : idx < n → fld (T.get idx) 0 = s → RowGood (T.get idx)) : Good s e u c t := by
  unfold okChild at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ((h | h) | h) | h
  · have h0 : t = 0 := Nat.le_zero.mp (Nat.le_of_ble_eq_true h)
    rw [h0]
    exact Good.zero s e u c
  · exact (Good.one (Nat.le_of_ble_eq_true h.2)).mono le_rfl le_rfl le_rfl
      (Nat.le_of_ble_eq_true h.1)
  · rw [chooseF_eq] at h
    exact Good.vacuous (Nat.le_of_ble_eq_true h)
  · obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    have hidx : idx < n := Nat.le_of_ble_eq_true h1
    have hs : fld (T.get idx) 0 = s := Nat.eq_of_beq_eq_true h2
    have hg := hrow hidx hs
    unfold RowGood at hg
    rw [hs] at hg
    exact hg.mono (Nat.le_of_ble_eq_true h3) (Nat.le_of_ble_eq_true h4)
      (Nat.le_of_ble_eq_true h5) (Nat.le_of_ble_eq_true h6)

/-- 検査を通った表の全行が正しい. -/
theorem table_sound {T : Tree} {n : ℕ} (hall : ∀ i, i < n → okRow T n (T.get i) = true) :
    ∀ s i, i < n → fld (T.get i) 0 = s → RowGood (T.get i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro i hi hs
    have h := hall i hi
    unfold okRow at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, hq1⟩, hq2⟩, hq3⟩, hq4⟩ := h
    unfold RowGood
    refine Good.step (fld (T.get i) 5) (Nat.le_of_ble_eq_true h1) ?_ ?_
    · rw [← binSum_eq]
      exact Nat.le_of_ble_eq_true h2
    · intro q hq1' hq4' hqs
      have hQ : okQ T n (T.get i) q = true := by
        have : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · exact hq1
        · exact hq2
        · exact hq3
        · exact hq4
      unfold okQ at hQ
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hQ
      rcases hQ with hQ | ⟨hQ1, hQ2⟩
      · have : fld (T.get i) 0 < q := Nat.le_of_ble_eq_true hQ
        omega
      · rw [minB_eq] at hQ1 hQ2
        simp only [chooseF_eq] at hQ1 hQ2
        have hlt : fld (T.get i) 0 - q < s := by omega
        refine ⟨fld (T.get i) (5 + q), fld (T.get i) 4 - fld (T.get i) (5 + q), by omega, ?_, ?_⟩
        · exact okChild_sound hQ1 (fun hidx hs' => ih _ hlt _ hidx hs')
        · exact okChild_sound hQ2 (fun hidx hs' => ih _ hlt _ hidx hs')

#print axioms table_sound

end SsAux
