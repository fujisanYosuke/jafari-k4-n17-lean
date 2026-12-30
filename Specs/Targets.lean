/-! Locked target statements (draft, 2026-12-10).
   Statements copied verbatim from Jafari.lean. verify.py checks that the
   proved theorem statement matches this lock. Not imported by the build. -/

theorem shadow_sum_le_largeCount19
    (A : Finset (Finset α)) (V S : Finset α) (x : α)
    (hV : V.card = 19) (hu : uniformFour A) (hA : ∀ E ∈ A, E ⊆ V)
    (he : 3061 ≤ A.card) (hS : S ⊆ V) (hs : 17 ≤ S.card)
    (hx : uncovered A S x) :
    (∑ k ∈ Icc 13 15,
      ((Finset.shadow^[k]) ((pointLink A x).image (fun D => (V.erase x) \ D))).card)
      ≤ largeCount (generated A)
