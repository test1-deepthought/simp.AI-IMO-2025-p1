import Mathlib

set_option linter.unusedVariables false

/-- With exactly `k` sunny lines, the non-sunny lines split into the `h` horizontal,
`v` vertical and `d` diagonal ones, so `h + v + d = n - k`. -/
theorem hvd_card (n k : Nat) (L : Fin n → Real × Real × Real) (S : Finset (Fin n))
    (hcard : S.card = k)
    (hline : ∀ i : Fin n, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
    (hsunny : ∀ i ∈ S, (L i).1 ≠ 0 ∧ (L i).2.1 ≠ 0 ∧ (L i).1 ≠ -((L i).2.1))
    (hout : ∀ i : Fin n, i ∉ S →
      ¬ ((L i).1 ≠ 0 ∧ (L i).2.1 ≠ 0 ∧ (L i).1 ≠ -((L i).2.1)))
    (h v d : Nat)
    (hh : (Finset.univ.filter (fun i : Fin n => (L i).1 = 0)).card = h)
    (hv : (Finset.univ.filter (fun i : Fin n => (L i).2.1 = 0)).card = v)
    (hd : (Finset.univ.filter (fun i : Fin n => (L i).1 = -((L i).2.1))).card = d) :
    h + v + d = n - k := by
  classical
  set H : Finset (Fin n) := Finset.univ.filter (fun i => (L i).1 = 0) with hH
  set V : Finset (Fin n) := Finset.univ.filter (fun i => (L i).2.1 = 0) with hV
  set D : Finset (Fin n) := Finset.univ.filter (fun i => (L i).1 = -((L i).2.1)) with hD
  have hHc : H.card = h := by rw [hH]; exact hh
  have hVc : V.card = v := by rw [hV]; exact hv
  have hDc : D.card = d := by rw [hD]; exact hd
  have hUS : (Finset.univ \ S : Finset (Fin n)) = H ∪ V ∪ D := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, hH, hV, hD]
    constructor
    · intro hi
      have hneg := hout i hi
      tauto
    · intro hi hiS
      have hs := hsunny i hiS
      tauto
  have hHV : Disjoint H V := by
    rw [Finset.disjoint_left]
    intro i hiH hiV
    rw [hH, Finset.mem_filter] at hiH
    rw [hV, Finset.mem_filter] at hiV
    rcases hline i with h | h
    · exact h hiH.2
    · exact h hiV.2
  have hHVD : Disjoint (H ∪ V) D := by
    rw [Finset.disjoint_left]
    intro i hi hiD
    rw [hD, Finset.mem_filter] at hiD
    rw [Finset.mem_union] at hi
    have key : (L i).1 = 0 ∨ (L i).2.1 = 0 := by
      rcases hi with hi | hi
      · rw [hH, Finset.mem_filter] at hi
        exact Or.inl hi.2
      · rw [hV, Finset.mem_filter] at hi
        exact Or.inr hi.2
    rcases key with h0 | h0
    · rcases hline i with h | h
      · exact h h0
      · exact h (by rw [hiD.2] at h0; linarith)
    · rcases hline i with h | h
      · exact h (by rw [h0] at hiD; linarith)
      · exact h h0
  have hcard1 : (H ∪ V).card = h + v := by
    rw [Finset.card_union_of_disjoint hHV, hHc, hVc]
  have hcard2 : (H ∪ V ∪ D).card = h + v + d := by
    rw [Finset.card_union_of_disjoint hHVD, hcard1, hDc]
  have hmain : (Finset.univ \ S : Finset (Fin n)).card = n - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]
  rw [hUS, hcard2] at hmain
  exact hmain
