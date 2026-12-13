theorem count_split_rev (n : Nat) (L : Fin n → Real × Real × Real) (S : Finset (Fin n))
    (hcard : S.card = 2)
    (hline : ∀ i : Fin n, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
    (hsunny : ∀ i ∈ S, (L i).1 ≠ 0 ∧ (L i).2.1 ≠ 0 ∧ (L i).1 ≠ -((L i).2.1)) :
    (Finset.univ.filter (fun i : Fin n => (L i).1 = 0)).card
        + ((Finset.univ.filter (fun i : Fin n => (L i).2.1 = 0)).card
          + (Finset.univ.filter (fun i : Fin n => (L i).1 = -((L i).2.1))).card) ≤ n - 2 := by
  classical
  set F1 := Finset.univ.filter (fun i : Fin n => (L i).1 = 0) with hF1
  set F2 := Finset.univ.filter (fun i : Fin n => (L i).2.1 = 0) with hF2
  set F3 := Finset.univ.filter (fun i : Fin n => (L i).1 = -((L i).2.1)) with hF3
  set R := Finset.univ.filter (fun i : Fin n => i ∉ S) with hR
  have hRcard : R.card = n - 2 := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i => i ∉ S)
    have hSe : (Finset.univ.filter (fun i : Fin n => ¬ (i ∉ S))) = S := by
      ext i
      simp
    have huniv : (Finset.univ : Finset (Fin n)).card = n := by
      rw [Finset.card_univ, Fintype.card_fin]
    rw [hSe, huniv, hcard] at hsplit
    rw [hR]
    omega
  have hsub1 : F1 ⊆ R := by
    intro i hi
    rw [hF1, Finset.mem_filter] at hi
    rw [hR, Finset.mem_filter]
    exact ⟨Finset.mem_univ i, fun hiS => (hsunny i hiS).1 hi.2⟩
  have hsub2 : F2 ⊆ R := by
    intro i hi
    rw [hF2, Finset.mem_filter] at hi
    rw [hR, Finset.mem_filter]
    exact ⟨Finset.mem_univ i, fun hiS => (hsunny i hiS).2.1 hi.2⟩
  have hsub3 : F3 ⊆ R := by
    intro i hi
    rw [hF3, Finset.mem_filter] at hi
    rw [hR, Finset.mem_filter]
    exact ⟨Finset.mem_univ i, fun hiS => (hsunny i hiS).2.2 hi.2⟩
  have hd12 : Disjoint F1 F2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [hF1, Finset.mem_filter] at hx1
    rw [hF2, Finset.mem_filter] at hx2
    rcases hline x with h | h
    · exact h hx1.2
    · exact h hx2.2
  have hd23 : Disjoint F2 F3 := by
    rw [Finset.disjoint_left]
    intro x hx2 hx3
    rw [hF2, Finset.mem_filter] at hx2
    rw [hF3, Finset.mem_filter] at hx3
    rcases hline x with h | h
    · have key : (L x).1 = 0 := by rw [hx3.2, hx2.2]; ring
      exact h key
    · exact h hx2.2
  have hd13 : Disjoint F1 F3 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx3
    rw [hF1, Finset.mem_filter] at hx1
    rw [hF3, Finset.mem_filter] at hx3
    rcases hline x with h | h
    · exact h hx1.2
    · have key : -((L x).2.1) = 0 := by rw [← hx3.2]; exact hx1.2
      exact h (neg_eq_zero.mp key)
  have hd1_23 : Disjoint F1 (F2 ∪ F3) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx23
    rw [Finset.mem_union] at hx23
    rcases hx23 with h | h
    · have h12 := hd12
      rw [Finset.disjoint_left] at h12
      exact h12 hx1 h
    · have h13 := hd13
      rw [Finset.disjoint_left] at h13
      exact h13 hx1 h
  have e1 : (F1 ∪ (F2 ∪ F3)).card = F1.card + (F2 ∪ F3).card :=
    Finset.card_union_of_disjoint hd1_23
  have e2 : (F2 ∪ F3).card = F2.card + F3.card :=
    Finset.card_union_of_disjoint hd23
  have key : F1.card + (F2.card + F3.card) ≤ R.card := by
    rw [← e2, ← e1]
    exact Finset.card_le_card (Finset.union_subset hsub1 (Finset.union_subset hsub2 hsub3))
  rw [hRcard] at key
  simpa [hF1, hF2, hF3] using key
