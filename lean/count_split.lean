import Mathlib

theorem count_split (n : Nat) (L : Fin n → Real × Real × Real) (S : Finset (Fin n))
    (hcard : S.card = 2)
    (hline : ∀ i : Fin n, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
    (hout : ∀ i : Fin n, i ∉ S →
      ¬ ((L i).1 ≠ 0 ∧ (L i).2.1 ≠ 0 ∧ (L i).1 ≠ -((L i).2.1))) :
    n - 2 ≤ (Finset.univ.filter (fun i : Fin n => (L i).1 = 0)).card
          + (Finset.univ.filter (fun i : Fin n => (L i).2.1 = 0)).card
          + (Finset.univ.filter (fun i : Fin n => (L i).1 = -((L i).2.1))).card := by
  classical
  set F1 : Finset (Fin n) := Finset.univ.filter (fun i => (L i).1 = 0) with hF1
  set F2 : Finset (Fin n) := Finset.univ.filter (fun i => (L i).2.1 = 0) with hF2
  set F3 : Finset (Fin n) := Finset.univ.filter (fun i => (L i).1 = -((L i).2.1)) with hF3
  set R : Finset (Fin n) := Finset.univ.filter (fun i => i ∉ S) with hR
  have hsub : R ⊆ F1 ∪ (F2 ∪ F3) := by
    intro i hi
    rw [hR, Finset.mem_filter] at hi
    have hiS : i ∉ S := hi.2
    by_cases h1 : (L i).1 = 0
    · refine Finset.mem_union.mpr (Or.inl ?_)
      rw [hF1]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    · by_cases h2 : (L i).2.1 = 0
      · refine Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl ?_)))
        rw [hF2]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      · have h3 : (L i).1 = -((L i).2.1) := by
          by_contra hne
          exact hout i hiS ⟨h1, h2, hne⟩
        refine Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr ?_)))
        rw [hF3]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩
  have h1 : R.card = n - 2 := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i => i ∉ S)
    have hSe : (Finset.univ.filter (fun i : Fin n => ¬ (i ∉ S))) = S := by
      ext i
      simp
    have huniv : (Finset.univ : Finset (Fin n)).card = n := by
      rw [Finset.card_univ, Fintype.card_fin]
    rw [hSe, huniv, hcard] at hsplit
    have hRdef : R = Finset.univ.filter (fun i : Fin n => i ∉ S) := rfl
    rw [hRdef]
    omega
  have h2 : R.card ≤ (F1 ∪ (F2 ∪ F3)).card :=
    Finset.card_le_card hsub
  have h3 : (F1 ∪ (F2 ∪ F3)).card ≤ F1.card + (F2 ∪ F3).card := Finset.card_union_le _ _
  have h4 : (F2 ∪ F3).card ≤ F2.card + F3.card := Finset.card_union_le _ _
  omega
