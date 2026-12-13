import Mathlib

theorem col_bound (n v a : Nat) (hn : 0 < n) (ha : 0 < a) (ha2 : a ≤ n + 1)
    (L : Fin n → Real × Real × Real)
    (hvcard : (Finset.univ.filter (fun i : Fin n => (L i).2.1 = 0)).card = v)
    (hnot : ∀ i : Fin n, (L i).2.1 = 0 → (L i).1 * (a : Real) ≠ -((L i).2.2))
    (hone : ∀ (i : Fin n) (b b' : Nat),
      (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0 →
      (L i).1 * (a : Real) - (L i).2.1 * (b' : Real) + (L i).2.2 = 0 → b = b')
    (hcov : ∀ b : Nat, 0 < b → a + b ≤ n + 1 →
      ∃ i : Fin n, (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0) :
    n + 1 - a ≤ n - v := by
  classical
  set A : Finset Nat := Finset.Icc 1 (n + 1 - a) with hA
  have hAcard : A.card = n + 1 - a := by
    rw [hA, Nat.card_Icc]
    omega
  set F : Finset (Fin n) := Finset.univ.filter (fun i => (L i).2.1 ≠ 0) with hF
  have hFcard : F.card = n - v := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i => (L i).2.1 ≠ 0)
    have hneg : (Finset.univ.filter (fun i : Fin n => ¬ (L i).2.1 ≠ 0)).card = v := by
      have hcongr : (Finset.univ.filter (fun i : Fin n => ¬ (L i).2.1 ≠ 0))
          = (Finset.univ.filter (fun i : Fin n => (L i).2.1 = 0)) := by
        apply Finset.filter_congr
        intro i _
        simp
      rw [hcongr, hvcard]
    have huniv : (Finset.univ : Finset (Fin n)).card = n := by
      rw [Finset.card_univ, Fintype.card_fin]
    rw [hneg, huniv] at hsplit
    have hFdef : F = Finset.univ.filter (fun i => (L i).2.1 ≠ 0) := rfl
    rw [hFdef]
    omega
  have hex : ∀ b : Nat, ∃ i : Fin n,
      (b ∈ A → (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0) := by
    intro b
    by_cases hb : b ∈ A
    · have h1 : 0 < b := by rw [hA, Finset.mem_Icc] at hb; omega
      have h2 : a + b ≤ n + 1 := by rw [hA, Finset.mem_Icc] at hb; omega
      obtain ⟨i, hi⟩ := hcov b h1 h2
      exact ⟨i, fun _ => hi⟩
    · exact ⟨⟨0, hn⟩, fun h => absurd h hb⟩
  let f : Nat → Fin n := fun b => Classical.choose (hex b)
  have hf : ∀ b, b ∈ A →
      (L (f b)).1 * (a : Real) - (L (f b)).2.1 * (b : Real) + (L (f b)).2.2 = 0 :=
    fun b hb => Classical.choose_spec (hex b) hb
  have hmem : ∀ b ∈ A, f b ∈ F := by
    intro b hb
    rw [hF, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hQ0
    have heq := hf b hb
    have hPa : (L (f b)).1 * (a : Real) = -((L (f b)).2.2) := by
      rw [hQ0] at heq
      linarith
    exact hnot (f b) hQ0 hPa
  have hinj : ∀ b ∈ A, ∀ b' ∈ A, f b = f b' → b = b' := by
    intro b hb b' hb' hff
    have h1 := hf b hb
    have h2 := hf b' hb'
    rw [← hff] at h2
    exact hone (f b) b b' h1 h2
  have hcard := Finset.card_le_card_of_injOn (f := f) hmem hinj
  rw [hAcard, hFcard] at hcard
  exact hcard
