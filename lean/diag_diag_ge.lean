-- diag_diag_ge: diagonal lines occupy exactly the anti-diagonals n-d+2 .. n+1.
theorem diag_diag_ge (n d : Nat) (L : Fin n → Real × Real × Real)
    (hn : 0 < n)
    (hline : ∀ i : Fin n, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
    (hDcard : (Finset.univ.filter (fun i : Fin n => (L i).1 = -((L i).2.1))).card = d)
    (hdiagforced : ∀ s : Nat, 2 ≤ s → s ≤ n + 1 → n - d + 2 ≤ s → ∃ i : Fin n, (L i).1 = -((L i).2.1) ∧ (L i).2.1 * (s : Real) = (L i).2.2)
    (a b : Nat) (i : Fin n)
    (hP : (L i).1 = -((L i).2.1))
    (heq : (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0) :
    n - d + 2 ≤ a + b := by
  classical
  set D : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (L i).1 = -((L i).2.1)) with hD
  have hdle : d ≤ n := by
    have h1 : D.card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.filter_subset (fun i : Fin n => (L i).1 = -((L i).2.1)) Finset.univ)
    rw [hD, hDcard, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hex : ∀ s : Nat, ∃ j : Fin n,
      (s ∈ Finset.Icc (n - d + 2) (n + 1) → ((L j).1 = -((L j).2.1) ∧ (L j).2.1 * (s : Real) = (L j).2.2)) := by
    intro s
    by_cases hs : s ∈ Finset.Icc (n - d + 2) (n + 1)
    · have h1 : n - d + 2 ≤ s := (Finset.mem_Icc.mp hs).1
      have h2 : s ≤ n + 1 := (Finset.mem_Icc.mp hs).2
      have h3 : 2 ≤ s := by omega
      obtain ⟨j, hj⟩ := hdiagforced s h3 h2 h1
      exact ⟨j, fun _ => hj⟩
    · exact ⟨⟨0, hn⟩, fun h' => absurd h' hs⟩
  let g : Nat → Fin n := fun s => Classical.choose (hex s)
  have hg : ∀ s, s ∈ Finset.Icc (n - d + 2) (n + 1) →
      ((L (g s)).1 = -((L (g s)).2.1) ∧ (L (g s)).2.1 * (s : Real) = (L (g s)).2.2) :=
    fun s hs => Classical.choose_spec (hex s) hs
  have hmemco : ∀ s ∈ Finset.Icc (n - d + 2) (n + 1), g s ∈ D := by
    intro s hs
    rw [hD, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (hg s hs).1⟩
  have hQne : ∀ s, s ∈ Finset.Icc (n - d + 2) (n + 1) → (L (g s)).2.1 ≠ 0 := by
    intro s hs h0
    have hPQ : (L (g s)).1 = -((L (g s)).2.1) := (hg s hs).1
    rcases hline (g s) with h | h
    · rw [h0, neg_zero] at hPQ
      exact h hPQ
    · exact h h0
  have hinj : Set.InjOn g (↑(Finset.Icc (n - d + 2) (n + 1)) : Set Nat) := by
    intro s hs s' hs' he
    have h0 := hQne s hs
    have h1 := (hg s hs).2
    have h2 := (hg s' hs').2
    rw [← he] at h2
    have hrow : ((s : Real)) = ((s' : Real)) := mul_left_cancel₀ h0 (by rw [h1, h2])
    exact Nat.cast_injective hrow
  set img : Finset (Fin n) := (Finset.Icc (n - d + 2) (n + 1)).image g with himg
  have hsub : img ⊆ D := by
    intro x hx
    rw [himg, Finset.mem_image] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    exact hmemco s hs
  have hcardimg : img.card = d := by
    rw [himg, Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  have heqD : img = D :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcardimg, hDcard])
  have hiD : i ∈ D := by
    rw [hD, Finset.mem_filter]
    exact ⟨Finset.mem_univ i, hP⟩
  have hii : i ∈ img := by rw [heqD]; exact hiD
  rw [himg, Finset.mem_image] at hii
  obtain ⟨s, hs, hgs⟩ := hii
  have hQneq : (L i).2.1 ≠ 0 := by
    intro h0
    rcases hline i with h | h
    · rw [h0, neg_zero] at hP
      exact h hP
    · exact h h0
  have h1 : (L i).2.1 * (s : Real) = (L i).2.2 := by
    rw [← hgs]
    exact (hg s hs).2
  have hcast : ((a + b : Nat) : Real) = (a : Real) + (b : Real) := by
    push_cast
    ring
  have hmul : (L i).2.1 * (((a + b : Nat)) : Real) = (L i).2.1 * (a : Real) + (L i).2.1 * (b : Real) := by
    rw [hcast]
    ring
  have h2 : (L i).2.1 * ((a + b : Nat) : Real) = (L i).2.2 := by
    rw [hmul]
    rw [hP] at heq
    linarith
  have hrow : ((s : Real)) = (((a + b : Nat)) : Real) := mul_left_cancel₀ hQneq (by rw [h1, h2])
  have hsa : s = a + b := Nat.cast_injective hrow
  have hle : n - d + 2 ≤ s := (Finset.mem_Icc.mp hs).1
  omega
