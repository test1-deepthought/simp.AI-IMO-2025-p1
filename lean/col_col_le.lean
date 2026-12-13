-- col_col_le: vertical lines occupy exactly the columns 1..v.
theorem col_col_le (n v : Nat) (L : Fin n → Real × Real × Real)
    (hn : 0 < n)
    (hline : ∀ i : Fin n, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
    (hVcard : (Finset.univ.filter (fun i : Fin n => (L i).2.1 = 0)).card = v)
    (hcolforced : ∀ a : Nat, 0 < a → a ≤ v → ∃ i : Fin n, (L i).2.1 = 0 ∧ (L i).1 * (a : Real) = -((L i).2.2))
    (a b : Nat) (i : Fin n) (ha : 0 < a)
    (hQ : (L i).2.1 = 0)
    (heq : (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0) :
    a ≤ v := by
  classical
  set V : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (L i).2.1 = 0) with hV
  have hex : ∀ r : Nat, ∃ j : Fin n,
      (r ∈ Finset.Icc 1 v → ((L j).2.1 = 0 ∧ (L j).1 * (r : Real) = -((L j).2.2))) := by
    intro r
    by_cases hr : r ∈ Finset.Icc 1 v
    · have h1 : 0 < r := by rw [Finset.mem_Icc] at hr; omega
      have h2 : r ≤ v := (Finset.mem_Icc.mp hr).2
      obtain ⟨j, hj⟩ := hcolforced r h1 h2
      exact ⟨j, fun _ => hj⟩
    · exact ⟨⟨0, hn⟩, fun h' => absurd h' hr⟩
  let g : Nat → Fin n := fun r => Classical.choose (hex r)
  have hg : ∀ r, r ∈ Finset.Icc 1 v → ((L (g r)).2.1 = 0 ∧ (L (g r)).1 * (r : Real) = -((L (g r)).2.2)) :=
    fun r hr => Classical.choose_spec (hex r) hr
  have hmemco : ∀ r ∈ Finset.Icc 1 v, g r ∈ V := by
    intro r hr
    rw [hV, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (hg r hr).1⟩
  have hinj : Set.InjOn g (↑(Finset.Icc 1 v) : Set Nat) := by
    intro r hr r' hr' he
    have hP : (L (g r)).1 ≠ 0 := by
      rcases hline (g r) with h | h
      · exact h
      · exact absurd (hg r hr).1 h
    have h1 := (hg r hr).2
    have h2 := (hg r' hr').2
    rw [← he] at h2
    have hrow : ((r : Real)) = ((r' : Real)) := mul_left_cancel₀ hP (by rw [h1, h2])
    exact Nat.cast_injective hrow
  set img : Finset (Fin n) := (Finset.Icc 1 v).image g with himg
  have hsub : img ⊆ V := by
    intro x hx
    rw [himg, Finset.mem_image] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    exact hmemco r hr
  have hcardimg : img.card = v := by
    rw [himg, Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  have heqV : img = V :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcardimg, hVcard])
  have hiV : i ∈ V := by
    rw [hV, Finset.mem_filter]
    exact ⟨Finset.mem_univ i, hQ⟩
  have hii : i ∈ img := by rw [heqV]; exact hiV
  rw [himg, Finset.mem_image] at hii
  obtain ⟨r, hr, hgr⟩ := hii
  have h1 : (L i).1 * (r : Real) = -((L i).2.2) := by
    rw [← hgr]
    exact (hg r hr).2
  have h2 : (L i).1 * (a : Real) = -((L i).2.2) := by
    rw [hQ] at heq
    linarith
  have hP : (L i).1 ≠ 0 := by
    rcases hline i with h | h
    · exact h
    · exact absurd hQ h
  have hrow : ((r : Real)) = ((a : Real)) := mul_left_cancel₀ hP (by rw [h1, h2])
  have hra : r = a := Nat.cast_injective hrow
  have hle : r ≤ v := (Finset.mem_Icc.mp hr).2
  omega
