-- horiz_row_le: horizontal lines occupy exactly the rows 1..h.
theorem horiz_row_le (n h : Nat) (L : Fin n → Real × Real × Real)
    (hn : 0 < n)
    (hline : ∀ i : Fin n, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
    (hHcard : (Finset.univ.filter (fun i : Fin n => (L i).1 = 0)).card = h)
    (hrowforced : ∀ b : Nat, 0 < b → b ≤ h → ∃ i : Fin n, (L i).1 = 0 ∧ (L i).2.1 * (b : Real) = (L i).2.2)
    (a b : Nat) (i : Fin n) (hb : 0 < b)
    (hP : (L i).1 = 0)
    (heq : (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0) :
    b ≤ h := by
  classical
  set H : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (L i).1 = 0) with hH
  have hex : ∀ r : Nat, ∃ j : Fin n,
      (r ∈ Finset.Icc 1 h → ((L j).1 = 0 ∧ (L j).2.1 * (r : Real) = (L j).2.2)) := by
    intro r
    by_cases hr : r ∈ Finset.Icc 1 h
    · have h1 : 0 < r := by rw [Finset.mem_Icc] at hr; omega
      have h2 : r ≤ h := (Finset.mem_Icc.mp hr).2
      obtain ⟨j, hj⟩ := hrowforced r h1 h2
      exact ⟨j, fun _ => hj⟩
    · exact ⟨⟨0, hn⟩, fun h' => absurd h' hr⟩
  let g : Nat → Fin n := fun r => Classical.choose (hex r)
  have hg : ∀ r, r ∈ Finset.Icc 1 h → ((L (g r)).1 = 0 ∧ (L (g r)).2.1 * (r : Real) = (L (g r)).2.2) :=
    fun r hr => Classical.choose_spec (hex r) hr
  have hmemco : ∀ r ∈ Finset.Icc 1 h, g r ∈ H := by
    intro r hr
    rw [hH, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (hg r hr).1⟩
  have hmem : Set.MapsTo g (↑(Finset.Icc 1 h) : Set Nat) (↑H : Set (Fin n)) :=
    fun r hr => hmemco r hr
  have hinj : Set.InjOn g (↑(Finset.Icc 1 h) : Set Nat) := by
    intro r hr r' hr' he
    have hQ : (L (g r)).2.1 ≠ 0 := by
      rcases hline (g r) with h | h
      · exact absurd (hg r hr).1 h
      · exact h
    have h1 := (hg r hr).2
    have h2 := (hg r' hr').2
    rw [← he] at h2
    have hrow : ((r : Real)) = ((r' : Real)) := mul_left_cancel₀ hQ (by rw [h1, h2])
    exact Nat.cast_injective hrow
  set img : Finset (Fin n) := (Finset.Icc 1 h).image g with himg
  have hsub : img ⊆ H := by
    intro x hx
    rw [himg, Finset.mem_image] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    exact hmemco r hr
  have hcardimg : img.card = h := by
    rw [himg, Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  have heqH : img = H :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcardimg, hHcard])
  have hiH : i ∈ H := by
    rw [hH, Finset.mem_filter]
    exact ⟨Finset.mem_univ i, hP⟩
  have hii : i ∈ img := by rw [heqH]; exact hiH
  rw [himg, Finset.mem_image] at hii
  obtain ⟨r, hr, hgr⟩ := hii
  have h1 : (L i).2.1 * (r : Real) = (L i).2.2 := by
    rw [← hgr]
    exact (hg r hr).2
  have h2 : (L i).2.1 * (b : Real) = (L i).2.2 := by
    rw [hP] at heq
    linarith
  have hQ : (L i).2.1 ≠ 0 := by
    rcases hline i with h | h
    · exact absurd hP h
    · exact h
  have hrow : ((r : Real)) = ((b : Real)) := mul_left_cancel₀ hQ (by rw [h1, h2])
  have hrb : r = b := Nat.cast_injective hrow
  have hle : r ≤ h := (Finset.mem_Icc.mp hr).2
  omega
