import Mathlib

set_option linter.unusedVariables false

/-- Anti-diagonal capacity: if the level `a + b = s` is not one of the lines with
`P = -Q`, then its `s - 1` points inject into the `n - d` lines with `P ≠ -Q`. -/
theorem capacity_diags (n d : Nat) (L : Fin n → Real × Real × Real)
    (hline : ∀ i : Fin n, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
    (hcard : (Finset.univ.filter (fun i : Fin n => (L i).1 = -((L i).2.1))).card = d)
    (s : Nat) (hs : 2 ≤ s) (hs2 : s ≤ n + 1)
    (hnot : ∀ i : Fin n, (L i).1 = -((L i).2.1) → (L i).2.1 * (s : Real) ≠ (L i).2.2)
    (hcov : ∀ a : Nat, 0 < a → a ≤ s - 1 →
      ∃ i : Fin n, (L i).1 * (a : Real) - (L i).2.1 * (((s - a) : Nat) : Real) + (L i).2.2 = 0) :
    s - 1 ≤ n - d := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    omega
  set A : Finset Nat := Finset.Icc 1 (s - 1) with hA
  have hAcard : A.card = s - 1 := by
    rw [hA, Nat.card_Icc]
    omega
  set F : Finset (Fin n) := Finset.univ.filter (fun i => (L i).1 ≠ -((L i).2.1)) with hF
  have hFcard : F.card = n - d := by
    have hFH : F = (Finset.univ : Finset (Fin n)) \
        (Finset.univ.filter (fun i : Fin n => (L i).1 = -((L i).2.1))) := by
      ext i
      simp [hF]
    rw [hFH, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, hcard]
  have hex : ∀ a : Nat, ∃ j : Fin n,
      (a ∈ A → ((L j).1 ≠ -((L j).2.1) ∧
        (L j).1 * (a : Real) - (L j).2.1 * (((s - a) : Nat) : Real) + (L j).2.2 = 0)) := by
    intro a
    by_cases ha : a ∈ A
    · have h1 : 0 < a := by
        rw [hA, Finset.mem_Icc] at ha
        omega
      have h2 : a ≤ s - 1 := by
        rw [hA, Finset.mem_Icc] at ha
        omega
      obtain ⟨i, hi⟩ := hcov a h1 h2
      have hPQ : (L i).1 ≠ -((L i).2.1) := by
        intro h0
        apply hnot i h0
        have hcast : (((s - a) : Nat) : Real) = (s : Real) - (a : Real) := by
          rw [Nat.cast_sub (by omega)]
        rw [h0, hcast] at hi
        linarith
      exact ⟨i, fun _ => ⟨hPQ, hi⟩⟩
    · exact ⟨⟨0, hn⟩, fun h' => absurd h' ha⟩
  let g : Nat → Fin n := fun a => Classical.choose (hex a)
  have hg : ∀ a, a ∈ A → ((L (g a)).1 ≠ -((L (g a)).2.1) ∧
      (L (g a)).1 * (a : Real) - (L (g a)).2.1 * (((s - a) : Nat) : Real) + (L (g a)).2.2 = 0) :=
    fun a ha => Classical.choose_spec (hex a) ha
  have hmem : ∀ a ∈ A, g a ∈ F := by
    intro a ha
    rw [hF, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (hg a ha).1⟩
  -- normalised form of the incidence equation for a line and a point of level `s`
  have hnorm : ∀ (a : Nat), a ∈ A → a ≤ s →
      ((L (g a)).1 + (L (g a)).2.1) * (a : Real)
        = (L (g a)).2.1 * (s : Real) - (L (g a)).2.2 := by
    intro a ha has
    have h1 := (hg a ha).2
    have hc1 : (((s - a) : Nat) : Real) = (s : Real) - (a : Real) := by
      rw [Nat.cast_sub has]
    rw [hc1] at h1
    ring_nf at h1 ⊢
    linarith
  have hinj : Set.InjOn g (↑A : Set Nat) := by
    intro a ha a' ha' he
    have haA : a ∈ A := ha
    have ha'A : a' ∈ A := ha'
    rw [hA, Finset.mem_Icc] at haA ha'A
    have h1 := hnorm a ha (by omega)
    have h2 := hnorm a' ha' (by omega)
    rw [← he] at h2
    have hPQ := (hg a ha).1
    have hsum : (L (g a)).1 + (L (g a)).2.1 ≠ 0 := by
      intro h0
      exact hPQ (by linarith)
    have h0 : ((L (g a)).1 + (L (g a)).2.1) * (a : Real)
        - ((L (g a)).1 + (L (g a)).2.1) * (a' : Real) = 0 := by linarith
    have hmul : ((L (g a)).1 + (L (g a)).2.1) * ((a : Real) - (a' : Real)) = 0 := by
      rw [mul_sub]
      linarith
    have hAA : (a : Real) = (a' : Real) := by
      rcases mul_eq_zero.mp hmul with h | h
      · exact absurd h hsum
      · linarith
    exact Nat.cast_injective hAA
  have hle := Finset.card_le_card_of_injOn (f := g) hmem hinj
  rw [hAcard, hFcard] at hle
  exact hle
