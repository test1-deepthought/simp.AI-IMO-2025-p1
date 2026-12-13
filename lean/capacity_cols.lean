import Mathlib

set_option linter.unusedVariables false

/-- Column capacity with uniqueness required only for non-vertical lines:
if no vertical line covers column `a`, then the `n + 1 - a` points of that column
inject into the `n - v` lines with `Q ≠ 0`. -/
theorem capacity_cols (n v : Nat) (L : Fin n → Real × Real × Real)
    (hline : ∀ i : Fin n, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
    (hcard : (Finset.univ.filter (fun i : Fin n => (L i).2.1 = 0)).card = v)
    (a : Nat)
    (hnot : ∀ i : Fin n, (L i).2.1 = 0 → (L i).1 * (a : Real) ≠ -((L i).2.2))
    (hcov : ∀ b : Nat, 0 < b → a + b ≤ n + 1 →
      ∃ i : Fin n, (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0) :
    n + 1 - a ≤ n - v := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      obtain ⟨i, -⟩ := hcov 1 (by norm_num) (by norm_num)
      have := i.isLt
      omega
    · omega
  set A : Finset Nat := Finset.Icc 1 (n + 1 - a) with hA
  have hAcard : A.card = n + 1 - a := by
    rw [hA, Nat.card_Icc]
    omega
  set F : Finset (Fin n) := Finset.univ.filter (fun i => (L i).2.1 ≠ 0) with hF
  have hFcard : F.card = n - v := by
    have hFH : F = (Finset.univ : Finset (Fin n)) \
        (Finset.univ.filter (fun i : Fin n => (L i).2.1 = 0)) := by
      ext i
      simp [hF]
    rw [hFH, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, hcard]
  have hex : ∀ b : Nat, ∃ j : Fin n,
      (b ∈ A → ((L j).2.1 ≠ 0 ∧
        (L j).1 * (a : Real) - (L j).2.1 * (b : Real) + (L j).2.2 = 0)) := by
    intro b
    by_cases hb : b ∈ A
    · have h1 : 0 < b := by
        rw [hA, Finset.mem_Icc] at hb
        omega
      have h2 : a + b ≤ n + 1 := by
        rw [hA, Finset.mem_Icc] at hb
        omega
      obtain ⟨i, hi⟩ := hcov b h1 h2
      have hQ : (L i).2.1 ≠ 0 := by
        intro h0
        apply hnot i h0
        rw [h0] at hi
        linarith
      exact ⟨i, fun _ => ⟨hQ, hi⟩⟩
    · exact ⟨⟨0, hn⟩, fun h' => absurd h' hb⟩
  let g : Nat → Fin n := fun b => Classical.choose (hex b)
  have hg : ∀ b, b ∈ A → ((L (g b)).2.1 ≠ 0 ∧
      (L (g b)).1 * (a : Real) - (L (g b)).2.1 * (b : Real) + (L (g b)).2.2 = 0) :=
    fun b hb => Classical.choose_spec (hex b) hb
  have hmem : ∀ b ∈ A, g b ∈ F := by
    intro b hb
    rw [hF, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (hg b hb).1⟩
  have hinj : Set.InjOn g (↑A : Set Nat) := by
    intro b hb b' hb' he
    have h2 := (hg b' hb').2
    rw [← he] at h2
    have h1 := (hg b hb).2
    have hQ := (hg b hb).1
    have hkey : (L (g b)).2.1 * (b : Real) = (L (g b)).2.1 * (b' : Real) := by linarith
    exact Nat.cast_injective (mul_left_cancel₀ hQ hkey)
  have hle := Finset.card_le_card_of_injOn (f := g) hmem hinj
  rw [hAcard, hFcard] at hle
  exact hle
