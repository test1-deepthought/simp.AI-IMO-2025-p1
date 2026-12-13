import Mathlib

set_option linter.unusedVariables false

/-- Row capacity with uniqueness required only for non-horizontal lines:
if no horizontal line covers row `b`, then the `n + 1 - b` points of that row
inject into the `n - h` lines with `P ≠ 0`. -/
theorem capacity_rows (n h : Nat) (L : Fin n → Real × Real × Real)
    (hline : ∀ i : Fin n, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
    (hcard : (Finset.univ.filter (fun i : Fin n => (L i).1 = 0)).card = h)
    (b : Nat)
    (hnot : ∀ i : Fin n, (L i).1 = 0 → (L i).2.1 * (b : Real) ≠ (L i).2.2)
    (hcov : ∀ a : Nat, 0 < a → a + b ≤ n + 1 →
      ∃ i : Fin n, (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0) :
    n + 1 - b ≤ n - h := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      obtain ⟨i, -⟩ := hcov 1 (by norm_num) (by norm_num)
      have := i.isLt
      omega
    · omega
  set A : Finset Nat := Finset.Icc 1 (n + 1 - b) with hA
  have hAcard : A.card = n + 1 - b := by
    rw [hA, Nat.card_Icc]
    omega
  set F : Finset (Fin n) := Finset.univ.filter (fun i => (L i).1 ≠ 0) with hF
  have hFcard : F.card = n - h := by
    have hFH : F = (Finset.univ : Finset (Fin n)) \
        (Finset.univ.filter (fun i : Fin n => (L i).1 = 0)) := by
      ext i
      simp [hF]
    rw [hFH, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, hcard]
  have hex : ∀ a : Nat, ∃ j : Fin n,
      (a ∈ A → ((L j).1 ≠ 0 ∧
        (L j).1 * (a : Real) - (L j).2.1 * (b : Real) + (L j).2.2 = 0)) := by
    intro a
    by_cases ha : a ∈ A
    · have h1 : 0 < a := by
        rw [hA, Finset.mem_Icc] at ha
        omega
      have h2 : a + b ≤ n + 1 := by
        rw [hA, Finset.mem_Icc] at ha
        omega
      obtain ⟨i, hi⟩ := hcov a h1 h2
      have hP : (L i).1 ≠ 0 := by
        intro h0
        apply hnot i h0
        rw [h0] at hi
        linarith
      exact ⟨i, fun _ => ⟨hP, hi⟩⟩
    · exact ⟨⟨0, hn⟩, fun h' => absurd h' ha⟩
  let g : Nat → Fin n := fun a => Classical.choose (hex a)
  have hg : ∀ a, a ∈ A → ((L (g a)).1 ≠ 0 ∧
      (L (g a)).1 * (a : Real) - (L (g a)).2.1 * (b : Real) + (L (g a)).2.2 = 0) :=
    fun a ha => Classical.choose_spec (hex a) ha
  have hmem : ∀ a ∈ A, g a ∈ F := by
    intro a ha
    rw [hF, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (hg a ha).1⟩
  have hinj : Set.InjOn g (↑A : Set Nat) := by
    intro a ha a' ha' he
    have h2 := (hg a' ha').2
    rw [← he] at h2
    have h1 := (hg a ha).2
    have hP := (hg a ha).1
    have hkey : (L (g a)).1 * (a : Real) = (L (g a)).1 * (a' : Real) := by linarith
    exact Nat.cast_injective (mul_left_cancel₀ hP hkey)
  have hle := Finset.card_le_card_of_injOn (f := g) hmem hinj
  rw [hAcard, hFcard] at hle
  exact hle
