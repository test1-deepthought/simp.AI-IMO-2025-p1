import Mathlib

def SunnyAdmissible (n k : Nat) : Prop :=
  ∃ L : Fin n → Real × Real × Real,
    (∀ i : Fin n, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0) ∧
    (∀ i j : Fin n, i ≠ j → ¬ ∃ t : Real, t ≠ 0 ∧
      (L j).1 = t * (L i).1 ∧ (L j).2.1 = t * (L i).2.1 ∧
      (L j).2.2 = t * (L i).2.2) ∧
    (∀ a b : Nat, 0 < a → 0 < b → a + b ≤ n + 1 →
      ∃ i : Fin n, (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0) ∧
    (∃ S : Finset (Fin n), S.card = k ∧
      (∀ i ∈ S, (L i).1 ≠ 0 ∧ (L i).2.1 ≠ 0 ∧ (L i).1 ≠ -((L i).2.1)) ∧
      (∀ i : Fin n, i ∉ S → ¬ ((L i).1 ≠ 0 ∧ (L i).2.1 ≠ 0 ∧ (L i).1 ≠ -((L i).2.1))))

/-- Candidate one-sunny cover: `y = x` and the diagonals `x + y = 3, ..., x + y = n+1`. -/
def oneSunnyLines (n : Nat) : Fin n → Real × Real × Real :=
  fun i => if i.val = 0 then (1, 1, 0) else (1, -1, -((i.val : Real) + 2))

theorem saturated_axis_cover (n : Nat) (hn : 3 ≤ n) : SunnyAdmissible n 1 := by
  let i0 : Fin n := ⟨0, by omega⟩
  refine ⟨oneSunnyLines n, ?hnz, ?hdist, ?hcover, ?hsun⟩
  · intro i
    by_cases hi : i.val = 0
    · simp [oneSunnyLines, hi]
    · simp [oneSunnyLines, hi]
  · intro i j hij hsame
    rcases hsame with ⟨t, ht, h1, h2, h3⟩
    by_cases hi : i.val = 0
    · have hi0 : i = i0 := Fin.ext hi
      subst i
      by_cases hj : j.val = 0
      · have hj0 : j = i0 := Fin.ext hj
        subst j
        exact hij rfl
      · simp [oneSunnyLines, hj, i0] at h1 h2
        nlinarith
    · by_cases hj : j.val = 0
      · have hj0 : j = i0 := Fin.ext hj
        subst j
        simp [oneSunnyLines, hi, i0] at h1 h2
        nlinarith
      · simp [oneSunnyLines, hi, hj] at h1 h3
        have ht1 : t = 1 := by linarith
        have hc : ((j.val : Real) + 2) = ((i.val : Real) + 2) := by
          rw [ht1] at h3
          linarith
        have hv : i.val = j.val := by
          exact_mod_cast (by linarith : (i.val : Real) = (j.val : Real))
        exact hij (Fin.ext hv)
  · intro a b ha hb hs
    by_cases hab : a = b
    · refine ⟨i0, ?_⟩
      subst b
      simp [oneSunnyLines, i0]
    · let i : Fin n := ⟨a + b - 2, by omega⟩
      have hi : i.val ≠ 0 := by
        simp [i]
        omega
      refine ⟨i, ?_⟩
      simp [oneSunnyLines, hi, i]
      have h2 : 2 ≤ a + b := by omega
      have hcast : ((a + b - 2 : Nat) : Real) = (a : Real) + (b : Real) - 2 := by
        rw [Nat.cast_sub h2]
        push_cast
        ring
      rw [hcast]
      ring
  · refine ⟨{i0}, ?_, ?_, ?_⟩
    · simp
    · intro i hi
      simp at hi
      subst i
      norm_num [oneSunnyLines, i0]
    · intro i hi
      simp at hi
      have hne : i.val ≠ 0 := by
        intro h
        exact hi (Fin.ext h)
      simp [oneSunnyLines, hne]
