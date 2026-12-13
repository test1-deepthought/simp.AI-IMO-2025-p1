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

/-- The all-sunless cover: the vertical lines `x = 1, ..., x = n-1` and the
horizontal line `y = 1`, which covers the last column. -/
def zeroSunnyLines (n : Nat) : Fin n → Real × Real × Real :=
  fun i => if i.val = 0 then (0, 1, 1) else (1, 0, -((i.val : Real)))

theorem zero_sunny_cover (n : Nat) (hn : 3 ≤ n) : SunnyAdmissible n 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  refine ⟨zeroSunnyLines n, ?hnz, ?hdist, ?hcover, ?hsun⟩
  · intro i
    by_cases h0 : i.val = 0
    · simp [zeroSunnyLines, h0]
    · simp [zeroSunnyLines, h0]
  · intro i j hij hsame
    rcases hsame with ⟨t, ht, h1, h2, h3⟩
    by_cases hi : i.val = 0
    · have hii : i = i0 := Fin.ext hi
      subst i
      by_cases hj : j.val = 0
      · have hjj : j = i0 := Fin.ext hj
        subst j
        exact hij rfl
      · simp [zeroSunnyLines, hj, i0] at h1 h2
    · by_cases hj : j.val = 0
      · have hjj : j = i0 := Fin.ext hj
        subst j
        simp [zeroSunnyLines, hi, i0] at h1 h2
      · simp [zeroSunnyLines, hi, hj] at h1 h2 h3
        have ht1 : t = 1 := by linarith
        have hc : ((i.val : Real)) = ((j.val : Real)) := by
          rw [ht1] at h3
          linarith
        exact hij (Fin.ext (by exact_mod_cast hc))
  · intro a b ha hb hs
    by_cases han : a ≤ n - 1
    · let i : Fin n := ⟨a, by omega⟩
      have hi : i.val ≠ 0 := by
        simp [i]
        omega
      refine ⟨i, ?_⟩
      simp [zeroSunnyLines, hi, i]
    · refine ⟨i0, ?_⟩
      have hb1 : b = 1 := by omega
      subst hb1
      simp [zeroSunnyLines, i0]
  · refine ⟨(∅ : Finset (Fin n)), ?_, ?_, ?_⟩
    · simp
    · intro i hi
      simp at hi
    · intro i hi
      by_cases h0 : i.val = 0
      · simp [zeroSunnyLines, h0]
      · simp [zeroSunnyLines, h0]
