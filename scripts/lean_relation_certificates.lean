-- Lean-certified assembly relations for the IMO 2025 P1 proof graph.
-- Appended after lean/main.lean so each certificate can refer to the assembled
-- declarations. These are proof-composition relations, not new proof credit.
theorem relation_covers_imply_sunny_sufficient
    (h0 : ∀ n : Nat, 3 ≤ n → SunnyAdmissible n 0)
    (h1 : ∀ n : Nat, 3 ≤ n → SunnyAdmissible n 1)
    (h3 : ∀ n : Nat, 3 ≤ n → SunnyAdmissible n 3) :
    ∀ (n k : Nat), 3 ≤ n → (k = 0 ∨ k = 1 ∨ k = 3) → SunnyAdmissible n k := by
  intro n k hn hk
  rcases hk with rfl | rfl | rfl
  · exact h0 n hn
  · exact h1 n hn
  · exact h3 n hn

theorem relation_parts_imply_sunny_classification
    (hforward : ∀ (n k : Nat) (hn : 3 ≤ n) (L : Fin n → Real × Real × Real)
      (hline : ∀ i : Fin n, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
      (hcov : ∀ (a b : Nat), 0 < a → 0 < b → a + b ≤ n + 1 →
        ∃ i : Fin n, (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0)
      (S : Finset (Fin n)) (hcard : S.card = k)
      (hsunny : ∀ i ∈ S, (L i).1 ≠ 0 ∧ (L i).2.1 ≠ 0 ∧ (L i).1 ≠ -((L i).2.1))
      (hout : ∀ i : Fin n, i ∉ S →
        ¬ ((L i).1 ≠ 0 ∧ (L i).2.1 ≠ 0 ∧ (L i).1 ≠ -((L i).2.1))), k ≤ 3)
    (htwo : ∀ (n : Nat) (hn : 3 ≤ n) (L : Fin n → Real × Real × Real)
      (hline : ∀ i : Fin n, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
      (hcov : ∀ (a b : Nat), 0 < a → 0 < b → a + b ≤ n + 1 →
        ∃ i : Fin n, (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0)
      (S : Finset (Fin n)) (hcard : S.card = 2)
      (hsunny : ∀ i ∈ S, (L i).1 ≠ 0 ∧ (L i).2.1 ≠ 0 ∧ (L i).1 ≠ -((L i).2.1))
      (hout : ∀ i : Fin n, i ∉ S →
        ¬ ((L i).1 ≠ 0 ∧ (L i).2.1 ≠ 0 ∧ (L i).1 ≠ -((L i).2.1))), False)
    (hsuff : ∀ (n k : Nat), 3 ≤ n → (k = 0 ∨ k = 1 ∨ k = 3) → SunnyAdmissible n k) :
    ∀ (n k : Nat), 3 ≤ n → (SunnyAdmissible n k ↔ k = 0 ∨ k = 1 ∨ k = 3) := by
  intro n k hn
  constructor
  · intro hcover
    rcases hcover with ⟨L, hline, hdisj, hcov, S, hcard, hsunny, hout⟩
    have hle : k ≤ 3 := hforward n k hn L hline hcov S hcard hsunny hout
    by_cases hk2 : k = 2
    · subst hk2
      exact (htwo n hn L hline hcov S hcard hsunny hout).elim
    · omega
  · intro hk
    exact hsuff n k hn hk
