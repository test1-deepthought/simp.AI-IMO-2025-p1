import Mathlib

/-- A line `P*x - Q*y + C` restricted to a row `y = b` is injective in `x` when `P ≠ 0`. -/
theorem row_inj (P Q C : Real) (hP : P ≠ 0) (b a a' : Nat)
    (h1 : P * (a : Real) - Q * (b : Real) + C = 0)
    (h2 : P * (a' : Real) - Q * (b : Real) + C = 0) : a = a' := by
  have hcast : (a : Real) = (a' : Real) := by
    have hkey : P * ((a : Real) - (a' : Real)) = 0 := by linarith
    rcases mul_eq_zero.mp hkey with h | h
    · exact absurd h hP
    · linarith
  exact_mod_cast hcast

theorem row_single (P Q C : Real) (hP : P ≠ 0) (n : Nat) (b₀ : Nat)
    (hR : ∃ a : Nat, 0 < a ∧ 0 < b₀ ∧ a + b₀ ≤ n + 1 ∧ P * (a : Real) - Q * (b₀ : Real) + C = 0) :
    ∃ a : Nat, 0 < a ∧ a + b₀ ≤ n + 1 ∧ P * (a : Real) - Q * (b₀ : Real) + C = 0 ∧
      (∀ k : Nat, 0 < k → k + b₀ ≤ n + 1 → P * (k : Real) - Q * (b₀ : Real) + C = 0 → k = a) := by
  obtain ⟨a, ha, -, hs, heq⟩ := hR
  exact ⟨a, ha, hs, heq, fun k _ _ hk => row_inj P Q C hP b₀ k a hk heq⟩
