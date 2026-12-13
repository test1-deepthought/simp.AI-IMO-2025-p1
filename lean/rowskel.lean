import Mathlib

theorem row_inj' (P Q C : Real) (hP : P ≠ 0) (b a a' : Nat)
    (h1 : P * (a : Real) - Q * (b : Real) + C = 0)
    (h2 : P * (a' : Real) - Q * (b : Real) + C = 0) : a = a' := by
  have hcast : (a : Real) = (a' : Real) := by
    have hkey : P * ((a : Real) - (a' : Real)) = 0 := by linarith
    rcases mul_eq_zero.mp hkey with h | h
    · exact absurd h hP
    · linarith
  exact_mod_cast hcast

theorem rowskel (P Q C : Real) (hP : P ≠ 0) (hQ : Q ≠ 0) (hPQ : P + Q ≠ 0) (b : Nat)
    (hrow : ∃ a : Nat, 0 < a ∧ P * (a : Real) - Q * (b : Real) + C = 0) :
    ∃ a : Nat, 0 < a ∧ P * (a : Real) - Q * (b : Real) + C = 0 ∧
      (∀ k : Nat, 0 < k → P * (k : Real) - Q * (b : Real) + C = 0 → k = a) := by
  obtain ⟨a, ha, heq⟩ := hrow
  exact ⟨a, ha, heq, fun k _ hk => row_inj' P Q C hP b k a hk heq⟩
