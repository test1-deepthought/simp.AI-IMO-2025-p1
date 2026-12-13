import Mathlib

/-- A sunny line meets each horizontal row of the staircase in at most one point:
the two equations `P*1 - Q*b + C = 0` and `P*2 - Q*b + C = 0` force `P = 0`. -/
theorem sunny_horizontal_axis (P Q C : Real) (hP : P ≠ 0) (hQ : Q ≠ 0) (hPQ : P + Q ≠ 0) (b : Nat) (hb : 0 < b) :
    ¬ (P * (1 : Real) - Q * (b : Real) + C = 0 ∧ P * (2 : Real) - Q * (b : Real) + C = 0) := by
  rintro ⟨h1, h2⟩
  have hP0 : P = 0 := by linarith
  exact hP hP0
