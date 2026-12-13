import Mathlib

/-- A line is stored as `(P, Q, C)`, meaning `P*x - Q*y + C = 0`.  A line is sunny
when `P ≠ 0`, `Q ≠ 0` and `P ≠ -Q`; `P + Q ≠ 0` is the same condition. -/
theorem sunny_incidence {P Q C a1 b1 a2 b2 : Real} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPQ : P + Q ≠ 0) (h1 : P * a1 - Q * b1 + C = 0) (h2 : P * a2 - Q * b2 + C = 0) :
    (b1 = b2 → a1 = a2) ∧ (a1 = a2 → b1 = b2) ∧
      (a1 + b1 = a2 + b2 → a1 = a2 ∧ b1 = b2) := by
  have key : P * (a1 - a2) = Q * (b1 - b2) := by
    have : P * (a1 - a2) - Q * (b1 - b2) = 0 := by linarith
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro hb
    have hb' : b1 - b2 = 0 := by linarith
    rw [hb'] at key
    have hk : P * (a1 - a2) = 0 := by nlinarith [key]
    rcases mul_eq_zero.mp hk with h | h
    · exact absurd h hP
    · linarith
  · intro ha
    have ha' : a1 - a2 = 0 := by linarith
    rw [ha'] at key
    have hk : Q * (b1 - b2) = 0 := by nlinarith [key]
    rcases mul_eq_zero.mp hk with h | h
    · exact absurd h hQ
    · linarith
  · intro hd
    have hda : a1 - a2 = -(b1 - b2) := by linarith
    have hd0 : b1 - b2 = 0 := by
      have hmul : (b1 - b2) * (P + Q) = 0 := by
        rw [hda] at key
        nlinarith [key]
      rcases mul_eq_zero.mp hmul with h | h
      · exact h
      · exact absurd h hPQ
    have ha0 : a1 - a2 = 0 := by
      have h2' : b1 - b2 = 0 := hd0
      rw [h2'] at key
      have hk : P * (a1 - a2) = 0 := by nlinarith [key]
      rcases mul_eq_zero.mp hk with h | h
      · exact absurd h hP
      · exact h
    exact ⟨by linarith, by linarith⟩
