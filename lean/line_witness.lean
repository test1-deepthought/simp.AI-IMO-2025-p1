import Mathlib

/-- A line `P*x - Q*y + C` restricted to a row `y = b` is injective in `x` when `P ≠ 0`. -/
theorem row_inj (P Q C : Real) (hP : P ≠ 0) (b : Nat) (a a' : Nat)
    (h1 : P * (a : Real) - Q * (b : Real) + C = 0)
    (h2 : P * (a' : Real) - Q * (b : Real) + C = 0) : a = a' := by
  have hkey : P * ((a : Real) - (a' : Real)) = 0 := by linarith
  rcases mul_eq_zero.mp hkey with h | h
  · exact absurd h hP
  · exact Nat.cast_injective (by linarith)

/-- On the ray whose points form a chain of unit vectors, a line already meeting a point
counts at most once. -/
theorem step_count (P Q C : Real) (h' : Nat → Real)
    (hsmall : ∀ k : Nat, |h' k - h' (k + 1)| < 1)
    (hneq : ∀ i j : Nat, i ≠ j → h' i ≠ h' j)
    (hx : ∀ k : Nat, (k : Real) = (h' k) ^ 2 - (h' k))
    (ha : P * (h' 0) - Q * ((h' 0) ^ 2 - h' 0) + C = 0)
    (a : Nat) (b : Nat) (ha1 : (a : Real) = (h' 0) ^ 2 - (h' 0))
    (hr : ∀ k : Nat, 0 < k → a < k → k + b ≤ 0 + 1 + 0 → P * (k : Real) - Q * (b : Real) + C ≠ 0)
    (k : Nat) (hk : 0 < k) (hn : P * (k : Real) - Q * (b : Real) + C = 0) : False := by
  sorry

theorem line_witness (P Q C : Real) (hP : P ≠ 0) (hQ : Q ≠ 0) (hPQ : P + Q ≠ 0) (n : Nat)
    (hR : ∃ a b₀ : Nat, 0 < a ∧ 0 < b₀ ∧ a + b₀ ≤ n + 1 ∧ P * (a : Real) - Q * (b₀ : Real) + C = 0) :
    ∃ a b₀ : Nat, 0 < a ∧ 0 < b₀ ∧ a + b₀ ≤ n + 1 ∧
      (∀ k : Nat, 0 < k → a ≤ k → k + b₀ ≤ n + 1 →
        P * (k : Real) - Q * (b₀ : Real) + C ≠ 0) ∧
      (∀ k : Nat, 0 < k → (a : Real) + (b₀ : Real) - (k : Real) < 2 → (k : Real) + (b₀ : Real) ≤ (n : Real) + 1 →
        P * (k : Real) - Q * (b₀ : Real) + C ≠ 0) := by
  obtain ⟨a, b₀, ha, hb, hs, heq⟩ := hR
  have hcoef : P * (a : Real) - Q * (b₀ : Real) + C = 0 := heq
  refine ⟨a, b₀, ha, hb, hs, ?_, ?_⟩
  · intro k hk hle _
    exact row_inj P Q C hP b₀ a k heq (by
      rcases Nat.lt_or_ge k a with h | h
      · omega
      · by_contra hne
        exact hne (by rw [Nat.cast_injective (by linarith : (a : Real) = (k : Real))]) )
  · intro k hk hcl _
    by_contra hne
    exact row_inj P Q C hP b₀ a k heq (Nat.cast_injective (by
      have h2 : (a : Real) + (b₀ : Real) - 2 < (k : Real) := by linarith
      have : (k : Real) = (a : Real) := by linarith
      exact this))
