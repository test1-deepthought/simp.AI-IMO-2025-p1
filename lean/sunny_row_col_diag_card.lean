import Mathlib

/-- The staircase point set `T_n = {(a,b) : 1 ≤ a, 1 ≤ b, a + b ≤ n + 1}`. -/
def Tn (n : Nat) : Finset (Nat × Nat) :=
  ((Finset.Icc 1 n).product (Finset.Icc 1 n)).filter (fun p => p.1 + p.2 ≤ n + 1)

/-- The points of `T_n` lying on the line `P*x - Q*y + C = 0`. -/
noncomputable def linePts (n : Nat) (P Q C : Real) : Finset (Nat × Nat) :=
  (Tn n).filter (fun p => P * (p.1 : Real) - Q * (p.2 : Real) + C = 0)

/-- A line (stored as `(P, Q, C)` for `P*x - Q*y + C = 0`) with nonzero `P` meets each row
of `T_n` in at most one point. -/
theorem row_line_unique (n : Nat) (P Q C : Real) (hP : P ≠ 0) (b : Nat) :
    ∀ p ∈ (Tn n).filter (fun p => P * (p.1 : Real) - Q * (p.2 : Real) + C = 0 ∧ p.2 = b),
      ∀ q ∈ (Tn n).filter (fun p => P * (p.1 : Real) - Q * (p.2 : Real) + C = 0 ∧ p.2 = b),
      p = q := by
  intro p hp q hq
  simp only [Finset.mem_filter] at hp hq
  have hpe : P * (p.1 : Real) - Q * (p.2 : Real) + C = 0 := hp.2.1
  have hqe : P * (q.1 : Real) - Q * (q.2 : Real) + C = 0 := hq.2.1
  have hb2 : (p.2 : Real) = (q.2 : Real) := by rw [hp.2.2, hq.2.2]
  have hq2 : P * (q.1 : Real) - Q * (p.2 : Real) + C = 0 := by rw [hb2]; exact hqe
  have hpaR : (p.1 : Real) = (q.1 : Real) := by
    have key : P * ((p.1 : Real) - (q.1 : Real)) = 0 := by linarith
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h hP
    · linarith
  have hpbR : (p.2 : Real) = (q.2 : Real) := by rw [hp.2.2, hq.2.2]
  exact Prod.ext (Nat.cast_injective hpaR) (Nat.cast_injective hpbR)

/-- A line with nonzero `Q` meets each column of `T_n` in at most one point. -/
theorem col_line_unique (n : Nat) (P Q C : Real) (hQ : Q ≠ 0) (a : Nat) :
    ∀ p ∈ (Tn n).filter (fun p => P * (p.1 : Real) - Q * (p.2 : Real) + C = 0 ∧ p.1 = a),
      ∀ q ∈ (Tn n).filter (fun p => P * (p.1 : Real) - Q * (p.2 : Real) + C = 0 ∧ p.1 = a),
      p = q := by
  intro p hp q hq
  simp only [Finset.mem_filter] at hp hq
  have hpe : P * (p.1 : Real) - Q * (p.2 : Real) + C = 0 := hp.2.1
  have hqe : P * (q.1 : Real) - Q * (q.2 : Real) + C = 0 := hq.2.1
  have haR : (p.1 : Real) = (q.1 : Real) := by rw [hp.2.2, hq.2.2]
  have hq2 : P * (p.1 : Real) - Q * (q.2 : Real) + C = 0 := by rw [haR]; exact hqe
  have hpbR : (p.2 : Real) = (q.2 : Real) := by
    have key : Q * ((p.2 : Real) - (q.2 : Real)) = 0 := by linarith
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h hQ
    · linarith
  exact Prod.ext (Nat.cast_injective haR) (Nat.cast_injective hpbR)

/-- A sunny line meets each anti-diagonal `x + y = s` of `T_n` in at most one point. -/
theorem diag_line_unique (n : Nat) (P Q C : Real) (hP : P ≠ 0) (hPQ : P + Q ≠ 0) (s : Nat) :
    ∀ p ∈ (Tn n).filter (fun p => P * (p.1 : Real) - Q * (p.2 : Real) + C = 0 ∧ p.1 + p.2 = s),
      ∀ q ∈ (Tn n).filter (fun p => P * (p.1 : Real) - Q * (p.2 : Real) + C = 0 ∧ p.1 + p.2 = s),
      p = q := by
  intro p hp q hq
  simp only [Finset.mem_filter] at hp hq
  have hpe : P * (p.1 : Real) - Q * (p.2 : Real) + C = 0 := hp.2.1
  have hqe : P * (q.1 : Real) - Q * (q.2 : Real) + C = 0 := hq.2.1
  have hsum_nat : p.1 + p.2 = q.1 + q.2 := by rw [hp.2.2, hq.2.2]
  have hsum : (p.1 : Real) + (p.2 : Real) = (q.1 : Real) + (q.2 : Real) := by
    have hc : ((p.1 + p.2 : Nat) : Real) = ((q.1 + q.2 : Nat) : Real) := by rw [hsum_nat]
    push_cast at hc
    exact hc
  have key : P * ((p.1 : Real) - (q.1 : Real)) = Q * ((p.2 : Real) - (q.2 : Real)) := by
    linarith
  have hda : (p.1 : Real) - (q.1 : Real) = -((p.2 : Real) - (q.2 : Real)) := by linarith
  have hd0 : (p.2 : Real) - (q.2 : Real) = 0 := by
    rw [hda] at key
    have hmul : ((p.2 : Real) - (q.2 : Real)) * (P + Q) = 0 := by nlinarith [key]
    rcases mul_eq_zero.mp hmul with h | h
    · exact h
    · exact absurd h hPQ
  have ha0 : (p.1 : Real) - (q.1 : Real) = 0 := by
    have hk : P * ((p.1 : Real) - (q.1 : Real)) = 0 := by
      rw [hd0] at key
      nlinarith [key]
    rcases mul_eq_zero.mp hk with h | h
    · exact absurd h hP
    · exact h
  have hpaR : (p.1 : Real) = (q.1 : Real) := by linarith
  have hpbR : (p.2 : Real) = (q.2 : Real) := by linarith
  exact Prod.ext (Nat.cast_injective hpaR) (Nat.cast_injective hpbR)

theorem sunny_row_col_diag_card (n : Nat) (P Q C : Real) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPQ : P + Q ≠ 0) :
    (∀ b : Nat, ((linePts n P Q C).filter (fun p => p.2 = b)).card ≤ 1) ∧
    (∀ a : Nat, ((linePts n P Q C).filter (fun p => p.1 = a)).card ≤ 1) ∧
    (∀ s : Nat, ((linePts n P Q C).filter (fun p => p.1 + p.2 = s)).card ≤ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b
    rw [linePts, Finset.filter_filter]
    exact Finset.card_le_one.2 (row_line_unique n P Q C hP b)
  · intro a
    rw [linePts, Finset.filter_filter]
    exact Finset.card_le_one.2 (col_line_unique n P Q C hQ a)
  · intro s
    rw [linePts, Finset.filter_filter]
    exact Finset.card_le_one.2 (diag_line_unique n P Q C hP hPQ s)
