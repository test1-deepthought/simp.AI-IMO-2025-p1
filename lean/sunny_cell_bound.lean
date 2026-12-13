import Mathlib

theorem cell_span_arith (m M : Nat) (di dj dl : Int) (hrel : dl = di + dj)
    (hi : (m : Int) - 1 ≤ di)
    (hj : (m : Int) - 1 ≤ dj ∨ dj ≤ -((m : Int) - 1))
    (hl : (m : Int) - 1 ≤ dl ∨ dl ≤ -((m : Int) - 1))
    (bdi : di ≤ (M : Int))
    (bdj : -((M : Int)) ≤ dj ∧ dj ≤ (M : Int))
    (bdl : -((M : Int)) ≤ dl ∧ dl ≤ (M : Int)) :
    2 * (m - 1) ≤ M := by
  omega

/-- A sunny line meets the residual triangle `i + j ≤ k - 1` in at most `(k+1)/2` cells. -/
theorem sunny_cell_bound (k : Nat) (hk : 1 ≤ k) (P Q C : Real) (hP : P ≠ 0) (hQ : Q ≠ 0) (hPQ : P + Q ≠ 0)
    (Cset : Finset (Nat × Nat))
    (hR : ∀ c ∈ Cset, c.1 + c.2 ≤ k - 1)
    (heq : ∀ c ∈ Cset, P * (c.1 : Real) - Q * (c.2 : Real) + C = 0) :
    2 * Cset.card ≤ k + 1 := by
  classical
  have u_i : ∀ c1 ∈ Cset, ∀ c2 ∈ Cset, c1.1 = c2.1 → c1 = c2 := by
    intro c1 h1 c2 h2 hi
    have e1 : P * (c1.1 : Real) - Q * (c1.2 : Real) + C = 0 := heq c1 h1
    have e2 : P * (c2.1 : Real) - Q * (c2.2 : Real) + C = 0 := heq c2 h2
    have hcast : (c1.1 : Real) = (c2.1 : Real) := by rw [hi]
    have hQ2 : Q * (c1.2 : Real) = Q * (c2.2 : Real) := by rw [hcast] at e1; linarith
    have hR2 : (c1.2 : Real) = (c2.2 : Real) := mul_left_cancel₀ hQ hQ2
    exact Prod.ext hi (Nat.cast_injective hR2)
  have u_j : ∀ c1 ∈ Cset, ∀ c2 ∈ Cset, c1.2 = c2.2 → c1 = c2 := by
    intro c1 h1 c2 h2 hi
    have e1 : P * (c1.1 : Real) - Q * (c1.2 : Real) + C = 0 := heq c1 h1
    have e2 : P * (c2.1 : Real) - Q * (c2.2 : Real) + C = 0 := heq c2 h2
    have hcast : (c1.2 : Real) = (c2.2 : Real) := by rw [hi]
    have hP2 : P * (c1.1 : Real) = P * (c2.1 : Real) := by rw [hcast] at e1; linarith
    have hR2 : (c1.1 : Real) = (c2.1 : Real) := mul_left_cancel₀ hP hP2
    exact Prod.ext (Nat.cast_injective hR2) hi
  have u_l : ∀ c1 ∈ Cset, ∀ c2 ∈ Cset, c1.1 + c1.2 = c2.1 + c2.2 → c1 = c2 := by
    intro c1 h1 c2 h2 hi
    have e1 : P * (c1.1 : Real) - Q * (c1.2 : Real) + C = 0 := heq c1 h1
    have e2 : P * (c2.1 : Real) - Q * (c2.2 : Real) + C = 0 := heq c2 h2
    have hcast : ((c1.1 : Real) + c1.2) = ((c2.1 : Real) + c2.2) := by
      rw [← Nat.cast_add, ← Nat.cast_add, hi]
    have hA : P * ((c1.1 : Real) - c2.1) = Q * ((c1.2 : Real) - c2.2) := by nlinarith [e1, e2]
    have hB : ((c1.1 : Real) - c2.1) = -((c1.2 : Real) - c2.2) := by linarith
    have hC : (P + Q) * ((c1.1 : Real) - c2.1) = 0 := by
      have e : (P + Q) * ((c1.1 : Real) - c2.1) = P * ((c1.1 : Real) - c2.1) +
          Q * ((c1.1 : Real) - c2.1) := by ring
      rw [e, hA, hB]
      ring
    rcases mul_eq_zero.mp hC with h | h
    · exact absurd h hPQ
    · have : c1.1 = c2.1 := by
        have : (c1.1 : Real) = (c2.1 : Real) := by linarith
        exact Nat.cast_injective this
      exact u_i c1 h1 c2 h2 this
  by_cases hcard : Cset.card ≤ 1
  · omega
  have h2 : 1 < Cset.card := by omega
  have hne : Cset.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p0, hp0, hpmin⟩ := Finset.exists_min_image Cset (fun c : Nat × Nat => c.1) hne
  obtain ⟨q0, hq0, hqmax⟩ := Finset.exists_max_image Cset (fun c : Nat × Nat => c.1) hne
  have hpq1 : p0.1 ≤ q0.1 := hpmin q0 hq0
  have span_inc : ∀ (f : Nat × Nat → Nat), (∀ a ∈ Cset, ∀ b ∈ Cset, f a = f b → a = b) →
      (∀ c ∈ Cset, ∀ c' ∈ Cset, c.1 ≤ c'.1 → f c ≤ f c') → Cset.card ≤ f q0 + 1 - f p0 := by
    intro f hinj hmon
    have hsub : Cset.image f ⊆ Finset.Icc (f p0) (f q0) := by
      intro x hx
      simp only [Finset.mem_image] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      exact Finset.mem_Icc.mpr ⟨hmon p0 hp0 c hc (hpmin c hc), hmon c hc q0 hq0 (hqmax c hc)⟩
    have hcard : (Cset.image f).card = Cset.card :=
      Finset.card_image_of_injOn (fun a ha b hb hab => hinj a ha b hb hab)
    calc Cset.card = (Cset.image f).card := hcard.symm
      _ ≤ (Finset.Icc (f p0) (f q0)).card := Finset.card_le_card hsub
      _ = f q0 + 1 - f p0 := Nat.card_Icc _ _
  have span_dec : ∀ (f : Nat × Nat → Nat), (∀ a ∈ Cset, ∀ b ∈ Cset, f a = f b → a = b) →
      (∀ c ∈ Cset, ∀ c' ∈ Cset, c.1 ≤ c'.1 → f c' ≤ f c) → Cset.card ≤ f p0 + 1 - f q0 := by
    intro f hinj hmon
    have hsub : Cset.image f ⊆ Finset.Icc (f q0) (f p0) := by
      intro x hx
      simp only [Finset.mem_image] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      exact Finset.mem_Icc.mpr ⟨hmon c hc q0 hq0 (hqmax c hc), hmon p0 hp0 c hc (hpmin c hc)⟩
    have hcard : (Cset.image f).card = Cset.card :=
      Finset.card_image_of_injOn (fun a ha b hb hab => hinj a ha b hb hab)
    calc Cset.card = (Cset.image f).card := hcard.symm
      _ ≤ (Finset.Icc (f q0) (f p0)).card := Finset.card_le_card hsub
      _ = f p0 + 1 - f q0 := Nat.card_Icc _ _
  have hspan1 : (Cset.card : Int) - 1 ≤ (q0.1 : Int) - (p0.1 : Int) := by
    have := span_inc (fun c : Nat × Nat => c.1) u_i (fun c _ c' _ h => h)
    omega
  have hstep : ∀ c ∈ Cset, ∀ c' ∈ Cset,
      P * ((c'.1 : Real) - c.1) = Q * ((c'.2 : Real) - c.2) := by
    intro c hc c' hc'
    have e1 : P * (c.1 : Real) - Q * (c.2 : Real) + C = 0 := heq c hc
    have e2 : P * (c'.1 : Real) - Q * (c'.2 : Real) + C = 0 := heq c' hc'
    nlinarith [e1, e2]
  have hstepj : ∀ c ∈ Cset, ∀ c' ∈ Cset,
      ((c'.2 : Real) - c.2) * (Q * Q) = P * Q * ((c'.1 : Real) - c.1) := by
    intro c hc c' hc'
    have hdiff := hstep c hc c' hc'
    have h1 : ((c'.2 : Real) - c.2) * (Q * Q) = (Q * ((c'.2 : Real) - c.2)) * Q := by ring
    rw [h1, ← hdiff]
    ring
  have hstepl : ∀ c ∈ Cset, ∀ c' ∈ Cset,
      (((c'.1 : Real) + c'.2) - ((c.1 : Real) + c.2)) * (Q * Q) =
        (P + Q) * Q * ((c'.1 : Real) - c.1) := by
    intro c hc c' hc'
    have hdiff := hstep c hc c' hc'
    have h1 : (((c'.1 : Real) + c'.2) - ((c.1 : Real) + c.2)) =
        ((c'.1 : Real) - c.1) + ((c'.2 : Real) - c.2) := by ring
    rw [h1]
    have h2 : (((c'.1 : Real) - c.1) + ((c'.2 : Real) - c.2)) * (Q * Q) =
        (Q * ((c'.1 : Real) - c.1) + Q * ((c'.2 : Real) - c.2)) * Q := by ring
    rw [h2, ← hdiff]
    ring
  have hge_of : ∀ c ∈ Cset, ∀ c' ∈ Cset, c.1 ≤ c'.1 → (0:Real) ≤ ((c'.1 : Real) - c.1) := by
    intro c hc c' hc' hle
    have : ((c.1 : Real)) ≤ ((c'.1 : Real)) := by exact_mod_cast hle
    linarith
  have hmonoj : (∀ c ∈ Cset, ∀ c' ∈ Cset, c.1 ≤ c'.1 → c.2 ≤ c'.2) ∨
      (∀ c ∈ Cset, ∀ c' ∈ Cset, c.1 ≤ c'.1 → c'.2 ≤ c.2) := by
    have hQQ : (0:Real) < Q * Q := mul_self_pos.mpr hQ
    rcases lt_or_gt_of_ne (mul_ne_zero hP hQ : P * Q ≠ 0) with hneg | hpos
    · right
      intro c hc c' hc' hle
      have hge := hge_of c hc c' hc' hle
      have key := hstepj c hc c' hc'
      have hle0 : ((c'.2 : Real) - c.2) * (Q * Q) ≤ 0 := by rw [key]; nlinarith [hneg, hge]
      have hz : ((c'.2 : Real) - c.2) ≤ 0 := nonpos_of_mul_nonpos_left hle0 hQQ
      have : ((c'.2 : Real)) ≤ ((c.2 : Real)) := by linarith
      exact Nat.cast_le.mp (by exact_mod_cast this)
    · left
      intro c hc c' hc' hle
      have hge := hge_of c hc c' hc' hle
      have key := hstepj c hc c' hc'
      have hge0 : (0:Real) ≤ ((c'.2 : Real) - c.2) * (Q * Q) := by rw [key]; nlinarith [hpos, hge]
      have hz : (0:Real) ≤ ((c'.2 : Real) - c.2) := nonneg_of_mul_nonneg_left hge0 hQQ
      have : ((c.2 : Real)) ≤ ((c'.2 : Real)) := by linarith
      exact Nat.cast_le.mp (by exact_mod_cast this)
  have hmonol : (∀ c ∈ Cset, ∀ c' ∈ Cset, c.1 ≤ c'.1 → c.1 + c.2 ≤ c'.1 + c'.2) ∨
      (∀ c ∈ Cset, ∀ c' ∈ Cset, c.1 ≤ c'.1 → c'.1 + c'.2 ≤ c.1 + c.2) := by
    have hQQ : (0:Real) < Q * Q := mul_self_pos.mpr hQ
    rcases lt_or_gt_of_ne (mul_ne_zero hPQ hQ : (P + Q) * Q ≠ 0) with hneg | hpos
    · right
      intro c hc c' hc' hle
      have hge := hge_of c hc c' hc' hle
      have key := hstepl c hc c' hc'
      have hle0 : (((c'.1 : Real) + c'.2) - ((c.1 : Real) + c.2)) * (Q * Q) ≤ 0 := by
        rw [key]; nlinarith [hneg, hge]
      have hz : ((c'.1 : Real) + c'.2) - ((c.1 : Real) + c.2) ≤ 0 :=
        nonpos_of_mul_nonpos_left hle0 hQQ
      have hfin : ((c'.1 + c'.2 : Nat) : Real) ≤ ((c.1 + c.2 : Nat) : Real) := by
        push_cast; linarith
      exact Nat.cast_le.mp hfin
    · left
      intro c hc c' hc' hle
      have hge := hge_of c hc c' hc' hle
      have key := hstepl c hc c' hc'
      have hge0 : (0:Real) ≤ (((c'.1 : Real) + c'.2) - ((c.1 : Real) + c.2)) * (Q * Q) := by
        rw [key]; nlinarith [hpos, hge]
      have hz : (0:Real) ≤ ((c'.1 : Real) + c'.2) - ((c.1 : Real) + c.2) :=
        nonneg_of_mul_nonneg_left hge0 hQQ
      have hfin : ((c.1 + c.2 : Nat) : Real) ≤ ((c'.1 + c'.2 : Nat) : Real) := by
        push_cast; linarith
      exact Nat.cast_le.mp hfin
  have hdj0 : (q0.2 : Int) - (p0.2 : Int) ≠ 0 := by
    intro hcon
    have hq2 : q0.2 = p0.2 := by omega
    have hqe : q0 = p0 := u_j q0 hq0 p0 hp0 hq2
    have hcard1 : Cset.card ≤ 1 := by
      have hc : ∀ c ∈ Cset, c = p0 := by
        intro c hc
        have h1 := hpmin c hc
        have h2 := hqmax c hc
        rw [hqe] at h2
        exact u_i c hc p0 hp0 (by omega)
      exact Finset.card_le_one.mpr (fun a ha b hb => by rw [hc a ha, hc b hb])
    omega
  have hdl0 : ((q0.1 : Int) - (p0.1 : Int)) + ((q0.2 : Int) - (p0.2 : Int)) ≠ 0 := by
    intro hcon
    have hlev : q0.1 + q0.2 = p0.1 + p0.2 := by omega
    have hqe : q0 = p0 := u_l q0 hq0 p0 hp0 hlev
    have hcard1 : Cset.card ≤ 1 := by
      have hc : ∀ c ∈ Cset, c = p0 := by
        intro c hc
        have h1 := hpmin c hc
        have h2 := hqmax c hc
        rw [hqe] at h2
        exact u_i c hc p0 hp0 (by omega)
      exact Finset.card_le_one.mpr (fun a ha b hb => by rw [hc a ha, hc b hb])
    omega
  have hb1 : (q0.1 : Int) - (p0.1 : Int) ≤ ((k - 1 : Nat) : Int) := by
    have hq := hR q0 hq0
    have hp : (0:Int) ≤ (p0.1 : Int) := by omega
    omega
  have hb2 : -(((k - 1 : Nat) : Int)) ≤ (q0.2 : Int) - (p0.2 : Int) ∧
      (q0.2 : Int) - (p0.2 : Int) ≤ ((k - 1 : Nat) : Int) := by
    have hq := hR q0 hq0
    have hp := hR p0 hp0
    constructor <;> omega
  have hb3 : -(((k - 1 : Nat) : Int)) ≤
      ((q0.1 : Int) - (p0.1 : Int)) + ((q0.2 : Int) - (p0.2 : Int)) ∧
      ((q0.1 : Int) - (p0.1 : Int)) + ((q0.2 : Int) - (p0.2 : Int)) ≤ ((k - 1 : Nat) : Int) := by
    have hq := hR q0 hq0
    have hp := hR p0 hp0
    constructor <;> omega
  have finish : ∀ (hj : (Cset.card : Int) - 1 ≤ (q0.2 : Int) - (p0.2 : Int) ∨
        (q0.2 : Int) - (p0.2 : Int) ≤ -((Cset.card : Int) - 1))
      (hl : (Cset.card : Int) - 1 ≤
          (((q0.1 : Int) - (p0.1 : Int)) + ((q0.2 : Int) - (p0.2 : Int))) ∨
        (((q0.1 : Int) - (p0.1 : Int)) + ((q0.2 : Int) - (p0.2 : Int))) ≤
          -((Cset.card : Int) - 1)),
      2 * Cset.card ≤ k + 1 := by
    intro hj hl
    have hspan : 2 * (Cset.card - 1) ≤ k - 1 :=
      cell_span_arith Cset.card (k - 1) ((q0.1 : Int) - (p0.1 : Int)) ((q0.2 : Int) - (p0.2 : Int))
        (((q0.1 : Int) - (p0.1 : Int)) + ((q0.2 : Int) - (p0.2 : Int))) rfl hspan1 hj hl hb1 hb2 hb3
    omega
  rcases hmonoj with hmj | hmj
  · rcases hmonol with hml | hml
    · refine finish ?_ ?_
      · left
        have h := span_inc (fun c : Nat × Nat => c.2) u_j hmj
        omega
      · left
        have h := span_inc (fun c : Nat × Nat => c.1 + c.2) u_l hml
        omega
    · refine finish ?_ ?_
      · left
        have h := span_inc (fun c : Nat × Nat => c.2) u_j hmj
        omega
      · right
        have h := span_dec (fun c : Nat × Nat => c.1 + c.2) u_l hml
        omega
  · rcases hmonol with hml | hml
    · refine finish ?_ ?_
      · right
        have h := span_dec (fun c : Nat × Nat => c.2) u_j hmj
        omega
      · left
        have h := span_inc (fun c : Nat × Nat => c.1 + c.2) u_l hml
        omega
    · refine finish ?_ ?_
      · right
        have h := span_dec (fun c : Nat × Nat => c.2) u_j hmj
        omega
      · right
        have h := span_dec (fun c : Nat × Nat => c.1 + c.2) u_l hml
        omega