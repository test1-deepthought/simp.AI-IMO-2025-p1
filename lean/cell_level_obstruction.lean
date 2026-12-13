import Mathlib

set_option linter.unusedVariables false

/-- Odd-`k` obstruction.  If a sunny line meets the triangle `i + j ≤ 2s` in exactly
`s + 1` cells and passes through the top-level cell `(2s - 1, 1)`, then the level
monotonicity along the line forces a contradiction. -/
theorem cell_level_obstruction (s : Nat) (hs : 2 ≤ s) (P Q C : Real) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPQ : P + Q ≠ 0) (Cset : Finset (Nat × Nat))
    (hR : ∀ c ∈ Cset, c.1 + c.2 ≤ 2 * s)
    (heq : ∀ c ∈ Cset, P * (c.1 : Real) - Q * (c.2 : Real) + C = 0)
    (hcard : Cset.card = s + 1)
    (cstar : Nat × Nat) (hmem : cstar ∈ Cset) (hc1 : cstar.1 = 2 * s - 1) (hc2 : cstar.2 = 1) :
    False := by
  classical
  have hc3 : 3 ≤ Cset.card := by omega
  have hlevstar : cstar.1 + cstar.2 = 2 * s := by omega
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
  have hne : Cset.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p0, hp0, hpmin⟩ := Finset.exists_min_image Cset (fun c : Nat × Nat => c.1) hne
  obtain ⟨q0, hq0, hqmax⟩ := Finset.exists_max_image Cset (fun c : Nat × Nat => c.1) hne
  have span_inc : ∀ (f : Nat × Nat → Nat), (∀ a ∈ Cset, ∀ b ∈ Cset, f a = f b → a = b) →
      (∀ c ∈ Cset, ∀ c' ∈ Cset, c.1 ≤ c'.1 → f c ≤ f c') → Cset.card ≤ f q0 + 1 - f p0 := by
    intro f hinj hmon
    have hsub : Cset.image f ⊆ Finset.Icc (f p0) (f q0) := by
      intro x hx
      simp only [Finset.mem_image] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      exact Finset.mem_Icc.mpr ⟨hmon p0 hp0 c hc (hpmin c hc), hmon c hc q0 hq0 (hqmax c hc)⟩
    have hcard' : (Cset.image f).card = Cset.card :=
      Finset.card_image_of_injOn (fun a ha b hb hab => hinj a ha b hb hab)
    calc Cset.card = (Cset.image f).card := hcard'.symm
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
    have hcard' : (Cset.image f).card = Cset.card :=
      Finset.card_image_of_injOn (fun a ha b hb hab => hinj a ha b hb hab)
    calc Cset.card = (Cset.image f).card := hcard'.symm
      _ ≤ (Finset.Icc (f q0) (f p0)).card := Finset.card_le_card hsub
      _ = f p0 + 1 - f q0 := Nat.card_Icc _ _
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
  -- the top-level cell is an `i`-extreme
  have hq : ∀ (_ : ∀ c ∈ Cset, ∀ c' ∈ Cset, c.1 ≤ c'.1 → c.1 + c.2 ≤ c'.1 + c'.2),
      q0.1 = cstar.1 ∧ q0.2 = cstar.2 := by
    intro hinc
    have h1 : cstar.1 + cstar.2 ≤ q0.1 + q0.2 := hinc cstar hmem q0 hq0 (hqmax cstar hmem)
    have h2 : q0.1 + q0.2 ≤ 2 * s := hR q0 hq0
    have h3 : q0.1 + q0.2 = cstar.1 + cstar.2 := by omega
    have := u_l q0 hq0 cstar hmem h3
    rw [this]
    exact ⟨rfl, rfl⟩
  have hp : ∀ (_ : ∀ c ∈ Cset, ∀ c' ∈ Cset, c.1 ≤ c'.1 → c'.1 + c'.2 ≤ c.1 + c.2),
      p0.1 = cstar.1 ∧ p0.2 = cstar.2 := by
    intro hdec
    have h1 : cstar.1 + cstar.2 ≤ p0.1 + p0.2 := hdec p0 hp0 cstar hmem (hpmin cstar hmem)
    have h2 : p0.1 + p0.2 ≤ 2 * s := hR p0 hp0
    have h3 : p0.1 + p0.2 = cstar.1 + cstar.2 := by omega
    have := u_l p0 hp0 cstar hmem h3
    rw [this]
    exact ⟨rfl, rfl⟩
  rcases hmonoj with hmj | hmj
  · rcases hmonol with hml | hml
    · -- j increasing, level increasing: `q0 = cstar`, so `q0.2 = 1`
      obtain ⟨h1, h2⟩ := hq hml
      have hspan := span_inc (fun c : Nat × Nat => c.2) u_j hmj
      omega
    · -- j increasing, level decreasing: `p0 = cstar`, so `p0.2 = 1`
      obtain ⟨h1, h2⟩ := hp hml
      have hspanj := span_inc (fun c : Nat × Nat => c.2) u_j hmj
      have hspanl := span_dec (fun c : Nat × Nat => c.1 + c.2) u_l hml
      have hqlev : q0.1 + q0.2 ≤ 2 * s := hR q0 hq0
      omega
  · rcases hmonol with hml | hml
    · -- j decreasing, level increasing: `q0 = cstar`, so `q0.2 = 1`
      obtain ⟨h1, h2⟩ := hq hml
      have hspanj := span_dec (fun c : Nat × Nat => c.2) u_j hmj
      have hspanl := span_inc (fun c : Nat × Nat => c.1 + c.2) u_l hml
      have hplev : 0 ≤ p0.1 + p0.2 := by omega
      omega
    · -- j decreasing, level decreasing: `p0 = cstar`, so `p0.2 = 1`
      obtain ⟨h1, h2⟩ := hp hml
      have hspan := span_dec (fun c : Nat × Nat => c.2) u_j hmj
      omega