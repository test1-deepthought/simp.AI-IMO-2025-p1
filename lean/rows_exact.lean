import Mathlib

set_option linter.unusedVariables false

-- simp.AI include begin: capacity_rows sha256=dfcde5f77df88e8bf6bc0762df6ea2a47e6f6af38de137ede45f05b6a09d9138
set_option linter.unusedVariables false

/-- Row capacity with uniqueness required only for non-horizontal lines:
if no horizontal line covers row `b`, then the `n + 1 - b` points of that row
inject into the `n - h` lines with `P ≠ 0`. -/
theorem capacity_rows (n h : Nat) (L : Fin n → Real × Real × Real)
    (hline : ∀ i : Fin n, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
    (hcard : (Finset.univ.filter (fun i : Fin n => (L i).1 = 0)).card = h)
    (b : Nat)
    (hnot : ∀ i : Fin n, (L i).1 = 0 → (L i).2.1 * (b : Real) ≠ (L i).2.2)
    (hcov : ∀ a : Nat, 0 < a → a + b ≤ n + 1 →
      ∃ i : Fin n, (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0) :
    n + 1 - b ≤ n - h := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      obtain ⟨i, -⟩ := hcov 1 (by norm_num) (by norm_num)
      have := i.isLt
      omega
    · omega
  set A : Finset Nat := Finset.Icc 1 (n + 1 - b) with hA
  have hAcard : A.card = n + 1 - b := by
    rw [hA, Nat.card_Icc]
    omega
  set F : Finset (Fin n) := Finset.univ.filter (fun i => (L i).1 ≠ 0) with hF
  have hFcard : F.card = n - h := by
    have hFH : F = (Finset.univ : Finset (Fin n)) \
        (Finset.univ.filter (fun i : Fin n => (L i).1 = 0)) := by
      ext i
      simp [hF]
    rw [hFH, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, hcard]
  have hex : ∀ a : Nat, ∃ j : Fin n,
      (a ∈ A → ((L j).1 ≠ 0 ∧
        (L j).1 * (a : Real) - (L j).2.1 * (b : Real) + (L j).2.2 = 0)) := by
    intro a
    by_cases ha : a ∈ A
    · have h1 : 0 < a := by
        rw [hA, Finset.mem_Icc] at ha
        omega
      have h2 : a + b ≤ n + 1 := by
        rw [hA, Finset.mem_Icc] at ha
        omega
      obtain ⟨i, hi⟩ := hcov a h1 h2
      have hP : (L i).1 ≠ 0 := by
        intro h0
        apply hnot i h0
        rw [h0] at hi
        linarith
      exact ⟨i, fun _ => ⟨hP, hi⟩⟩
    · exact ⟨⟨0, hn⟩, fun h' => absurd h' ha⟩
  let g : Nat → Fin n := fun a => Classical.choose (hex a)
  have hg : ∀ a, a ∈ A → ((L (g a)).1 ≠ 0 ∧
      (L (g a)).1 * (a : Real) - (L (g a)).2.1 * (b : Real) + (L (g a)).2.2 = 0) :=
    fun a ha => Classical.choose_spec (hex a) ha
  have hmem : ∀ a ∈ A, g a ∈ F := by
    intro a ha
    rw [hF, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (hg a ha).1⟩
  have hinj : Set.InjOn g (↑A : Set Nat) := by
    intro a ha a' ha' he
    have h2 := (hg a' ha').2
    rw [← he] at h2
    have h1 := (hg a ha).2
    have hP := (hg a ha).1
    have hkey : (L (g a)).1 * (a : Real) = (L (g a)).1 * (a' : Real) := by linarith
    exact Nat.cast_injective (mul_left_cancel₀ hP hkey)
  have hle := Finset.card_le_card_of_injOn (f := g) hmem hinj
  rw [hAcard, hFcard] at hle
  exact hle
-- simp.AI include end: capacity_rows

-- simp.AI include begin: capacity_cols sha256=796d125b17246a925a0abc53157140c493073dbe8d8626bf68ff6a9b337c0b8f
set_option linter.unusedVariables false

/-- Column capacity with uniqueness required only for non-vertical lines:
if no vertical line covers column `a`, then the `n + 1 - a` points of that column
inject into the `n - v` lines with `Q ≠ 0`. -/
theorem capacity_cols (n v : Nat) (L : Fin n → Real × Real × Real)
    (hline : ∀ i : Fin n, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
    (hcard : (Finset.univ.filter (fun i : Fin n => (L i).2.1 = 0)).card = v)
    (a : Nat)
    (hnot : ∀ i : Fin n, (L i).2.1 = 0 → (L i).1 * (a : Real) ≠ -((L i).2.2))
    (hcov : ∀ b : Nat, 0 < b → a + b ≤ n + 1 →
      ∃ i : Fin n, (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0) :
    n + 1 - a ≤ n - v := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      obtain ⟨i, -⟩ := hcov 1 (by norm_num) (by norm_num)
      have := i.isLt
      omega
    · omega
  set A : Finset Nat := Finset.Icc 1 (n + 1 - a) with hA
  have hAcard : A.card = n + 1 - a := by
    rw [hA, Nat.card_Icc]
    omega
  set F : Finset (Fin n) := Finset.univ.filter (fun i => (L i).2.1 ≠ 0) with hF
  have hFcard : F.card = n - v := by
    have hFH : F = (Finset.univ : Finset (Fin n)) \
        (Finset.univ.filter (fun i : Fin n => (L i).2.1 = 0)) := by
      ext i
      simp [hF]
    rw [hFH, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, hcard]
  have hex : ∀ b : Nat, ∃ j : Fin n,
      (b ∈ A → ((L j).2.1 ≠ 0 ∧
        (L j).1 * (a : Real) - (L j).2.1 * (b : Real) + (L j).2.2 = 0)) := by
    intro b
    by_cases hb : b ∈ A
    · have h1 : 0 < b := by
        rw [hA, Finset.mem_Icc] at hb
        omega
      have h2 : a + b ≤ n + 1 := by
        rw [hA, Finset.mem_Icc] at hb
        omega
      obtain ⟨i, hi⟩ := hcov b h1 h2
      have hQ : (L i).2.1 ≠ 0 := by
        intro h0
        apply hnot i h0
        rw [h0] at hi
        linarith
      exact ⟨i, fun _ => ⟨hQ, hi⟩⟩
    · exact ⟨⟨0, hn⟩, fun h' => absurd h' hb⟩
  let g : Nat → Fin n := fun b => Classical.choose (hex b)
  have hg : ∀ b, b ∈ A → ((L (g b)).2.1 ≠ 0 ∧
      (L (g b)).1 * (a : Real) - (L (g b)).2.1 * (b : Real) + (L (g b)).2.2 = 0) :=
    fun b hb => Classical.choose_spec (hex b) hb
  have hmem : ∀ b ∈ A, g b ∈ F := by
    intro b hb
    rw [hF, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (hg b hb).1⟩
  have hinj : Set.InjOn g (↑A : Set Nat) := by
    intro b hb b' hb' he
    have h2 := (hg b' hb').2
    rw [← he] at h2
    have h1 := (hg b hb).2
    have hQ := (hg b hb).1
    have hkey : (L (g b)).2.1 * (b : Real) = (L (g b)).2.1 * (b' : Real) := by linarith
    exact Nat.cast_injective (mul_left_cancel₀ hQ hkey)
  have hle := Finset.card_le_card_of_injOn (f := g) hmem hinj
  rw [hAcard, hFcard] at hle
  exact hle
-- simp.AI include end: capacity_cols

-- simp.AI include begin: capacity_diags sha256=5b9faaeca4e69901e9927bc0bcb0eb128dfd33d41f4737957254c87464a8d96e
set_option linter.unusedVariables false

/-- Anti-diagonal capacity: if the level `a + b = s` is not one of the lines with
`P = -Q`, then its `s - 1` points inject into the `n - d` lines with `P ≠ -Q`. -/
theorem capacity_diags (n d : Nat) (L : Fin n → Real × Real × Real)
    (hline : ∀ i : Fin n, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
    (hcard : (Finset.univ.filter (fun i : Fin n => (L i).1 = -((L i).2.1))).card = d)
    (s : Nat) (hs : 2 ≤ s) (hs2 : s ≤ n + 1)
    (hnot : ∀ i : Fin n, (L i).1 = -((L i).2.1) → (L i).2.1 * (s : Real) ≠ (L i).2.2)
    (hcov : ∀ a : Nat, 0 < a → a ≤ s - 1 →
      ∃ i : Fin n, (L i).1 * (a : Real) - (L i).2.1 * (((s - a) : Nat) : Real) + (L i).2.2 = 0) :
    s - 1 ≤ n - d := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    omega
  set A : Finset Nat := Finset.Icc 1 (s - 1) with hA
  have hAcard : A.card = s - 1 := by
    rw [hA, Nat.card_Icc]
    omega
  set F : Finset (Fin n) := Finset.univ.filter (fun i => (L i).1 ≠ -((L i).2.1)) with hF
  have hFcard : F.card = n - d := by
    have hFH : F = (Finset.univ : Finset (Fin n)) \
        (Finset.univ.filter (fun i : Fin n => (L i).1 = -((L i).2.1))) := by
      ext i
      simp [hF]
    rw [hFH, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, hcard]
  have hex : ∀ a : Nat, ∃ j : Fin n,
      (a ∈ A → ((L j).1 ≠ -((L j).2.1) ∧
        (L j).1 * (a : Real) - (L j).2.1 * (((s - a) : Nat) : Real) + (L j).2.2 = 0)) := by
    intro a
    by_cases ha : a ∈ A
    · have h1 : 0 < a := by
        rw [hA, Finset.mem_Icc] at ha
        omega
      have h2 : a ≤ s - 1 := by
        rw [hA, Finset.mem_Icc] at ha
        omega
      obtain ⟨i, hi⟩ := hcov a h1 h2
      have hPQ : (L i).1 ≠ -((L i).2.1) := by
        intro h0
        apply hnot i h0
        have hcast : (((s - a) : Nat) : Real) = (s : Real) - (a : Real) := by
          rw [Nat.cast_sub (by omega)]
        rw [h0, hcast] at hi
        linarith
      exact ⟨i, fun _ => ⟨hPQ, hi⟩⟩
    · exact ⟨⟨0, hn⟩, fun h' => absurd h' ha⟩
  let g : Nat → Fin n := fun a => Classical.choose (hex a)
  have hg : ∀ a, a ∈ A → ((L (g a)).1 ≠ -((L (g a)).2.1) ∧
      (L (g a)).1 * (a : Real) - (L (g a)).2.1 * (((s - a) : Nat) : Real) + (L (g a)).2.2 = 0) :=
    fun a ha => Classical.choose_spec (hex a) ha
  have hmem : ∀ a ∈ A, g a ∈ F := by
    intro a ha
    rw [hF, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (hg a ha).1⟩
  -- normalised form of the incidence equation for a line and a point of level `s`
  have hnorm : ∀ (a : Nat), a ∈ A → a ≤ s →
      ((L (g a)).1 + (L (g a)).2.1) * (a : Real)
        = (L (g a)).2.1 * (s : Real) - (L (g a)).2.2 := by
    intro a ha has
    have h1 := (hg a ha).2
    have hc1 : (((s - a) : Nat) : Real) = (s : Real) - (a : Real) := by
      rw [Nat.cast_sub has]
    rw [hc1] at h1
    ring_nf at h1 ⊢
    linarith
  have hinj : Set.InjOn g (↑A : Set Nat) := by
    intro a ha a' ha' he
    have haA : a ∈ A := ha
    have ha'A : a' ∈ A := ha'
    rw [hA, Finset.mem_Icc] at haA ha'A
    have h1 := hnorm a ha (by omega)
    have h2 := hnorm a' ha' (by omega)
    rw [← he] at h2
    have hPQ := (hg a ha).1
    have hsum : (L (g a)).1 + (L (g a)).2.1 ≠ 0 := by
      intro h0
      exact hPQ (by linarith)
    have h0 : ((L (g a)).1 + (L (g a)).2.1) * (a : Real)
        - ((L (g a)).1 + (L (g a)).2.1) * (a' : Real) = 0 := by linarith
    have hmul : ((L (g a)).1 + (L (g a)).2.1) * ((a : Real) - (a' : Real)) = 0 := by
      rw [mul_sub]
      linarith
    have hAA : (a : Real) = (a' : Real) := by
      rcases mul_eq_zero.mp hmul with h | h
      · exact absurd h hsum
      · linarith
    exact Nat.cast_injective hAA
  have hle := Finset.card_le_card_of_injOn (f := g) hmem hinj
  rw [hAcard, hFcard] at hle
  exact hle
-- simp.AI include end: capacity_diags

/-- The `h` horizontal lines are exactly the rows `1..h`: no horizontal line meets
the staircase above row `h`. -/
theorem rows_exact (n h : Nat) (L : Fin n → Real × Real × Real)
    (hline : ∀ i : Fin n, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
    (hcard : (Finset.univ.filter (fun i : Fin n => (L i).1 = 0)).card = h)
    (hn : 0 < n)
    (hcov : ∀ (a b : Nat), 0 < a → 0 < b → a + b ≤ n + 1 →
      ∃ i : Fin n, (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0) :
    ∀ (i : Fin n) (a b : Nat), 0 < a → 0 < b → a + b ≤ n + 1 →
      (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0 →
      (L i).1 = 0 → b ≤ h := by
  classical
  intro i a b ha hb hab hi hiP
  set R : Finset Nat := (Finset.Icc 1 n).filter
    (fun b => ∃ i : Fin n, (L i).1 = 0 ∧ (L i).2.1 * (b : Real) = (L i).2.2) with hR
  set H : Finset (Fin n) := Finset.univ.filter (fun i => (L i).1 = 0) with hH
  have hHc : H.card = h := by
    rw [hH]
    exact hcard
  have hle : h ≤ n := by
    have hcl := Finset.card_le_card (Finset.subset_univ H)
    rw [hHc, Finset.card_univ, Fintype.card_fin] at hcl
    exact hcl
  have hex : ∀ b : Nat, ∃ j : Fin n,
      (b ∈ R → ((L j).1 = 0 ∧ (L j).2.1 * (b : Real) = (L j).2.2)) := by
    intro b
    by_cases hbR : b ∈ R
    · rw [hR, Finset.mem_filter] at hbR
      obtain ⟨j, hj⟩ := hbR.2
      exact ⟨j, fun _ => hj⟩
    · exact ⟨⟨0, hn⟩, fun h' => absurd h' hbR⟩
  let g : Nat → Fin n := fun b => Classical.choose (hex b)
  have hg : ∀ b, b ∈ R → ((L (g b)).1 = 0 ∧ (L (g b)).2.1 * (b : Real) = (L (g b)).2.2) :=
    fun b hbR => Classical.choose_spec (hex b) hbR
  have hmem : ∀ b ∈ R, g b ∈ H := by
    intro b hbR
    rw [hH, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (hg b hbR).1⟩
  have hinj : Set.InjOn g (↑R : Set Nat) := by
    intro b hbR b' hbR' he
    have h1 := (hg b hbR).2
    have h2 := (hg b' hbR').2
    rw [← he] at h2
    have hP := (hg b hbR).1
    have hQ : (L (g b)).2.1 ≠ 0 := by
      rcases hline (g b) with h | h
      · exact absurd hP h
      · exact h
    exact Nat.cast_injective (mul_left_cancel₀ hQ (by linarith))
  have hRcard : R.card ≤ h := by
    have hcl := Finset.card_le_card_of_injOn (f := g) hmem hinj
    rw [hHc] at hcl
    exact hcl
  have hsub : Finset.Icc 1 h ⊆ R := by
    intro c hc
    rw [Finset.mem_Icc] at hc
    rw [hR, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hc.1, by omega⟩, ?_⟩
    by_contra hcon
    push_neg at hcon
    have hcap := capacity_rows n h L hline hcard c hcon
      (fun a0 ha0 ha2 => hcov a0 c ha0 hc.1 ha2)
    omega
  have hReq : R = Finset.Icc 1 h := by
    have h1 : Finset.Icc 1 h = R := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Nat.card_Icc]
      omega
    exact h1.symm
  have hbR : b ∈ R := by
    rw [hR, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hb, by omega⟩, i, hiP, ?_⟩
    rw [hiP] at hi
    linarith
  rw [hReq, Finset.mem_Icc] at hbR
  exact hbR.2

/-- The `v` vertical lines are exactly the columns `1..v`. -/
theorem cols_exact (n v : Nat) (L : Fin n → Real × Real × Real)
    (hline : ∀ i : Fin n, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
    (hcard : (Finset.univ.filter (fun i : Fin n => (L i).2.1 = 0)).card = v)
    (hn : 0 < n)
    (hcov : ∀ (a b : Nat), 0 < a → 0 < b → a + b ≤ n + 1 →
      ∃ i : Fin n, (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0) :
    ∀ (i : Fin n) (a b : Nat), 0 < a → 0 < b → a + b ≤ n + 1 →
      (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0 →
      (L i).2.1 = 0 → a ≤ v := by
  classical
  intro i a b ha hb hab hi hiQ
  set R : Finset Nat := (Finset.Icc 1 n).filter
    (fun a => ∃ i : Fin n, (L i).2.1 = 0 ∧ (L i).1 * (a : Real) = -((L i).2.2)) with hR
  set V : Finset (Fin n) := Finset.univ.filter (fun i => (L i).2.1 = 0) with hV
  have hVc : V.card = v := by
    rw [hV]
    exact hcard
  have hle : v ≤ n := by
    have hcl := Finset.card_le_card (Finset.subset_univ V)
    rw [hVc, Finset.card_univ, Fintype.card_fin] at hcl
    exact hcl
  have hex : ∀ a : Nat, ∃ j : Fin n,
      (a ∈ R → ((L j).2.1 = 0 ∧ (L j).1 * (a : Real) = -((L j).2.2))) := by
    intro a
    by_cases haR : a ∈ R
    · rw [hR, Finset.mem_filter] at haR
      obtain ⟨j, hj⟩ := haR.2
      exact ⟨j, fun _ => hj⟩
    · exact ⟨⟨0, hn⟩, fun h' => absurd h' haR⟩
  let g : Nat → Fin n := fun a => Classical.choose (hex a)
  have hg : ∀ a, a ∈ R → ((L (g a)).2.1 = 0 ∧ (L (g a)).1 * (a : Real) = -((L (g a)).2.2)) :=
    fun a haR => Classical.choose_spec (hex a) haR
  have hmem : ∀ a ∈ R, g a ∈ V := by
    intro a haR
    rw [hV, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (hg a haR).1⟩
  have hinj : Set.InjOn g (↑R : Set Nat) := by
    intro a haR a' haR' he
    have h1 := (hg a haR).2
    have h2 := (hg a' haR').2
    rw [← he] at h2
    have hQ := (hg a haR).1
    have hP : (L (g a)).1 ≠ 0 := by
      rcases hline (g a) with h | h
      · exact h
      · exact absurd hQ h
    exact Nat.cast_injective (mul_left_cancel₀ hP (by linarith))
  have hRcard : R.card ≤ v := by
    have hcl := Finset.card_le_card_of_injOn (f := g) hmem hinj
    rw [hVc] at hcl
    exact hcl
  have hsub : Finset.Icc 1 v ⊆ R := by
    intro c hc
    rw [Finset.mem_Icc] at hc
    rw [hR, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hc.1, by omega⟩, ?_⟩
    by_contra hcon
    push_neg at hcon
    have hcap := capacity_cols n v L hline hcard c hcon
      (fun b0 hb0 hb2 => hcov c b0 hc.1 hb0 hb2)
    omega
  have hReq : R = Finset.Icc 1 v := by
    have h1 : Finset.Icc 1 v = R := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Nat.card_Icc]
      omega
    exact h1.symm
  have haR : a ∈ R := by
    rw [hR, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨ha, by omega⟩, i, hiQ, ?_⟩
    rw [hiQ] at hi
    linarith
  rw [hReq, Finset.mem_Icc] at haR
  exact haR.2

/-- The `d` lines with `P = -Q` are exactly the levels `n-d+2 .. n+1`. -/
theorem diags_exact (n d : Nat) (L : Fin n → Real × Real × Real)
    (hline : ∀ i : Fin n, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
    (hcard : (Finset.univ.filter (fun i : Fin n => (L i).1 = -((L i).2.1))).card = d)
    (hn : 0 < n)
    (hcov : ∀ (a b : Nat), 0 < a → 0 < b → a + b ≤ n + 1 →
      ∃ i : Fin n, (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0) :
    ∀ (i : Fin n) (a b : Nat), 0 < a → 0 < b → a + b ≤ n + 1 →
      (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0 →
      (L i).1 = -((L i).2.1) → n - d + 2 ≤ a + b := by
  classical
  intro i a b ha hb hab hi hiD
  set R : Finset Nat := (Finset.Icc 2 (n + 1)).filter
    (fun s => ∃ i : Fin n, (L i).1 = -((L i).2.1) ∧ (L i).2.1 * (s : Real) = (L i).2.2) with hR
  set D : Finset (Fin n) := Finset.univ.filter (fun i => (L i).1 = -((L i).2.1)) with hD
  have hDc : D.card = d := by
    rw [hD]
    exact hcard
  have hdle : d ≤ n := by
    have hcl := Finset.card_le_card (Finset.subset_univ D)
    rw [hDc, Finset.card_univ, Fintype.card_fin] at hcl
    exact hcl
  have hex : ∀ s : Nat, ∃ j : Fin n,
      (s ∈ R → ((L j).1 = -((L j).2.1) ∧ (L j).2.1 * (s : Real) = (L j).2.2)) := by
    intro s
    by_cases hsR : s ∈ R
    · rw [hR, Finset.mem_filter] at hsR
      obtain ⟨j, hj⟩ := hsR.2
      exact ⟨j, fun _ => hj⟩
    · exact ⟨⟨0, hn⟩, fun h' => absurd h' hsR⟩
  let g : Nat → Fin n := fun s => Classical.choose (hex s)
  have hg : ∀ s, s ∈ R → ((L (g s)).1 = -((L (g s)).2.1) ∧ (L (g s)).2.1 * (s : Real) = (L (g s)).2.2) :=
    fun s hsR => Classical.choose_spec (hex s) hsR
  have hmem : ∀ s ∈ R, g s ∈ D := by
    intro s hsR
    rw [hD, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (hg s hsR).1⟩
  have hinj : Set.InjOn g (↑R : Set Nat) := by
    intro s hsR s' hsR' he
    have h1 := (hg s hsR).2
    have h2 := (hg s' hsR').2
    rw [← he] at h2
    have hD1 := (hg s hsR).1
    have hQ : (L (g s)).2.1 ≠ 0 := by
      intro h0
      have hP : (L (g s)).1 = 0 := by rw [hD1, h0]; ring
      rcases hline (g s) with h | h
      · exact h hP
      · exact h h0
    exact Nat.cast_injective (mul_left_cancel₀ hQ (by linarith))
  have hRcard : R.card ≤ d := by
    have hcl := Finset.card_le_card_of_injOn (f := g) hmem hinj
    rw [hDc] at hcl
    exact hcl
  have hsub : Finset.Icc (n - d + 2) (n + 1) ⊆ R := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    rw [hR, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, hs.2⟩, ?_⟩
    by_contra hcon
    push_neg at hcon
    have hcap := capacity_diags n d L hline hcard s (by omega) hs.2 hcon
      (fun a0 ha0 ha1 => hcov a0 (s - a0) ha0 (by omega) (by omega))
    omega
  have hReq : R = Finset.Icc (n - d + 2) (n + 1) := by
    have h1 : Finset.Icc (n - d + 2) (n + 1) = R := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Nat.card_Icc]
      omega
    exact h1.symm
  have hsR : a + b ∈ R := by
    rw [hR, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, i, hiD, ?_⟩
    rw [hiD] at hi
    have hcast : ((a + b : Nat) : Real) = (a : Real) + (b : Real) := by push_cast; ring
    rw [hcast]
    linarith
  rw [hReq, Finset.mem_Icc] at hsR
  exact hsR.1
