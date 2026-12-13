import Mathlib

-- simp.AI include begin: two_sunny_obstruction sha256=5470104c4aef066c83fb95816149c2ca1d0d0231853006003ed69487d7bc0e3c
set_option linter.unusedVariables false

-- simp.AI include begin: rows_exact sha256=40ac5906fb0d328f22da47b65c4eab751cb917e6eb6247968a0c6d114ee4673f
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
-- simp.AI include end: rows_exact

-- simp.AI include begin: hvd_card sha256=053666c1b55a1ca8df40d37df590b59366d743ff84d06832a34aa138a8bdb9cd
set_option linter.unusedVariables false

/-- With exactly `k` sunny lines, the non-sunny lines split into the `h` horizontal,
`v` vertical and `d` diagonal ones, so `h + v + d = n - k`. -/
theorem hvd_card (n k : Nat) (L : Fin n → Real × Real × Real) (S : Finset (Fin n))
    (hcard : S.card = k)
    (hline : ∀ i : Fin n, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
    (hsunny : ∀ i ∈ S, (L i).1 ≠ 0 ∧ (L i).2.1 ≠ 0 ∧ (L i).1 ≠ -((L i).2.1))
    (hout : ∀ i : Fin n, i ∉ S →
      ¬ ((L i).1 ≠ 0 ∧ (L i).2.1 ≠ 0 ∧ (L i).1 ≠ -((L i).2.1)))
    (h v d : Nat)
    (hh : (Finset.univ.filter (fun i : Fin n => (L i).1 = 0)).card = h)
    (hv : (Finset.univ.filter (fun i : Fin n => (L i).2.1 = 0)).card = v)
    (hd : (Finset.univ.filter (fun i : Fin n => (L i).1 = -((L i).2.1))).card = d) :
    h + v + d = n - k := by
  classical
  set H : Finset (Fin n) := Finset.univ.filter (fun i => (L i).1 = 0) with hH
  set V : Finset (Fin n) := Finset.univ.filter (fun i => (L i).2.1 = 0) with hV
  set D : Finset (Fin n) := Finset.univ.filter (fun i => (L i).1 = -((L i).2.1)) with hD
  have hHc : H.card = h := by rw [hH]; exact hh
  have hVc : V.card = v := by rw [hV]; exact hv
  have hDc : D.card = d := by rw [hD]; exact hd
  have hUS : (Finset.univ \ S : Finset (Fin n)) = H ∪ V ∪ D := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, hH, hV, hD]
    constructor
    · intro hi
      have hneg := hout i hi
      tauto
    · intro hi hiS
      have hs := hsunny i hiS
      tauto
  have hHV : Disjoint H V := by
    rw [Finset.disjoint_left]
    intro i hiH hiV
    rw [hH, Finset.mem_filter] at hiH
    rw [hV, Finset.mem_filter] at hiV
    rcases hline i with h | h
    · exact h hiH.2
    · exact h hiV.2
  have hHVD : Disjoint (H ∪ V) D := by
    rw [Finset.disjoint_left]
    intro i hi hiD
    rw [hD, Finset.mem_filter] at hiD
    rw [Finset.mem_union] at hi
    have key : (L i).1 = 0 ∨ (L i).2.1 = 0 := by
      rcases hi with hi | hi
      · rw [hH, Finset.mem_filter] at hi
        exact Or.inl hi.2
      · rw [hV, Finset.mem_filter] at hi
        exact Or.inr hi.2
    rcases key with h0 | h0
    · rcases hline i with h | h
      · exact h h0
      · exact h (by rw [hiD.2] at h0; linarith)
    · rcases hline i with h | h
      · exact h (by rw [h0] at hiD; linarith)
      · exact h h0
  have hcard1 : (H ∪ V).card = h + v := by
    rw [Finset.card_union_of_disjoint hHV, hHc, hVc]
  have hcard2 : (H ∪ V ∪ D).card = h + v + d := by
    rw [Finset.card_union_of_disjoint hHVD, hcard1, hDc]
  have hmain : (Finset.univ \ S : Finset (Fin n)).card = n - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]
  rw [hUS, hcard2] at hmain
  exact hmain
-- simp.AI include end: hvd_card

/-- A line with `P ≠ 0` meets a horizontal row at most once. -/
theorem sunny_row {P Q C b a1 a2 : Real} (hP : P ≠ 0)
    (h1 : P * a1 - Q * b + C = 0) (h2 : P * a2 - Q * b + C = 0) : a1 = a2 := by
  have h : P * a1 = P * a2 := by linarith
  exact mul_left_cancel₀ hP h

/-- A line with `Q ≠ 0` meets a vertical column at most once. -/
theorem sunny_col {P Q C a b1 b2 : Real} (hQ : Q ≠ 0)
    (h1 : P * a - Q * b1 + C = 0) (h2 : P * a - Q * b2 + C = 0) : b1 = b2 := by
  have h : Q * b1 = Q * b2 := by linarith
  exact mul_left_cancel₀ hQ h

/-- A line with `P + Q ≠ 0` meets a level `x + y = const` at most once. -/
theorem sunny_level {P Q C a1 b1 a2 b2 : Real} (hPQ : P + Q ≠ 0)
    (h1 : P * a1 - Q * b1 + C = 0) (h2 : P * a2 - Q * b2 + C = 0)
    (hlev : a1 + b1 = a2 + b2) : a1 = a2 := by
  have hb2 : b2 = a1 + b1 - a2 := by linarith
  rw [hb2] at h2
  have key : (P + Q) * a2 = (P + Q) * a1 := by
    ring_nf at h1 h2 ⊢
    linarith
  exact (mul_left_cancel₀ hPQ key).symm

/-- A staircase point right of column `v`, above row `h` and on a level at most
`n - d + 1` cannot lie on a horizontal, vertical or diagonal line, so it lies on a
sunny line. -/
theorem cover_sunny (n h v d : Nat) (L : Fin n → Real × Real × Real)
    (S : Finset (Fin n))
    (hH : (Finset.univ.filter (fun i : Fin n => (L i).1 = 0)).card = h)
    (hV : (Finset.univ.filter (fun i : Fin n => (L i).2.1 = 0)).card = v)
    (hD : (Finset.univ.filter (fun i : Fin n => (L i).1 = -((L i).2.1))).card = d)
    (hline : ∀ i : Fin n, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0) (hn : 0 < n)
    (hcov : ∀ (a b : Nat), 0 < a → 0 < b → a + b ≤ n + 1 →
      ∃ i : Fin n, (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0)
    (hout : ∀ i : Fin n, i ∉ S →
      ¬ ((L i).1 ≠ 0 ∧ (L i).2.1 ≠ 0 ∧ (L i).1 ≠ -((L i).2.1)))
    (a b : Nat) (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ n + 1)
    (hao : v + 1 ≤ a) (hbo : h + 1 ≤ b) (hlv : a + b ≤ n - d + 1) :
    ∃ i ∈ S, (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0 := by
  classical
  obtain ⟨i, hi⟩ := hcov a b ha hb hab
  refine ⟨i, ?_, hi⟩
  by_contra hiS
  have hdis : (L i).1 = 0 ∨ (L i).2.1 = 0 ∨ (L i).1 = -((L i).2.1) := by
    have hh := hout i hiS
    tauto
  rcases hdis with h0 | h0 | h0
  · have hr := rows_exact n h L hline hH hn hcov i a b ha hb hab hi h0
    omega
  · have hc := cols_exact n v L hline hV hn hcov i a b ha hb hab hi h0
    omega
  · have hd := diags_exact n d L hline hD hn hcov i a b ha hb hab hi h0
    omega

/-- With exactly two sunny lines and `n ≥ 5` there is no admissible configuration:
the three staircase points `(v+1,h+1)`, `(v+2,h+1)`, `(v+1,h+2)` all lie on sunny
lines, and any two of them share a row, a column or a level. -/
theorem two_sunny_obstruction (n : Nat) (hn : 5 ≤ n) (L : Fin n → Real × Real × Real)
    (hline : ∀ i : Fin n, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
    (hcov : ∀ (a b : Nat), 0 < a → 0 < b → a + b ≤ n + 1 →
      ∃ i : Fin n, (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0)
    (S : Finset (Fin n)) (hcard : S.card = 2)
    (hsunny : ∀ i ∈ S, (L i).1 ≠ 0 ∧ (L i).2.1 ≠ 0 ∧ (L i).1 ≠ -((L i).2.1))
    (hout : ∀ i : Fin n, i ∉ S →
      ¬ ((L i).1 ≠ 0 ∧ (L i).2.1 ≠ 0 ∧ (L i).1 ≠ -((L i).2.1))) : False := by
  classical
  have hnpos : 0 < n := by omega
  set H : Finset (Fin n) := Finset.univ.filter (fun i => (L i).1 = 0) with hHdef
  set V : Finset (Fin n) := Finset.univ.filter (fun i => (L i).2.1 = 0) with hVdef
  set D : Finset (Fin n) := Finset.univ.filter (fun i => (L i).1 = -((L i).2.1)) with hDdef
  set h : Nat := H.card with hh
  set v : Nat := V.card with hv
  set d : Nat := D.card with hd
  have hvd : h + v + d = n - 2 := hvd_card n 2 L S hcard hline hsunny hout h v d rfl rfl rfl
  have key := cover_sunny n h v d L S rfl rfl rfl hline hnpos hcov hout
  obtain ⟨s1, hs1, hE1⟩ := key (v + 1) (h + 1) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  obtain ⟨s2, hs2, hE2⟩ := key (v + 2) (h + 1) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  obtain ⟨s3, hs3, hE3⟩ := key (v + 1) (h + 2) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  by_cases h12 : s1 = s2
  · have hsu := hsunny s1 hs1
    rw [← h12] at hE2
    have hinc := sunny_row hsu.1 hE1 hE2
    have hnat : v + 1 = v + 2 := Nat.cast_injective hinc
    omega
  by_cases h13 : s1 = s3
  · have hsu := hsunny s1 hs1
    rw [← h13] at hE3
    have hinc := sunny_col hsu.2.1 hE1 hE3
    have hnat : h + 1 = h + 2 := Nat.cast_injective hinc
    omega
  by_cases h23 : s2 = s3
  · have hsu := hsunny s2 hs2
    have hsum : (L s2).1 + (L s2).2.1 ≠ 0 := by
      intro hcon
      exact hsu.2.2 (by linarith)
    rw [← h23] at hE3
    have hlev : ((v + 2 : Nat) : Real) + ((h + 1 : Nat) : Real) =
        ((v + 1 : Nat) : Real) + ((h + 2 : Nat) : Real) := by
      push_cast
      ring
    have hinc := sunny_level hsum hE2 hE3 hlev
    have hnat : v + 2 = v + 1 := Nat.cast_injective hinc
    omega
  · have hsub : ({s1, s2, s3} : Finset (Fin n)) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hs1
      · exact hs2
      · exact hs3
    have hc3 : ({s1, s2, s3} : Finset (Fin n)).card = 3 := by
      simp [h12, h13, h23]
    have := Finset.card_le_card hsub
    rw [hc3, hcard] at this
    omega
-- simp.AI include end: two_sunny_obstruction

/-- The `k = 2` obstruction for every `n ≥ 3`: three staircase points, pairwise
sharing a row, a column or a level, all lie on the two sunny lines. -/
theorem two_sunny_general (n : Nat) (hn : 3 ≤ n) (L : Fin n → Real × Real × Real)
    (hline : ∀ i : Fin n, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
    (hcov : ∀ (a b : Nat), 0 < a → 0 < b → a + b ≤ n + 1 →
      ∃ i : Fin n, (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0)
    (S : Finset (Fin n)) (hcard : S.card = 2)
    (hsunny : ∀ i ∈ S, (L i).1 ≠ 0 ∧ (L i).2.1 ≠ 0 ∧ (L i).1 ≠ -((L i).2.1))
    (hout : ∀ i : Fin n, i ∉ S →
      ¬ ((L i).1 ≠ 0 ∧ (L i).2.1 ≠ 0 ∧ (L i).1 ≠ -((L i).2.1))) : False := by
  classical
  have hnpos : 0 < n := by omega
  have hn2 : 2 ≤ n := by omega
  set H : Finset (Fin n) := Finset.univ.filter (fun i => (L i).1 = 0) with hHdef
  set V : Finset (Fin n) := Finset.univ.filter (fun i => (L i).2.1 = 0) with hVdef
  set D : Finset (Fin n) := Finset.univ.filter (fun i => (L i).1 = -((L i).2.1)) with hDdef
  set h : Nat := H.card with hh
  set v : Nat := V.card with hv
  set d : Nat := D.card with hd
  have hvd : h + v + d = n - 2 := hvd_card n 2 L S hcard hline hsunny hout h v d rfl rfl rfl
  have key := cover_sunny n h v d L S rfl rfl rfl hline hnpos hcov hout
  obtain ⟨s1, hs1, hE1⟩ := key (v + 1) (h + 1) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  obtain ⟨s2, hs2, hE2⟩ := key (v + 2) (h + 1) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  obtain ⟨s3, hs3, hE3⟩ := key (v + 1) (h + 2) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  by_cases h12 : s1 = s2
  · have hsu := hsunny s1 hs1
    rw [← h12] at hE2
    have hinc := sunny_row hsu.1 hE1 hE2
    have hnat : v + 1 = v + 2 := Nat.cast_injective hinc
    omega
  by_cases h13 : s1 = s3
  · have hsu := hsunny s1 hs1
    rw [← h13] at hE3
    have hinc := sunny_col hsu.2.1 hE1 hE3
    have hnat : h + 1 = h + 2 := Nat.cast_injective hinc
    omega
  by_cases h23 : s2 = s3
  · have hsu := hsunny s2 hs2
    have hsum : (L s2).1 + (L s2).2.1 ≠ 0 := by
      intro hcon
      exact hsu.2.2 (by linarith)
    rw [← h23] at hE3
    have hlev : ((v + 2 : Nat) : Real) + ((h + 1 : Nat) : Real) =
        ((v + 1 : Nat) : Real) + ((h + 2 : Nat) : Real) := by
      push_cast
      ring
    have hinc := sunny_level hsum hE2 hE3 hlev
    have hnat : v + 2 = v + 1 := Nat.cast_injective hinc
    omega
  · have hsub : ({s1, s2, s3} : Finset (Fin n)) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hs1
      · exact hs2
      · exact hs3
    have hc3 : ({s1, s2, s3} : Finset (Fin n)).card = 3 := by
      simp [h12, h13, h23]
    have := Finset.card_le_card hsub
    rw [hc3, hcard] at this
    omega
