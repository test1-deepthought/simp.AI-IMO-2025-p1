import Mathlib

-- simp.AI include begin: zero_sunny_cover sha256=8bb7e4941f17ba68839b1fc66217b5978e815a73f2337aed172240d6ec2df0b2
def SunnyAdmissible (n k : Nat) : Prop :=
  ∃ L : Fin n → Real × Real × Real,
    (∀ i : Fin n, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0) ∧
    (∀ i j : Fin n, i ≠ j → ¬ ∃ t : Real, t ≠ 0 ∧
      (L j).1 = t * (L i).1 ∧ (L j).2.1 = t * (L i).2.1 ∧
      (L j).2.2 = t * (L i).2.2) ∧
    (∀ a b : Nat, 0 < a → 0 < b → a + b ≤ n + 1 →
      ∃ i : Fin n, (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0) ∧
    (∃ S : Finset (Fin n), S.card = k ∧
      (∀ i ∈ S, (L i).1 ≠ 0 ∧ (L i).2.1 ≠ 0 ∧ (L i).1 ≠ -((L i).2.1)) ∧
      (∀ i : Fin n, i ∉ S → ¬ ((L i).1 ≠ 0 ∧ (L i).2.1 ≠ 0 ∧ (L i).1 ≠ -((L i).2.1))))

/-- The all-sunless cover: the vertical lines `x = 1, ..., x = n-1` and the
horizontal line `y = 1`, which covers the last column. -/
def zeroSunnyLines (n : Nat) : Fin n → Real × Real × Real :=
  fun i => if i.val = 0 then (0, 1, 1) else (1, 0, -((i.val : Real)))

theorem zero_sunny_cover (n : Nat) (hn : 3 ≤ n) : SunnyAdmissible n 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  refine ⟨zeroSunnyLines n, ?hnz, ?hdist, ?hcover, ?hsun⟩
  · intro i
    by_cases h0 : i.val = 0
    · simp [zeroSunnyLines, h0]
    · simp [zeroSunnyLines, h0]
  · intro i j hij hsame
    rcases hsame with ⟨t, ht, h1, h2, h3⟩
    by_cases hi : i.val = 0
    · have hii : i = i0 := Fin.ext hi
      subst i
      by_cases hj : j.val = 0
      · have hjj : j = i0 := Fin.ext hj
        subst j
        exact hij rfl
      · simp [zeroSunnyLines, hj, i0] at h1 h2
    · by_cases hj : j.val = 0
      · have hjj : j = i0 := Fin.ext hj
        subst j
        simp [zeroSunnyLines, hi, i0] at h1 h2
      · simp [zeroSunnyLines, hi, hj] at h1 h2 h3
        have ht1 : t = 1 := by linarith
        have hc : ((i.val : Real)) = ((j.val : Real)) := by
          rw [ht1] at h3
          linarith
        exact hij (Fin.ext (by exact_mod_cast hc))
  · intro a b ha hb hs
    by_cases han : a ≤ n - 1
    · let i : Fin n := ⟨a, by omega⟩
      have hi : i.val ≠ 0 := by
        simp [i]
        omega
      refine ⟨i, ?_⟩
      simp [zeroSunnyLines, hi, i]
    · refine ⟨i0, ?_⟩
      have hb1 : b = 1 := by omega
      subst hb1
      simp [zeroSunnyLines, i0]
  · refine ⟨(∅ : Finset (Fin n)), ?_, ?_, ?_⟩
    · simp
    · intro i hi
      simp at hi
    · intro i hi
      by_cases h0 : i.val = 0
      · simp [zeroSunnyLines, h0]
      · simp [zeroSunnyLines, h0]
-- simp.AI include end: zero_sunny_cover

-- simp.AI include begin: saturated_axis_cover sha256=b3710fdc4eb91b3d567f049462479e8b06d08ae3b4d83fa213ef62fea0e88ec8
def oneSunnyLines (n : Nat) : Fin n → Real × Real × Real :=
  fun i => if i.val = 0 then (1, 1, 0) else (1, -1, -((i.val : Real) + 2))

theorem saturated_axis_cover (n : Nat) (hn : 3 ≤ n) : SunnyAdmissible n 1 := by
  let i0 : Fin n := ⟨0, by omega⟩
  refine ⟨oneSunnyLines n, ?hnz, ?hdist, ?hcover, ?hsun⟩
  · intro i
    by_cases hi : i.val = 0
    · simp [oneSunnyLines, hi]
    · simp [oneSunnyLines, hi]
  · intro i j hij hsame
    rcases hsame with ⟨t, ht, h1, h2, h3⟩
    by_cases hi : i.val = 0
    · have hi0 : i = i0 := Fin.ext hi
      subst i
      by_cases hj : j.val = 0
      · have hj0 : j = i0 := Fin.ext hj
        subst j
        exact hij rfl
      · simp [oneSunnyLines, hj, i0] at h1 h2
        nlinarith
    · by_cases hj : j.val = 0
      · have hj0 : j = i0 := Fin.ext hj
        subst j
        simp [oneSunnyLines, hi, i0] at h1 h2
        nlinarith
      · simp [oneSunnyLines, hi, hj] at h1 h3
        have ht1 : t = 1 := by linarith
        have hc : ((j.val : Real) + 2) = ((i.val : Real) + 2) := by
          rw [ht1] at h3
          linarith
        have hv : i.val = j.val := by
          exact_mod_cast (by linarith : (i.val : Real) = (j.val : Real))
        exact hij (Fin.ext hv)
  · intro a b ha hb hs
    by_cases hab : a = b
    · refine ⟨i0, ?_⟩
      subst b
      simp [oneSunnyLines, i0]
    · let i : Fin n := ⟨a + b - 2, by omega⟩
      have hi : i.val ≠ 0 := by
        simp [i]
        omega
      refine ⟨i, ?_⟩
      simp [oneSunnyLines, hi, i]
      have h2 : 2 ≤ a + b := by omega
      have hcast : ((a + b - 2 : Nat) : Real) = (a : Real) + (b : Real) - 2 := by
        rw [Nat.cast_sub h2]
        push_cast
        ring
      rw [hcast]
      ring
  · refine ⟨{i0}, ?_, ?_, ?_⟩
    · simp
    · intro i hi
      simp at hi
      subst i
      norm_num [oneSunnyLines, i0]
    · intro i hi
      simp at hi
      have hne : i.val ≠ 0 := by
        intro h
        exact hi (Fin.ext h)
      simp [oneSunnyLines, hne]
-- simp.AI include end: saturated_axis_cover

-- simp.AI include begin: three_sunny_cover sha256=4e59be53a052c93d91742f5805afb8cf88f0383bad02537f2b0426b3be2f77db
def threeSunnyLines (n : Nat) : Fin n → Real × Real × Real :=
  fun i =>
    if i.val = 0 then (1, 1, 3 - (n : Real))
    else if i.val = 1 then (2, -1, 1 - 2 * (n : Real))
    else if i.val = 2 then (1, -2, -((n : Real) + 2))
    else (1, 0, -((i.val : Real) - 2))

theorem three_sunny_cover (n : Nat) (hn : 3 ≤ n) : SunnyAdmissible n 3 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  have h02 : i0 ≠ i2 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i2] at this
  have h12 : i1 ≠ i2 := by
    intro h
    have := congrArg Fin.val h
    simp [i1, i2] at this
  refine ⟨threeSunnyLines n, ?hnz, ?hdist, ?hcover, ?hsun⟩
  · intro i
    by_cases h0 : i.val = 0
    · simp [threeSunnyLines, h0]
    · by_cases h1 : i.val = 1
      · simp [threeSunnyLines, h1]
      · by_cases h2 : i.val = 2
        · simp [threeSunnyLines, h2]
        · simp [threeSunnyLines, h0, h1, h2]
  · intro i j hij hsame
    rcases hsame with ⟨t, ht, hA, hB, hC⟩
    rcases Nat.lt_or_ge i.val 3 with hi | hi
    · rcases Nat.lt_or_ge j.val 3 with hj | hj
      · have hiv : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
        have hjv : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
        rcases hiv with h | h | h
        · have hi' : i = i0 := Fin.ext h
          subst i
          rcases hjv with h' | h' | h'
          · have hj' : j = i0 := Fin.ext h'
            subst j
            exact absurd rfl hij
          · have hj' : j = i1 := Fin.ext h'
            subst j
            simp [threeSunnyLines, i0, i1] at hA hB
            linarith
          · have hj' : j = i2 := Fin.ext h'
            subst j
            simp [threeSunnyLines, i0, i2] at hA hB
            linarith
        · have hi' : i = i1 := Fin.ext h
          subst i
          rcases hjv with h' | h' | h'
          · have hj' : j = i0 := Fin.ext h'
            subst j
            simp [threeSunnyLines, i0, i1] at hA hB
            linarith
          · have hj' : j = i1 := Fin.ext h'
            subst j
            exact absurd rfl hij
          · have hj' : j = i2 := Fin.ext h'
            subst j
            simp [threeSunnyLines, i1, i2] at hA hB
            linarith
        · have hi' : i = i2 := Fin.ext h
          subst i
          rcases hjv with h' | h' | h'
          · have hj' : j = i0 := Fin.ext h'
            subst j
            simp [threeSunnyLines, i0, i2] at hA hB
            linarith
          · have hj' : j = i1 := Fin.ext h'
            subst j
            simp [threeSunnyLines, i1, i2] at hA hB
            linarith
          · have hj' : j = i2 := Fin.ext h'
            subst j
            exact absurd rfl hij
      · have hj0 : j.val ≠ 0 := by omega
        have hj1 : j.val ≠ 1 := by omega
        have hj2 : j.val ≠ 2 := by omega
        have hiv : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
        rcases hiv with h | h | h
        · have hi' : i = i0 := Fin.ext h
          subst i
          simp [threeSunnyLines, i0, hj0, hj1, hj2] at hB
          have ht0 : t = 0 := by linarith
          exact ht ht0
        · have hi' : i = i1 := Fin.ext h
          subst i
          simp [threeSunnyLines, i1, hj0, hj1, hj2] at hB
          have ht0 : t = 0 := by linarith
          exact ht ht0
        · have hi' : i = i2 := Fin.ext h
          subst i
          simp [threeSunnyLines, i2, hj0, hj1, hj2] at hB
          have ht0 : t = 0 := by linarith
          exact ht ht0
    · have hi0 : i.val ≠ 0 := by omega
      have hi1 : i.val ≠ 1 := by omega
      have hi2 : i.val ≠ 2 := by omega
      rcases Nat.lt_or_ge j.val 3 with hj | hj
      · have hjv : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
        rcases hjv with h' | h' | h'
        · have hj' : j = i0 := Fin.ext h'
          subst j
          simp [threeSunnyLines, i0, hi0, hi1, hi2] at hB
        · have hj' : j = i1 := Fin.ext h'
          subst j
          simp [threeSunnyLines, i1, hi0, hi1, hi2] at hB
        · have hj' : j = i2 := Fin.ext h'
          subst j
          simp [threeSunnyLines, i2, hi0, hi1, hi2] at hB
      · have hj0 : j.val ≠ 0 := by omega
        have hj1 : j.val ≠ 1 := by omega
        have hj2 : j.val ≠ 2 := by omega
        simp [threeSunnyLines, hi0, hi1, hi2, hj0, hj1, hj2] at hA hB hC
        have ht1 : t = 1 := by linarith
        rw [ht1] at hC
        have hji : (j.val : Real) = (i.val : Real) := by linarith
        have hji' : j.val = i.val := by exact_mod_cast hji
        exact hij (Fin.ext hji'.symm)
  · intro a b ha hb hs
    have han : a ≤ n := by omega
    have hn2 : 2 ≤ n := by omega
    have hn1 : 1 ≤ n := by omega
    have ha0 : a ≠ 0 := by omega
    by_cases hlt : a + 3 ≤ n
    · refine ⟨⟨a + 2, by omega⟩, ?_⟩
      simp [threeSunnyLines, ha0]
    · have hcases : a = n - 2 ∨ a = n - 1 ∨ a = n := by omega
      rcases hcases with ha1 | ha1 | ha1
      · subst ha1
        have hc2 : ((n - 2 : Nat) : Real) = (n : Real) - 2 := by
          push_cast [Nat.cast_sub hn2]
          ring
        have hb1 : b = 1 ∨ b = 2 ∨ b = 3 := by omega
        rcases hb1 with rfl | rfl | rfl
        · refine ⟨i0, ?_⟩
          simp [threeSunnyLines, i0, hc2]
          ring
        · refine ⟨i2, ?_⟩
          simp [threeSunnyLines, i2, hc2]
          ring
        · refine ⟨i1, ?_⟩
          simp [threeSunnyLines, i1, hc2]
          ring
      · subst ha1
        have hc1 : ((n - 1 : Nat) : Real) = (n : Real) - 1 := by
          push_cast [Nat.cast_sub hn1]
          ring
        have hb1 : b = 1 ∨ b = 2 := by omega
        rcases hb1 with rfl | rfl
        · refine ⟨i1, ?_⟩
          simp [threeSunnyLines, i1, hc1]
          ring
        · refine ⟨i0, ?_⟩
          simp [threeSunnyLines, i0, hc1]
          ring
      · subst ha1
        have hb1 : b = 1 := by omega
        subst hb1
        refine ⟨i2, ?_⟩
        simp [threeSunnyLines, i2]
  · refine ⟨({i0, i1, i2} : Finset (Fin n)), ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]),
        Finset.card_singleton]
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · norm_num [threeSunnyLines, i0]
      · norm_num [threeSunnyLines, i1]
      · norm_num [threeSunnyLines, i2]
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      obtain ⟨h0, h1, h2⟩ := hi
      have hi0 : i.val ≠ 0 := by
        intro hv
        exact h0 (Fin.ext hv)
      have hi1 : i.val ≠ 1 := by
        intro hv
        exact h1 (Fin.ext hv)
      have hi2 : i.val ≠ 2 := by
        intro hv
        exact h2 (Fin.ext hv)
      simp [threeSunnyLines, hi0, hi1, hi2]
-- simp.AI include end: three_sunny_cover

theorem sunny_sufficient (n k : Nat) (hn : 3 ≤ n) :
    (k = 0 ∨ k = 1 ∨ k = 3) →
    (∃ L : Fin n → Real × Real × Real,
      (∀ i : Fin n, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0) ∧
      (∀ i j : Fin n, i ≠ j → ¬ ∃ t : Real, t ≠ 0 ∧
        (L j).1 = t * (L i).1 ∧ (L j).2.1 = t * (L i).2.1 ∧
        (L j).2.2 = t * (L i).2.2) ∧
      (∀ a b : Nat, 0 < a → 0 < b → a + b ≤ n + 1 →
        ∃ i : Fin n, (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0) ∧
      (∃ S : Finset (Fin n), S.card = k ∧
        (∀ i ∈ S, (L i).1 ≠ 0 ∧ (L i).2.1 ≠ 0 ∧ (L i).1 ≠ -((L i).2.1)) ∧
        (∀ i : Fin n, i ∉ S → ¬ ((L i).1 ≠ 0 ∧ (L i).2.1 ≠ 0 ∧ (L i).1 ≠ -((L i).2.1))))) := by
  intro h
  rcases h with rfl | rfl | rfl
  · exact zero_sunny_cover n hn
  · exact saturated_axis_cover n hn
  · exact three_sunny_cover n hn
