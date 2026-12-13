import Mathlib

-- row_forced is proved from row_bound; see below.

-- simp.AI include begin: row_bound sha256=04cd834762a8c26658a7b2f71696a1aff5cf098c442c4ee7cab1b576056efce8
theorem row_bound (n hH b : Nat) (hn : 0 < n) (hb : 0 < b) (hb2 : b ≤ n + 1)
    (L : Fin n → Real × Real × Real)
    (hHcard : (Finset.univ.filter (fun i : Fin n => (L i).1 = 0)).card = hH)
    (hnot : ∀ i : Fin n, (L i).1 = 0 → (L i).2.1 * (b : Real) ≠ (L i).2.2)
    (hone : ∀ (i : Fin n) (a a' : Nat),
      (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0 →
      (L i).1 * (a' : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0 → a = a')
    (hcov : ∀ a : Nat, 0 < a → a + b ≤ n + 1 →
      ∃ i : Fin n, (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0) :
    n + 1 - b ≤ n - hH := by
  classical
  set A : Finset Nat := Finset.Icc 1 (n + 1 - b) with hA
  have hAcard : A.card = n + 1 - b := by
    rw [hA, Nat.card_Icc]
    omega
  set F : Finset (Fin n) := Finset.univ.filter (fun i => (L i).1 ≠ 0) with hF
  have hFcard : F.card = n - hH := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i => (L i).1 ≠ 0)
    have hneg : (Finset.univ.filter (fun i : Fin n => ¬ (L i).1 ≠ 0)).card = hH := by
      have hcongr : (Finset.univ.filter (fun i : Fin n => ¬ (L i).1 ≠ 0))
          = (Finset.univ.filter (fun i : Fin n => (L i).1 = 0)) := by
        apply Finset.filter_congr
        intro i _
        simp
      rw [hcongr, hHcard]
    have huniv : (Finset.univ : Finset (Fin n)).card = n := by
      rw [Finset.card_univ, Fintype.card_fin]
    rw [hneg, huniv] at hsplit
    have hFdef : F = Finset.univ.filter (fun i => (L i).1 ≠ 0) := rfl
    rw [hFdef]
    omega
  have hex : ∀ a : Nat, ∃ i : Fin n,
      (a ∈ A → (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0) := by
    intro a
    by_cases ha : a ∈ A
    · have h1 : 0 < a := by rw [hA, Finset.mem_Icc] at ha; omega
      have h2 : a + b ≤ n + 1 := by rw [hA, Finset.mem_Icc] at ha; omega
      obtain ⟨i, hi⟩ := hcov a h1 h2
      exact ⟨i, fun _ => hi⟩
    · exact ⟨⟨0, hn⟩, fun h => absurd h ha⟩
  let f : Nat → Fin n := fun a => Classical.choose (hex a)
  have hf : ∀ a, a ∈ A →
      (L (f a)).1 * (a : Real) - (L (f a)).2.1 * (b : Real) + (L (f a)).2.2 = 0 :=
    fun a ha => Classical.choose_spec (hex a) ha
  have hmem : ∀ a ∈ A, f a ∈ F := by
    intro a ha
    rw [hF, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hP0
    have heq := hf a ha
    have hQb : (L (f a)).2.1 * (b : Real) = (L (f a)).2.2 := by
      rw [hP0] at heq
      linarith
    exact hnot (f a) hP0 hQb
  have hinj : ∀ a ∈ A, ∀ a' ∈ A, f a = f a' → a = a' := by
    intro a ha a' ha' hff
    have h1 := hf a ha
    have h2 := hf a' ha'
    rw [← hff] at h2
    exact hone (f a) a a' h1 h2
  have hcard := Finset.card_le_card_of_injOn (f := f) hmem hinj
  rw [hAcard, hFcard] at hcard
  exact hcard
-- simp.AI include end: row_bound

theorem row_forced (n hH b : Nat) (hb0 : 0 < b) (hb2 : b ≤ n)
    (L : Fin n → Real × Real × Real)
    (hHcard : (Finset.univ.filter (fun i : Fin n => (L i).1 = 0)).card = hH)
    (hone : ∀ (i : Fin n) (a a' : Nat),
      (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0 →
      (L i).1 * (a' : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0 → a = a')
    (hcov : ∀ a : Nat, 0 < a → a + b ≤ n + 1 →
      ∃ i : Fin n, (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0)
    (hle : b ≤ hH) :
    ∃ i : Fin n, (L i).1 = 0 ∧ (L i).2.1 * (b : Real) = (L i).2.2 := by
  classical
  by_contra hcon
  have hnot : ∀ i : Fin n, (L i).1 = 0 →
      (L i).2.1 * (b : Real) ≠ (L i).2.2 := by
    intro i hP hQ
    exact hcon ⟨i, hP, hQ⟩
  have hn : 0 < n := by omega
  have hkey := row_bound n hH b hn hb0 (by omega) L hHcard hnot hone hcov
  omega
