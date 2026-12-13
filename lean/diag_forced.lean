import Mathlib

-- diag_forced is proved from diag_bound; see below.

-- simp.AI include begin: diag_bound sha256=e9ef06391084b5e233a54139cacfee77b6f49fe4fd9826455f446f645c2309dd
theorem diag_bound (n d s : Nat) (hn : 0 < n) (hs : 0 < s) (hs2 : s ≤ n + 1)
    (L : Fin n → Real × Real × Real)
    (hd : (Finset.univ.filter (fun i : Fin n => (L i).1 = -((L i).2.1))).card = d)
    (hnot : ∀ i : Fin n, (L i).1 = -((L i).2.1) → (L i).2.1 * (s : Real) ≠ (L i).2.2)
    (hone : ∀ (i : Fin n) (a a' : Nat),
      (L i).1 * (a : Real) - (L i).2.1 * ((s - a : Nat) : Real) + (L i).2.2 = 0 →
      (L i).1 * (a' : Real) - (L i).2.1 * ((s - a' : Nat) : Real) + (L i).2.2 = 0 → a = a')
    (hcov : ∀ a : Nat, 0 < a → a ≤ s - 1 →
      ∃ i : Fin n,
        (L i).1 * (a : Real) - (L i).2.1 * ((s - a : Nat) : Real) + (L i).2.2 = 0) :
    s - 1 ≤ n - d := by
  classical
  set A : Finset Nat := Finset.Icc 1 (s - 1) with hA
  have hAcard : A.card = s - 1 := by
    rw [hA, Nat.card_Icc]
    omega
  set F : Finset (Fin n) := Finset.univ.filter (fun i => (L i).1 ≠ -((L i).2.1)) with hF
  have hFcard : F.card = n - d := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i => (L i).1 ≠ -((L i).2.1))
    have hneg : (Finset.univ.filter (fun i : Fin n => ¬ (L i).1 ≠ -((L i).2.1))).card = d := by
      have hcongr : (Finset.univ.filter (fun i : Fin n => ¬ (L i).1 ≠ -((L i).2.1)))
          = (Finset.univ.filter (fun i : Fin n => (L i).1 = -((L i).2.1))) := by
        apply Finset.filter_congr
        intro i _
        simp
      rw [hcongr, hd]
    have huniv : (Finset.univ : Finset (Fin n)).card = n := by
      rw [Finset.card_univ, Fintype.card_fin]
    rw [hneg, huniv] at hsplit
    have hFdef : F = Finset.univ.filter (fun i => (L i).1 ≠ -((L i).2.1)) := rfl
    rw [hFdef]
    omega
  have hex : ∀ a : Nat, ∃ i : Fin n,
      (a ∈ A →
        (L i).1 * (a : Real) - (L i).2.1 * ((s - a : Nat) : Real) + (L i).2.2 = 0) := by
    intro a
    by_cases ha : a ∈ A
    · have h1 : 0 < a := by rw [hA, Finset.mem_Icc] at ha; omega
      have h2 : a ≤ s - 1 := by rw [hA, Finset.mem_Icc] at ha; omega
      obtain ⟨i, hi⟩ := hcov a h1 h2
      exact ⟨i, fun _ => hi⟩
    · exact ⟨⟨0, hn⟩, fun h => absurd h ha⟩
  let f : Nat → Fin n := fun a => Classical.choose (hex a)
  have hf : ∀ a, a ∈ A →
      (L (f a)).1 * (a : Real) - (L (f a)).2.1 * ((s - a : Nat) : Real) + (L (f a)).2.2 = 0 :=
    fun a ha => Classical.choose_spec (hex a) ha
  have hmem : ∀ a ∈ A, f a ∈ F := by
    intro a ha
    rw [hF, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hPQ
    have heq := hf a ha
    have hle : a ≤ s := by rw [hA, Finset.mem_Icc] at ha; omega
    have hcast : ((s - a : Nat) : Real) = (s : Real) - (a : Real) := by
      rw [Nat.cast_sub hle]
    have hQs : (L (f a)).2.1 * (s : Real) = (L (f a)).2.2 := by
      rw [hcast, hPQ] at heq
      linarith
    exact hnot (f a) hPQ hQs
  have hinj : ∀ a ∈ A, ∀ a' ∈ A, f a = f a' → a = a' := by
    intro a ha a' ha' hff
    have h1 := hf a ha
    have h2 := hf a' ha'
    rw [← hff] at h2
    exact hone (f a) a a' h1 h2
  have hcard := Finset.card_le_card_of_injOn (f := f) hmem hinj
  rw [hAcard, hFcard] at hcard
  exact hcard
-- simp.AI include end: diag_bound

theorem diag_forced (n d s : Nat) (hs : 2 ≤ s) (hs2 : s ≤ n + 1)
    (L : Fin n → Real × Real × Real)
    (hd : (Finset.univ.filter (fun i : Fin n => (L i).1 = -((L i).2.1))).card = d)
    (hone : ∀ (i : Fin n) (a a' : Nat),
      (L i).1 * (a : Real) - (L i).2.1 * ((s - a : Nat) : Real) + (L i).2.2 = 0 →
      (L i).1 * (a' : Real) - (L i).2.1 * ((s - a' : Nat) : Real) + (L i).2.2 = 0 → a = a')
    (hcov : ∀ a : Nat, 0 < a → a ≤ s - 1 →
      ∃ i : Fin n,
        (L i).1 * (a : Real) - (L i).2.1 * ((s - a : Nat) : Real) + (L i).2.2 = 0)
    (hle : n - d + 2 ≤ s) :
    ∃ i : Fin n, (L i).1 = -((L i).2.1) ∧ (L i).2.1 * (s : Real) = (L i).2.2 := by
  classical
  by_contra hcon
  have hnot : ∀ i : Fin n, (L i).1 = -((L i).2.1) →
      (L i).2.1 * (s : Real) ≠ (L i).2.2 := by
    intro i hPQ hC
    exact hcon ⟨i, hPQ, hC⟩
  have hn : 0 < n := by omega
  have hkey := diag_bound n d s hn (by omega) hs2 L hd hnot hone hcov
  omega
