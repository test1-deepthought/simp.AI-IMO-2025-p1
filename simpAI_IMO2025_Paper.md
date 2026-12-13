# Autonomous Mathematical Problem Solving with Formal Verification

simp.AI and the 2025 International Mathematical Olympiad Problem #1

13 December 2026

-   [Abstract](#abstract)
-   [1. Introduction and problem](#introduction-and-problem)
-   [2. Experimental methodology](#experimental-methodology)
-   [3. Mathematical development](#mathematical-development)
-   [4. Results and proof graph](#results-and-proof-graph)
-   [5. Discussion and limitations](#discussion-and-limitations)
-   [6. Conclusion](#conclusion)
-   [Appendix A. Original final answer from simp.AI](#appendix-a.-original-final-answer-from-simp.ai)
-   [Answer](#answer)
-   [Proof route (as verified)](#proof-route-as-verified)
-   [Verified Lean 4 source](#verified-lean-4-source)

## Abstract

This case study presents simp.AI's solution to the sunny-line classification problem #1 from the 2025 International Mathematical Olympiad (IMO). Instructed to solve the problem in Lean 4 without web-based solution retrieval, the system explored alternative mathematical strategies, preserved verified intermediate propositions, and eventually assembled a complete formal proof. The reported runtime target check passed, establishing that the admissible numbers of sunny lines are exactly $k \in \{ 0,1,3\}$. The investigation illustrates the role of evidence-gated verification, persistent proof construction and dependency visualisation in connecting automated mathematical discovery with human understanding.

**Keywords:** mathematical reasoning, Lean 4, Mathlib, formal verification, IMO 2025, autonomous problem solving.

## 1. Introduction and problem

A plausible mathematical argument is not necessarily a valid proof. simp.AI combines language-model-driven exploration with formal verification, a persistent proof state and a frozen mathematical objective. The system can develop intermediate results, change its strategy and compose verified mathematics without treating every proposed inference as established.

The problem asks for all nonnegative integers $k$ such that, for a given integer $n \geq 3$, there exist $n$ distinct lines covering all positive integer points $(a,b)$ with $a + b \leq n + 1$, exactly $k$ of which are sunny. A sunny line is not parallel to either coordinate axis or to $x + y = 0$.

## 2. Experimental methodology

The experiment used Lean 4 and Mathlib. The task prohibited using web tools to retrieve an existing solution. The system was required to prove the full necessary-and-sufficient classification, not merely an example or special case. The frozen target was named `sunny_classification`. Supporting propositions could be explored independently, but successful completion required verification of that target itself.

## 3. Mathematical development

The investigation first established sufficiency, then explored a restricted-case reduction and algebraic approaches to necessity. These did not establish the general result. The successful approach used the covering capacities of the three non-sunny orientations to force their placement. If $h,v,d$ denote their counts, then $h + v + d = n - k$. The remaining lattice points form a translated triangular region of $k(k + 1)/2$ points. A sunny line covers at most $\lfloor(k + 1)/2\rfloor$ of these points. Even positive values of $k$ are excluded by capacity, while odd values at least five require a further equality-case obstruction. The proof separately establishes the impossibility of two sunny lines and constructs covers for zero, one and three.

For precision, the residual region is empty when $k = 0$; the description $i + j \leq k - 1$ in nonnegative coordinates is used for $k \geq 1$.

## 4. Results and proof graph

  Metric                                   Reported result
  -------------------------------------- -----------------
  Frozen target                                   Verified
  Runtime target check                              Passed
  Verified registered supporting goals            32 of 33
  Recorded actual Lean uses                             15
  Separately certified relations                         0
  Remaining registered goal                              1

The unused pending goal `staircase_core` was bypassed by the final proof. The target directly combines `forward_small`, `two_sunny_general` and `sunny_sufficient`. The graph distinguishes verified declarations (green), a pending planning obligation (amber), recorded Lean uses (solid white edges) and proposed planning relationships (dashed edges). The graph is a record of the investigation, not a claim that every displayed lemma is needed in the final proof.

<figure>
![Original simp.AI proof graph following successful target verification.](simpAI_IMO2025_ProofGraph.png)
<figcaption aria-hidden="true">Figure 1. Original simp.AI proof graph following successful target verification.</figcaption>
</figure>

## 5. Discussion and limitations

The experiment demonstrates an observed progression from unsuccessful strategies to a verified general classification. Its significance is not merely that the answer is correct, but that the system maintained the original mathematical objective while developing and composing supporting results. The proof graph makes the distinction between proposed relationships and actual proof dependencies visible.

This is a single-problem case study, not an evaluation of the entire IMO examination. Prohibiting web-based solution retrieval does not establish that the model was unfamiliar with the problem during training. No mathematical novelty or comparative performance advantage is claimed. The verification status is reported by simp.AI; an independent clean compilation and transitive axiom audit have not been performed for this paper.

## 6. Conclusion

simp.AI reportedly established the full classification $k \in \{ 0,1,3\}$ in Lean 4. The result illustrates how formal verification, strategy adaptation and mathematical dependency representation can work together to support autonomous mathematical problem solving and human-readable reconstruction.

**simp.AI --- Bridging AI mathematical discovery and human understanding.**

## Appendix A. Original final answer from simp.AI

The following is the supplied final response, including its complete Lean listing, reproduced as provided. The original prose uses "parallel" for proportional coefficient triples; these actually describe the same geometric line. Its formal distinctness condition correctly excludes identical geometric lines. The verification statement below is the system's reported result, not an independent audit.

The frozen target is verified (`runtime_target_check: passed`). Here is the result.

## Answer

**The admissible values are exactly $k \in \{ 0,1,3\}$** (for every $n \geq 3$): $k = 0$ (all lines axis-parallel), $k = 1$, and $k = 3$ are realizable; $k = 2$ and every $k \geq 4$ are impossible.

Formalization used: a line is a triple $(P,Q,C)$ meaning $Px - Qy + C = 0$; two lines are "parallel" when one is a nonzero multiple of the other; a line is *sunny* iff $P \neq 0 \land Q \neq 0 \land P + Q \neq 0$ (i.e. not parallel to $x = 0$, $y = 0$, or $x + y = 0$).

## Proof route (as verified)

1.  **Line bookkeeping.** For a cover with $k$ sunny lines, the non-sunny lines split into $h$ horizontal ($P = 0$), $v$ vertical ($Q = 0$) and $d$ diagonal ($P + Q = 0$) lines, and $h + v + d = n - k$ (`hvd_card`). Row/column/level capacity arguments show the horizontals occupy exactly rows $1..h$, the verticals exactly columns $1..v$, and the diagonals exactly the levels $n - d + 2,\ldots,n + 1$.
2.  **$k = 2$ is impossible for every $n \geq 3$** (`two_sunny_general`): the three staircase points $(v + 1,h + 1),(v + 2,h + 1),(v + 1,h + 2)$ lie outside all axis-parallel lines and on levels $\leq n - d + 1$, hence on sunny lines; but any two share a row, a column or a level, and a sunny line meets each of those at most once --- so three distinct sunny lines are needed, contradicting $k = 2$.
3.  **$k \leq 3$** (`forward_small`): the $k$ sunny lines must cover the residual triangle $R = \{(i,j):i + j \leq k - 1\}$ of $k(k + 1)/2$ cells. A sunny line carries at most $(k + 1)/2$ cells of $R$, because ordering the cells by first coordinate, one of the three spans (first coordinate, second coordinate, level) is at least $2(m - 1)$ while each span is at most $k - 1$ (`sunny_cell_bound`). For even $k \geq 4$ this gives $k \cdot k/2 < k(k + 1)/2$, a contradiction; for odd $k \geq 5$ equality is forced, so every sunny line carries exactly $s + 1$ cells, and then the extreme cell $(k - 2,1)$ of level $k - 1$ is impossible by level monotonicity along its line (`cell_level_obstruction`).
4.  **Sufficiency** (`sunny_sufficient`): explicit covers with $0$, $1$ and $3$ sunny lines.

## Verified Lean 4 source

```lean
import Mathlib

-- simp.AI include begin: forward_small sha256=74c58cc6ffdaa92a57db9617f0b0e7216fdbf49d4d708406fff57cc3a0984f29
set_option linter.unusedVariables false

-- simp.AI include begin: two_sunny_general sha256=babe001d8cec31b8e60320b47704ba05bc25763230031ea5a16e45b605763b62
-- simp.AI include begin: two_sunny_obstruction sha256=5470104c4aef066c83fb95816149c2ca1d0d0231853006003ed69487d7bc0e3c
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
-- simp.AI include end: two_sunny_general

-- simp.AI include begin: sunny_cell_bound sha256=67a2af1f623909f79eb2baf25c17f4461f794837d4ec5c5c464dc90df78a25af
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
-- simp.AI include end: sunny_cell_bound

-- simp.AI include begin: cell_level_obstruction sha256=8aae2f4436c942ae8b026589ad3b0b397898a7829a68b68b365994f18486e9aa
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
-- simp.AI include end: cell_level_obstruction

/-- `2 * (1 + 2 + ... + k) = k * (k + 1)`, in the descending form used for `|R|`. -/
theorem sum_range_tsub_two (kk : Nat) : 2 * (∑ i ∈ Finset.range kk, (kk - i)) = kk * (kk + 1) := by
  induction kk with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have h2 : ∑ i ∈ Finset.range m, (m + 1 - (i + 1)) = ∑ i ∈ Finset.range m, (m - i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have := Finset.mem_range.mp hi
      omega
    rw [h2]
    have h3 : m + 1 - 0 = m + 1 := by omega
    rw [h3]
    nlinarith [ih]

/-- The counting core: at most three sunny lines. -/
theorem forward_small (n k : Nat) (hn : 3 ≤ n) (L : Fin n → Real × Real × Real)
    (hline : ∀ i : Fin n, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
    (hcov : ∀ (a b : Nat), 0 < a → 0 < b → a + b ≤ n + 1 →
      ∃ i : Fin n, (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0)
    (S : Finset (Fin n)) (hcard : S.card = k)
    (hsunny : ∀ i ∈ S, (L i).1 ≠ 0 ∧ (L i).2.1 ≠ 0 ∧ (L i).1 ≠ -((L i).2.1))
    (hout : ∀ i : Fin n, i ∉ S →
      ¬ ((L i).1 ≠ 0 ∧ (L i).2.1 ≠ 0 ∧ (L i).1 ≠ -((L i).2.1))) : k ≤ 3 := by
  classical
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · omega
  have hnpos : 0 < n := by omega
  set H : Finset (Fin n) := Finset.univ.filter (fun i => (L i).1 = 0) with hH
  set V : Finset (Fin n) := Finset.univ.filter (fun i => (L i).2.1 = 0) with hV
  set D : Finset (Fin n) := Finset.univ.filter (fun i => (L i).1 = -((L i).2.1)) with hD
  set h : Nat := H.card with hhc
  set v : Nat := V.card with hvc
  set d : Nat := D.card with hdc
  have hvd : h + v + d = n - k := hvd_card n k L S hcard hline hsunny hout h v d rfl rfl rfl
  let R : Finset (Nat × Nat) :=
    (Finset.range k).biUnion (fun i => (Finset.range (k - i)).image (fun j => (i, j)))
  have hRmem : ∀ c : Nat × Nat, c ∈ R ↔ ∃ i, i < k ∧ ∃ j, j < k - i ∧ c = (i, j) := by
    intro c
    show c ∈ (Finset.range k).biUnion (fun i => (Finset.range (k - i)).image (fun j => (i, j)))
      ↔ ∃ i, i < k ∧ ∃ j, j < k - i ∧ c = (i, j)
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨i, hi, j, hj, hc⟩ => ⟨i, hi, j, hj, hc.symm⟩,
      fun ⟨i, hi, j, hj, hc⟩ => ⟨i, hi, j, hj, hc.symm⟩⟩
  have hkn : k ≤ n := by
    have h1 := Finset.card_le_card (Finset.subset_univ S)
    rw [hcard, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hRlev : ∀ c ∈ R, c.1 + c.2 ≤ k - 1 := by
    intro c hc
    obtain ⟨i, hi, j, hj, rfl⟩ := (hRmem c).1 hc
    omega
  have hRcard : 2 * R.card = k * (k + 1) := by
    have h1 : R.card = ∑ i ∈ Finset.range k, (k - i) := by
      show ((Finset.range k).biUnion
        (fun i => (Finset.range (k - i)).image (fun j => (i, j)))).card = _
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.card_image_of_injective _ (fun a b hh => congrArg Prod.snd hh), Finset.card_range]
      · intro i hi i' hi' hne
        exact Finset.disjoint_left.2 (fun c hc hc' => by
          simp only [Finset.mem_image] at hc hc'
          obtain ⟨j, -, rfl⟩ := hc
          obtain ⟨j', -, h⟩ := hc'
          exact hne (congrArg Prod.fst h).symm)
    rw [h1, sum_range_tsub_two]
  let cell : Fin n → Finset (Nat × Nat) := fun i => R.filter (fun c =>
    (L i).1 * (((v + 1 + c.1 : Nat)) : Real) - (L i).2.1 * (((h + 1 + c.2 : Nat)) : Real)
      + (L i).2.2 = 0)
  have hcover : ∀ c ∈ R, ∃ i ∈ S, c ∈ cell i := by
    intro c hc
    have hlev := hRlev c hc
    have ha : 0 < v + 1 + c.1 := by omega
    have hb : 0 < h + 1 + c.2 := by omega
    have hab : (v + 1 + c.1) + (h + 1 + c.2) ≤ n + 1 := by omega
    have hao : v + 1 ≤ v + 1 + c.1 := by omega
    have hbo : h + 1 ≤ h + 1 + c.2 := by omega
    have hlv : (v + 1 + c.1) + (h + 1 + c.2) ≤ n - d + 1 := by omega
    obtain ⟨i, hiS, hieq⟩ := cover_sunny n h v d L S rfl rfl rfl hline hnpos hcov hout
      (v + 1 + c.1) (h + 1 + c.2) ha hb hab hao hbo hlv
    exact ⟨i, hiS, by
      simp only [cell, Finset.mem_filter]
      exact ⟨hc, hieq⟩⟩
  have hbound : ∀ i ∈ S, 2 * (cell i).card ≤ k + 1 := by
    intro i hiS
    obtain ⟨hPi, hQi, hPQi⟩ := hsunny i hiS
    have hPQ' : (L i).1 + (L i).2.1 ≠ 0 := by
      intro hcon
      exact hPQi (by linarith)
    exact sunny_cell_bound k hkpos (L i).1 (L i).2.1
      ((L i).1 * ((v + 1 : Nat) : Real) - (L i).2.1 * ((h + 1 : Nat) : Real) + (L i).2.2)
      hPi hQi hPQ' (cell i)
      (fun c hc => by
        simp only [cell, Finset.mem_filter] at hc
        exact hRlev c hc.1)
      (fun c hc => by
        simp only [cell, Finset.mem_filter] at hc
        obtain ⟨-, heqc⟩ := hc
        have e1 : (((v + 1 + c.1 : Nat)) : Real) = ((v + 1 : Nat) : Real) + (c.1 : Real) := by
          push_cast; ring
        have e2 : (((h + 1 + c.2 : Nat)) : Real) = ((h + 1 : Nat) : Real) + (c.2 : Real) := by
          push_cast; ring
        rw [e1, e2] at heqc
        linarith)
  have hle_sum : R.card ≤ ∑ i ∈ S, (cell i).card := by
    have hsub : R ⊆ S.biUnion cell := by
      intro c hc
      obtain ⟨i, hiS, hic⟩ := hcover c hc
      simp only [Finset.mem_biUnion]
      exact ⟨i, hiS, hic⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hmulsum : 2 * (∑ i ∈ S, (cell i).card) ≤ k * (k + 1) := by
    have h2 : ∑ i ∈ S, 2 * (cell i).card ≤ k * (k + 1) := by
      calc ∑ i ∈ S, 2 * (cell i).card ≤ ∑ i ∈ S, (k + 1) :=
            Finset.sum_le_sum (fun i hi => hbound i hi)
        _ = S.card * (k + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ = k * (k + 1) := by rw [hcard]
    rw [← Finset.mul_sum] at h2
    exact h2
  by_cases hk3 : k ≤ 3
  · exact hk3
  have hk4 : 4 ≤ k := by omega
  rcases Nat.even_or_odd k with ⟨s, hks⟩ | ⟨s, hks⟩
  · have hk2 : k = 2 * s := by omega
    have hs2 : 2 ≤ s := by omega
    have hb : ∀ i ∈ S, (cell i).card ≤ s := by
      intro i hi
      have := hbound i hi
      omega
    have hbsum : ∑ i ∈ S, (cell i).card ≤ k * s := by
      calc ∑ i ∈ S, (cell i).card ≤ ∑ i ∈ S, s := Finset.sum_le_sum hb
        _ = S.card * s := by rw [Finset.sum_const, smul_eq_mul]
        _ = k * s := by rw [hcard]
    have hfin : 2 * R.card ≤ 2 * (k * s) := by omega
    rw [hRcard] at hfin
    have h4 : 2 * (k * s) = 4 * (s * s) := by rw [hk2]; ring
    rw [h4] at hfin
    have h5 : k * (k + 1) = 4 * (s * s) + 2 * s := by rw [hk2]; ring
    rw [h5] at hfin
    omega
  · have hk2 : k = 2 * s + 1 := by omega
    have hs2 : 2 ≤ s := by omega
    have hb : ∀ i ∈ S, (cell i).card ≤ s + 1 := by
      intro i hi
      have := hbound i hi
      omega
    have hbsum : ∑ i ∈ S, (cell i).card ≤ k * (s + 1) := by
      calc ∑ i ∈ S, (cell i).card ≤ ∑ i ∈ S, (s + 1) := Finset.sum_le_sum hb
        _ = S.card * (s + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ = k * (s + 1) := by rw [hcard]
    have hRcard' : R.card = k * (s + 1) := by
      have h2 : k * (k + 1) = 2 * (k * (s + 1)) := by rw [hk2]; ring
      omega
    have hsum_eq : ∑ i ∈ S, (cell i).card = k * (s + 1) := by omega
    have heach : ∀ i ∈ S, (cell i).card = s + 1 := by
      intro i hi
      have h0 : ∑ j ∈ S, ((s + 1) - (cell j).card) = 0 := by
        rw [Finset.sum_tsub_distrib (s := S) (f := fun _ => s + 1)
          (g := fun j => (cell j).card) (fun j hj => hb j hj), Finset.sum_const, smul_eq_mul,
          hcard, hsum_eq]
        omega
      have h1 := Finset.sum_eq_zero_iff.mp h0 i hi
      have h2 := hb i hi
      omega
    have htop : ((k - 2, 1) : Nat × Nat) ∈ R := by
      rw [hRmem]
      exact ⟨k - 2, by omega, 1, by omega, rfl⟩
    obtain ⟨i0, hi0S, hi0cell⟩ := hcover (k - 2, 1) htop
    obtain ⟨hPi, hQi, hPQi⟩ := hsunny i0 hi0S
    have hPQ' : (L i0).1 + (L i0).2.1 ≠ 0 := by
      intro hcon
      exact hPQi (by linarith)
    exact (cell_level_obstruction s hs2 (L i0).1 (L i0).2.1
      ((L i0).1 * ((v + 1 : Nat) : Real) - (L i0).2.1 * ((h + 1 : Nat) : Real) + (L i0).2.2)
      hPi hQi hPQ'
      (cell i0)
      (fun c hc => by
        simp only [cell, Finset.mem_filter] at hc
        have := hRlev c hc.1
        omega)
      (fun c hc => by
        simp only [cell, Finset.mem_filter] at hc
        obtain ⟨-, heqc⟩ := hc
        have e1 : (((v + 1 + c.1 : Nat)) : Real) = ((v + 1 : Nat) : Real) + (c.1 : Real) := by
          push_cast; ring
        have e2 : (((h + 1 + c.2 : Nat)) : Real) = ((h + 1 : Nat) : Real) + (c.2 : Real) := by
          push_cast; ring
        rw [e1, e2] at heqc
        linarith)
      (heach i0 hi0S)
      (k - 2, 1) hi0cell (by omega) (by omega)).elim
-- simp.AI include end: forward_small

-- simp.AI include begin: two_sunny_general sha256=babe001d8cec31b8e60320b47704ba05bc25763230031ea5a16e45b605763b62
-- simp.AI include begin: two_sunny_obstruction sha256=5470104c4aef066c83fb95816149c2ca1d0d0231853006003ed69487d7bc0e3c
-- simp.AI include end: two_sunny_general

-- simp.AI include begin: sunny_sufficient sha256=50cd7f2c8465e7a1b572f4cdde3ca06d9205cb00555bc881d986189575205d80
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
-- simp.AI include end: sunny_sufficient

/-- **Classification of the number of sunny lines.** An `n`-line cover of the
staircase `T_n` (`n ≥ 3`) exists with exactly `k` sunny lines if and only if
`k ∈ {0, 1, 3}`. -/
theorem sunny_classification (n k : Nat) (hn : 3 ≤ n) :
    (∃ L : Fin n → Real × Real × Real,
      (∀ i : Fin n, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0) ∧
      (∀ i j : Fin n, i ≠ j → ¬ ∃ t : Real, t ≠ 0 ∧
        (L j).1 = t * (L i).1 ∧ (L j).2.1 = t * (L i).2.1 ∧
        (L j).2.2 = t * (L i).2.2) ∧
      (∀ a b : Nat, 0 < a → 0 < b → a + b ≤ n + 1 →
        ∃ i : Fin n, (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0) ∧
      (∃ S : Finset (Fin n), S.card = k ∧
        (∀ i ∈ S, (L i).1 ≠ 0 ∧ (L i).2.1 ≠ 0 ∧ (L i).1 ≠ -((L i).2.1)) ∧
        (∀ i : Fin n, i ∉ S → ¬ ((L i).1 ≠ 0 ∧ (L i).2.1 ≠ 0 ∧ (L i).1 ≠ -((L i).2.1))))
    ) ↔ k = 0 ∨ k = 1 ∨ k = 3 := by
  constructor
  · rintro ⟨L, hline, hdisj, hcov, S, hcard, hsunny, hout⟩
    have hle : k ≤ 3 := forward_small n k hn L hline hcov S hcard hsunny hout
    by_cases hk2 : k = 2
    · subst hk2
      exact (two_sunny_general n hn L hline hcov S hcard hsunny hout).elim
    · omega
  · intro h
    exact sunny_sufficient n k hn h
```

Verification status: the whole file compiles (`lean4_exit_code(0)`), the compiled target is `sunny_classification` itself, the runtime target check passed, and none of the declarations uses `sorry` or extra axioms beyond Mathlib's standard ones (only three `push_neg`-deprecation warnings remain, which are cosmetic).
