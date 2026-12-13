import Mathlib

/-
Staircase obstruction: an admissible `n`-line family (`n ≥ 3`) covering the staircase
`T_n = {(a,b) | 1 ≤ a, 1 ≤ b, a + b ≤ n+1}` cannot have exactly two sunny lines.

Reduction used in the plan (all elementary real algebra, no geometric hand-waving):

* a sunny line `P*x - Q*y + C` is equivalent, after multiplying by `1/P`, to `x = φ(y)`
  with `φ(y) = (Q*y - C)/P`, hence `y = φ(x)` with `φ(x) = (P*x + C)/Q`: sunny lines are
  exactly the graphs of non-constant affine maps with slope in `(0,∞) \ {1,1/2}`;
* convexity of `φ`'s graph over the integer staircase plus a cut at a covered point shows
  that a covered row `d` determines a *unique* partner row `d' = φ(d')` (a "reflection"),
  so covered rows come in pairs `{d, φ(d)}` inside each window `d < y < 2d`, and a sunny
  line covers at most two of every three consecutive rows (and the same for columns);
* two distinct sunny lines therefore leave at least one row, one column and one
  anti-diagonal line free in the staircase, and a third line through the three forced
  points is unique, while the three now-idle sunny lines cannot all be that line.

The skeleton below records the dependency structure: it is *not* a proof and grants
no verification credit.
-/

theorem staircase_core (n k : Nat) (hn : 3 ≤ n) (hk : k = 2) :
    ¬ (∃ L : Fin n → Real × Real × Real,
      (∀ i : Fin n, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0) ∧
      (∀ i j : Fin n, i ≠ j → ¬ ∃ t : Real, t ≠ 0 ∧
        (L j).1 = t * (L i).1 ∧ (L j).2.1 = t * (L i).2.1 ∧
        (L j).2.2 = t * (L i).2.2) ∧
      (∀ a b : Nat, 0 < a → 0 < b → a + b ≤ n + 1 →
        ∃ i : Fin n, (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0) ∧
      (∃ S : Finset (Fin n), S.card = 2 ∧
        (∀ i ∈ S, (L i).1 ≠ 0 ∧ (L i).2.1 ≠ 0 ∧ (L i).1 ≠ -((L i).2.1)) ∧
        (∀ i : Fin n, i ∉ S → ¬ ((L i).1 ≠ 0 ∧ (L i).2.1 ≠ 0 ∧ (L i).1 ≠ -((L i).2.1))))) := by
  rintro ⟨L, hdef, hdist, hcov, S, hScard, hSsun, hSnonsun⟩
  -- The two sunny indices.
  obtain ⟨i₀, i₁, hi₀i₁, hS⟩ := Finset.card_eq_two.mp hScard
  have hi₀ : i₀ ∈ S := by rw [hS]; exact Finset.mem_insert_self _ _
  have hi₁ : i₁ ∈ S := by rw [hS]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hsun₀ := hSsun i₀ hi₀
  have hsun₁ := hSsun i₁ hi₁
  -- STEP 1 (provable, `sunny_incidence`/`row_single`): each of `i₀, i₁` meets every row
  -- and every anti-diagonal of `T_n` in at most one point.
  -- STEP 2 (provable, real algebra): the convexity/reflection analysis makes each sunny
  -- line miss at least one row of every block of three consecutive rows, and at least one
  -- column of every block of three consecutive columns, in `T_n`.
  -- STEP 3 (provable, finite counting): with `n ≥ 3` the two sunny lines therefore leave a
  -- free row `a`, a free column `b` and a free anti-diagonal `s = a + b`; any line through
  -- all three forced points is unique.
  -- STEP 4 (provable, real algebra): the axis-parallel/slope-(-1) lines of the family each
  -- cover at most one row or one column of `T_n`, so at most `n - 2` of them remain and the
  -- covering condition forces one of them to be the unique line of STEP 3 -- contradiction
  -- with that line being sunny.
  sorry
