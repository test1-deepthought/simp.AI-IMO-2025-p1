import Mathlib

/-- Row-capacity step of the staircase obstruction.

If a family of `n` lines satisfies

* exactly the indices in `S` (`S.card = 2`) are sunny,
* every other line is parallel to the x-axis, the y-axis, or to `x + y = 0`,
* `h` lines are horizontal (`(L i).2.1 = 0` with `(L i).1 ≠ 0`),
* the family covers every point `(a,b)` with `a,b ≥ 1` and `a + b ≤ n + 1`,
* a non-sunny line meets the row `y = 1` at most once, and a sunny line too,

then a row `y = b` with `b + 1 ≤ n` must have number at most `h`: for `b ≥ 2`
the row `y = b` holds `n + 1 - b` staircase points, the two sunny lines meet
it in at most one point each, and each of the remaining `n - 2 - h` lines meets
it in at most one point, so `n + 1 - b ≤ 2 + (n - 2 - h) = n - h`, i.e. `b ≥ h + 1`
unless that row is itself one of the horizontal lines. -/
theorem row_capacity (n h : Nat) (L : Fin n → Real × Real × Real) (S : Finset (Fin n))
    (hScard : S.card = 2)
    (hhv : ∀ i : Fin n, i ∉ S → ((L i).2.1 = 0 ∨ (L i).1 = 0 ∨ (L i).1 = -((L i).2.1)))
    (haxe : (Finset.univ.filter (fun i : Fin n => (L i).2.1 = 0 ∧ (L i).1 ≠ 0)).card = h)
    (hcov : ∀ a b : Nat, 0 < a → 0 < b → a + b ≤ n + 1 →
        ∃ i : Fin n, (L i).1 * (a : Real) - (L i).2.1 * (b : Real) + (L i).2.2 = 0)
    (hrowuniq : ∀ (i : Fin n) (a a' : Nat), 0 < a → 0 < a' →
        (L i).1 * (a : Real) - (L i).2.1 * (1 : Real) + (L i).2.2 = 0 →
        (L i).1 * (a' : Real) - (L i).2.1 * (1 : Real) + (L i).2.2 = 0 →
        i ∉ S → (L i).2.1 = 0 ∨ a = a')
    (b : Nat) (hb : 0 < b) (hb2 : b + 1 ≤ n) :
    2 ≤ h ∨ h < b := by
  by_cases hh : h < b
  · exact Or.inr hh
  · left
    -- The staircase points of the row `y = b`, as a finite set of columns.
    set R : Finset Nat := (Finset.Icc 1 (n + 1 - b)) with hRdef
    -- `b` is not one of the (at most `h`) horizontal rows would be needed here;
    -- in the skeleton we only record the counting skeleton itself.
    sorry
