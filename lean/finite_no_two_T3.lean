import Mathlib

/-- The six points of T_3, indexed 0,...,5. -/
def allLines : List (Finset (Fin 6) × Bool) := [
  (({0,1,2} : Finset (Fin 6)), false),
  (({0,3,5} : Finset (Fin 6)), false),
  (({1,4} : Finset (Fin 6)), false),
  (({3,4} : Finset (Fin 6)), false),
  (({1,3} : Finset (Fin 6)), false),
  (({2,4,5} : Finset (Fin 6)), false),
  (({0,4} : Finset (Fin 6)), true),
  (({1,5} : Finset (Fin 6)), true),
  (({2,3} : Finset (Fin 6)), true),
  (({0} : Finset (Fin 6)), false), (({1} : Finset (Fin 6)), false),
  (({2} : Finset (Fin 6)), false), (({3} : Finset (Fin 6)), false),
  (({4} : Finset (Fin 6)), false), (({5} : Finset (Fin 6)), false),
  (({0} : Finset (Fin 6)), true), (({1} : Finset (Fin 6)), true),
  (({2} : Finset (Fin 6)), true), (({3} : Finset (Fin 6)), true),
  (({4} : Finset (Fin 6)), true), (({5} : Finset (Fin 6)), true)
]

/-- A triple is bad when it consists of three distinct abstract lines, covers all six
points, and has exactly two sunny lines. -/
def badTriple (l1 l2 l3 : Finset (Fin 6) × Bool) : Bool :=
  decide (l1 ≠ l2 ∧ l1 ≠ l3 ∧ l2 ≠ l3 ∧
    l1.1 ∪ l2.1 ∪ l3.1 = Finset.univ ∧
    [l1.2, l2.2, l3.2].count true = 2)

/-- Exhaustive check that no bad triple occurs. -/
def checkNoTwoSunny : Bool :=
  allLines.all fun l1 => allLines.all fun l2 => allLines.all fun l3 =>
    !(badTriple l1 l2 l3)

theorem finite_no_two_T3 : checkNoTwoSunny = true := by
  decide
