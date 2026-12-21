import SquareFormula
open TorusSnake
/-- The diagonal snake drawn as text. -/
def draw (n : Nat) : String := "\n".intercalate ((List.finRange n).map fun r =>
  String.ofList ((List.finRange n).map fun c => if diagonal n r c then '#' else '.'))
#eval IO.println (draw 11)
#eval [5, 8, 11, 14, 17].map fun n => (n, size (diagonal n), n * (2 * n - 1) / 3)
-- every snake cell has exactly two snake neighbours
#eval [5, 8, 11, 14, 17].map fun n => (List.finRange n).all fun r => (List.finRange n).all fun c =>
  !diagonal n r c || nbrs (diagonal n) r c == 2
/-- `a(11) = 77` in A357358. -/
example : (∀ S : Board 11 11, ClosedSnake S → size S ≤ 77) ∧ ∃ S : Board 11 11, ClosedSnake S ∧ size S = 77 := by
  obtain ⟨h1, S, h2, h3⟩ := square_formula 11 (by omega) (by omega)
  exact ⟨fun S h => by have := h1 S h; omega, S, h2, by omega⟩
