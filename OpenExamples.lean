import OpenSnake
open TorusSnake
/-- The open snake from the proof, drawn as text; `o` marks its two ends. -/
def drawCut (n : Nat) : String := "\n".intercalate ((List.finRange n).map fun r =>
  String.ofList ((List.finRange n).map fun c => if cut n r c then (if nbrs (cut n) r c == 1 then 'o' else '#') else '.'))
#eval IO.println (drawCut 11)
#eval [5, 8, 11, 14, 17].map fun n => (n, size (cut n), n * (2 * n - 1) / 3 - 1)
-- exactly two ends, all other cells have two neighbours
#eval [5, 8, 11, 14, 17].map fun n =>
  let d := (List.finRange n).flatMap fun r => (List.finRange n).filterMap fun c => if cut n r c then some (nbrs (cut n) r c) else none
  (d.count 1, d.count 2 + 2 == d.length)
/-- `a(11) = 76` in A357359. -/
example : (∀ S : Board 11 11, OpenSnake S → size S ≤ 76) ∧ ∃ S : Board 11 11, OpenSnake S ∧ size S = 76 := by
  obtain ⟨h1, S, h2, h3⟩ := open_formula 11 (by omega) (by omega)
  exact ⟨fun S h => by have := h1 S h; omega, S, h2, by omega⟩
