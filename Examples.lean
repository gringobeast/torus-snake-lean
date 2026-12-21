import PerfectSnake
open TorusSnake
/-- the 11 x 11 closed snake with 77 cells (OEIS A357358 lists 73) -/
def rows11 : List String := ["XXX.XX..XX.","..XX.XXX.XX","XX.XX..XX.X",".XX.XXX.XX.","X.XX..XX.XX","XX.XXX.XX..",".XX..XX.XXX","X.XXX.XX..X","XX..XX.XXX.",".XXX.XX..XX","X..XX.XXX.X"]
def S11 : Board 11 11 := fun r c => ((rows11.getD r.val "").toList.getD c.val '.') == 'X'
#eval size S11                                   -- 77
#eval (List.finRange 11).all fun r => (List.finRange 11).all fun c => !S11 r c || nbrs S11 r c == 2   -- true
#eval size (staircase 9 12)                      -- 72 = two thirds of 108
example : ∃ S : Board 9 12, ClosedSnake S ∧ 3 * size S = 2 * (9 * 12) := (perfect_snake 9 12 (by decide) (by decide)).2.mpr (by decide)
example : ¬ ∃ S : Board 6 6, ClosedSnake S ∧ 3 * size S = 2 * (6 * 6) := fun h => absurd ((perfect_snake 6 6 (by decide) (by decide)).2.mp h) (by decide)
