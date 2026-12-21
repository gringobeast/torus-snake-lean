# Machine-checked proofs: longest closed snakes on a board with wrapped edges

![Closed snake with 77 cells on the 11 x 11 board with wrapped edges](snake-11x11-77.png)

`SquareFormula.lean` proves, for n = 5, 8, 11, 14, ... (every n >= 5 with n = 2 mod 3):
- the longest closed snake on the n x n board with wrapped edges has exactly n(2n-1)/3 cells ([OEIS A357358](https://oeis.org/A357358): 15, 40, 77, 126, ...);
- in particular a(11) = 77 (the sequence listed 73 on 21 December 2026), stated separately in `SquareExamples.lean`;
- the bound also holds on m x n boards: at most m(2n-1)/3 cells (`upper_bound`).

`PerfectSnake.lean` proves, for all m, n >= 3:
- no closed snake covers more than two thirds of the m x n board with wrapped edges;
- a closed snake covering exactly two thirds exists if and only if gcd(m, n) = 3.

A closed snake is an induced cycle of the torus grid graph: a nonempty connected set of cells in which each cell has exactly two neighbours in the set.
The definitions a reader has to trust are `next`, `prev`, `Board`, `nbrs`, `Linked`, `ClosedSnake` and `size` at the top of the file.

How to check it: install Lean 4.33.0 and run, in this folder,

    lean -o PerfectSnake.olean PerfectSnake.lean
    LEAN_PATH=. lean -o SquareFormula.olean SquareFormula.lean
    LEAN_PATH=. lean SquareExamples.lean

No Mathlib is needed. For the two proofs the only output is the list of axioms used:
`propext`, `Classical.choice`, `Quot.sound`, which are Lean's standard ones. There is no `sorry`. `leanchecker` also accepts both compiled files.
`Examples.lean` tests the definitions on the 11 x 11 snake with 77 cells and on two small boards.

Outline of the perfect-snake proof: (1) counting snake neighbours gives 6N + (touching empty pairs, counted twice) = 4mn; (2) with no touching pairs the empty cells are exactly every third
diagonal; (3) the number of the diagonal strip modulo gcd/3 cannot change along the snake, so gcd = 3; (4) for gcd = 3 the staircase pattern is one single
cycle by the Chinese remainder theorem.

Outline of the square formula: (1) the same counting turns the length into the number of touching empty pairs; (2) in any three neighbouring rows of
length n = 2 (mod 3), a weighted count of these pairs is at least 4 (`three_rows`): reading the rows column by column gives a closed walk on 64 states, and
a finite table, checked by Lean, bounds the cost of every such walk; (3) adding this up over all rows gives the bound; (4) the pattern where membership depends only on (column + 2 row) mod n is a single cycle of
exactly this length.

Not covered here: the terms of A357358 for other n, the terms of A357359 (open snakes), and the results for gcd = 6, 9, 12, ...

The proofs were written by Claude (Anthropic) on 22 December 2026. No mathematician has reviewed the statements or their novelty.
