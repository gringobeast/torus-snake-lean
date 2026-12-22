# Machine-checked proofs: longest snakes on a board with wrapped edges

![Closed snake with 77 cells on the 11 x 11 board with wrapped edges](snake-11x11-77.png)

`SquareFormula.lean` proves, for n = 5, 8, 11, 14, ... (every n >= 5 with n = 2 mod 3):
- the longest closed snake on the n x n board with wrapped edges has exactly n(2n-1)/3 cells ([OEIS A357358](https://oeis.org/A357358): 15, 40, 77, 126, ...);
- in particular a(11) = 77 (the sequence listed 73 on 21 December 2026), stated separately in `SquareExamples.lean`;
- the bound also holds on m x n boards: at most m(2n-1)/3 cells (`upper_bound`).

`OpenSnake.lean` proves, for the same n:
- the longest open snake has exactly n(2n-1)/3 - 1 cells ([OEIS A357359](https://oeis.org/A357359): 14, 39, 76, 125, 186, ...), one less than the longest closed snake;
- any set of cells in which every cell has at most two neighbours in the set, connected or not, has at most n(2n-1)/3 cells (`sparse_bound`).

`PerfectSnake.lean` proves, for all m, n >= 3:
- no closed snake covers more than two thirds of the m x n board with wrapped edges;
- a closed snake covering exactly two thirds exists if and only if gcd(m, n) = 3.

A closed snake is an induced cycle of the torus grid graph: a nonempty connected set of cells in which each cell has exactly two neighbours in the set.
An open snake is an induced path with at least two cells: a connected set in which each cell has at most two neighbours and some cell has exactly one.
The definitions a reader has to trust are `next`, `prev`, `Board`, `nbrs`, `Linked`, `ClosedSnake` and `size` at the top of `PerfectSnake.lean`, and `OpenSnake` in `OpenSnake.lean`.

How to check it: install Lean 4.33.0 and run, in this folder,

    lean -o PerfectSnake.olean PerfectSnake.lean
    LEAN_PATH=. lean -o SquareFormula.olean SquareFormula.lean
    LEAN_PATH=. lean SquareExamples.lean
    LEAN_PATH=. lean -o OpenSnake.olean OpenSnake.lean
    LEAN_PATH=. lean OpenExamples.lean

No Mathlib is needed. For the three proofs the only output is the list of axioms used:
`propext`, `Classical.choice`, `Quot.sound`, which are Lean's standard ones. There is no `sorry`. `leanchecker` also accepts all compiled files.
`Examples.lean` tests the definitions on the 11 x 11 snake with 77 cells and on two small boards.

Outline of the perfect-snake proof: (1) counting snake neighbours gives 6N + (touching empty pairs, counted twice) = 4mn; (2) with no touching pairs the empty cells are exactly every third
diagonal; (3) the number of the diagonal strip modulo gcd/3 cannot change along the snake, so gcd = 3; (4) for gcd = 3 the staircase pattern is one single
cycle by the Chinese remainder theorem.

Outline of the square formula: (1) the same counting turns the length into the number of touching empty pairs; (2) in any three neighbouring rows of
length n = 2 (mod 3), a weighted count of these pairs is at least 4 (`three_rows`): reading the rows column by column gives a closed walk on 64 states, and
a finite table, checked by Lean, bounds the cost of every such walk; (3) adding this up over all rows gives the bound; (4) the pattern where membership depends only on (column + 2 row) mod n is a single cycle of
exactly this length.

Outline of the formula for open snakes: the three-row inequality survives missing neighbours if a cell whose only neighbour is above or below it pays 2.
Reading the board once by rows and once by columns, each end of the snake pays only once, which leaves room for at most n(2n-1)/3 - 1 cells. Removing one
cell from the closed snake gives an example.

Not covered here: the terms of A357358 and A357359 for other n, and the results for gcd = 6, 9, 12, ...

The proofs were written by Claude (Anthropic) on 22 December 2026. No mathematician has reviewed the statements or their novelty.
