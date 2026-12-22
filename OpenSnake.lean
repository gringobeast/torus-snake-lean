/-
The longest open snake on an n x n board with wrapped edges, for n = 5, 8, 11, 14, ... (n = 2 mod 3).

Main theorem (`TorusSnake.open_formula`): the maximum length is exactly n (2n - 1) / 3 - 1, one less than for closed snakes.
This gives the terms 14, 39, 76, 125, 186, ... of OEIS A357359.

A stronger fact behind it (`TorusSnake.sparse_bound`): any set of cells in which every cell has at most two neighbours in the
set, connected or not, has at most n (2n - 1) / 3 cells.

Idea of the upper bound: the inequality for three neighbouring rows survives missing neighbours if a cell whose only neighbour is
above or below it pays 2, and a cell without neighbours pays 4. Using rows and columns at the same time, each end of the snake
pays only once, which is too little to make up for a whole cell.
Idea of the example: remove one cell from the closed snake of `SquareFormula.lean`.

Checked with Lean 4.33.0. No library is needed besides PerfectSnake.lean and SquareFormula.lean next to this file.
The proof was written by Claude (an AI system by Anthropic) and checked by Lean.
-/

import SquareFormula

namespace TorusSnake

variable {m n : Nat}

/-! ### Part 1: three neighbouring rows, with missing neighbours -/

/-- What a cell with `v` neighbours above and below and `h` neighbours left and right pays: 4 without neighbours, 2 if the only
neighbour is above or below, otherwise nothing. -/
def pays (v h : Nat) : Nat := 2 * (2 - (v + 2 * h))

def groupO (s : Nat) : Nat := (63622454641429614087873335389983643795242753781512901162448464883642015744 >>> (4 * s)) % 16

def tableO : Nat → Nat
  | 0 => 139277442943485072862873161274349993629232052145856649965033087474118611076845010011040804886721546030243487448377860480941265309431275386054037428031696416307767814080300544
  | 1 => 139276499452372725915885283043220359294948120562943556024184977302012600214189984184490151677373601933340273388506245596740073034366979322485869749504079544507105967162115876
  | 2 => 141331657984631162320287154868369822877217913772121051379464603481655557203732495525895086320710311422627240762210219453357976963060853899888880085461031624473396566202269988
  | 3 => 141313731662100949359389726030123871634908285769444691404192604543440935762618654279557287026302485042445257674859233098026004059639620343404941217133673924356151943124305700
  | 4 => 132617342583153855250128629078346704021892161630850010086544646757336044054834326221969269972658756365187333207627251567452803038844726716710554445165943732055733126679642852
  | 5 => 132498698636850711717613147971553679795439298739757058145368580225778540219558425640553647346118789330426924229673246112494980224305129051732395001707163438899661854716348196
  | 6 => 132633617797080921398456488431532705063620238313545563398051388161428241076310734304081352910713454149777952450051782312169091078952306646839869803481702860500205565874358052
  | _ => 0

def boundO (g k s : Nat) : Nat := (tableO g >>> (3 * (64 * k + s))) % 8

/-- The cost from `SquareFormula.lean` plus what the middle cell of the middle column pays. -/
def costO (b a' b' c' a'' b'' c'' : Bool) : Nat :=
  cost a' b' c' a'' b'' c'' + if b' then pays (a'.toNat + c'.toNat) (b.toNat + b''.toNat) else 0

/-- At most two neighbours for the cells of the middle one of three neighbouring columns. -/
def legalO (a b c a' b' c' a'' b'' c'' : Bool) : Bool :=
  (!b' || decide (a'.toNat + c'.toNat + b.toNat + b''.toNat ≤ 2)) &&
  (!a' || decide (b'.toNat + a.toNat + a''.toNat ≤ 2)) &&
  (!c' || decide (b'.toNat + c.toNat + c''.toNat ≤ 2))

theorem boundO_step : ∀ (g : Fin 7) (k : Fin 3) (a b c a' b' c' a'' b'' c'' : Bool),
    legalO a b c a' b' c' a'' b'' c'' = true →
    boundO g.val ((k.val + 1) % 3) (code a' b' c' a'' b'' c'') ≤
      boundO g.val k.val (code a b c a' b' c') + costO b a' b' c' a'' b'' c'' := by
  decide +kernel

theorem boundO_ends : ∀ (a b c a' b' c' : Bool), groupO (code a b c a' b' c') < 7 ∧
    boundO (groupO (code a b c a' b' c')) 0 (code a b c a' b' c') = 0 ∧
    boundO (groupO (code a b c a' b' c')) 2 (code a b c a' b' c') = 4 := by
  decide +kernel

/-- **Three-row inequality with missing neighbours.** -/
theorem three_rowsO (hn : n % 3 = 2) (x y z : Nat → Bool)
    (hx : ∀ c, x (c + n) = x c) (hy : ∀ c, y (c + n) = y c) (hz : ∀ c, z (c + n) = z c)
    (hl : ∀ c, legalO (x c) (y c) (z c) (x (c+1)) (y (c+1)) (z (c+1)) (x (c+2)) (y (c+2)) (z (c+2)) = true) :
    4 ≤ natSum (fun c => costO (y c) (x (c+1)) (y (c+1)) (z (c+1)) (x (c+2)) (y (c+2)) (z (c+2))) n := by
  obtain ⟨hg, h0, h2⟩ := boundO_ends (x 0) (y 0) (z 0) (x 1) (y 1) (z 1)
  generalize hG : groupO (code (x 0) (y 0) (z 0) (x 1) (y 1) (z 1)) = g at hg h0 h2
  have walk : ∀ k : Nat, boundO g (k % 3) (code (x k) (y k) (z k) (x (k+1)) (y (k+1)) (z (k+1))) ≤
      natSum (fun c => costO (y c) (x (c+1)) (y (c+1)) (z (c+1)) (x (c+2)) (y (c+2)) (z (c+2))) k := by
    intro k
    induction k with
    | zero => simp only [Nat.zero_mod, natSum]; rw [Nat.zero_add, h0]; exact Nat.le_refl 0
    | succ k ih =>
      have s := boundO_step ⟨g, hg⟩ ⟨k % 3, Nat.mod_lt _ (by omega)⟩ _ _ _ _ _ _ _ _ _ (hl k)
      have e : (k % 3 + 1) % 3 = (k + 1) % 3 := by omega
      simp only [e] at s
      exact Nat.le_trans s (Nat.add_le_add_right ih _)
  have w := walk n
  have e0 : x n = x 0 ∧ y n = y 0 ∧ z n = z 0 := by
    refine ⟨?_, ?_, ?_⟩
    · simpa using hx 0
    · simpa using hy 0
    · simpa using hz 0
  have e1 : x (n+1) = x 1 ∧ y (n+1) = y 1 ∧ z (n+1) = z 1 := by
    rw [Nat.add_comm n 1]; exact ⟨hx 1, hy 1, hz 1⟩
  rw [hn, e0.1, e0.2.1, e0.2.2, e1.1, e1.2.1, e1.2.2, h2] at w
  exact w

/-! ### Part 2: the upper bound -/

/-- What cell `(r, c)` pays when the board is read row by row. -/
def fee (S : Board m n) (r : Fin m) (c : Fin n) : Nat :=
  if S r c then pays ((S (next r) c).toNat + (S (prev r) c).toNat) ((S r (next c)).toNat + (S r (prev c)).toNat) else 0

theorem rows_costO (hn : n % 3 = 2) (S : Board m n) (h2 : ∀ r c, S r c = true → nbrs S r c ≤ 2) (r : Fin m) :
    4 ≤ 2 * vert S r + 2 * vert S (next r) + horiz S r + 2 * horiz S (next r) + horiz S (next (next r))
      + sumF (fee S (next r)) := by
  have hn0 : 0 < n := by omega
  let r1 := next r
  let r2 := next r1
  let f : Fin n → Nat := fun c => cost (S r c) (S r1 c) (S r2 c) (S r (next c)) (S r1 (next c)) (S r2 (next c)) + fee S r1 c
  have hf : sumF f = 2 * vert S r + 2 * vert S r1 + horiz S r + 2 * horiz S r1 + horiz S r2 + sumF (fee S r1) := by
    have two (g : Fin n → Nat) : (sumF fun c => 2 * g c) = 2 * sumF g := by
      have : (fun c => 2 * g c) = fun c => g c + g c := by funext c; omega
      rw [this, sumF_add]; omega
    simp only [f, cost, sumF_add, two]; rfl
  show 4 ≤ 2 * vert S r + 2 * vert S r1 + horiz S r + 2 * horiz S r1 + horiz S r2 + sumF (fee S r1)
  rw [← hf, ← sumF_next f, sumF_natSum hn0]
  have per : ∀ (q : Fin m) (c : Nat), S q (wrap hn0 ((c + n : Nat) : Int)) = S q (wrap hn0 (c : Int)) := by
    intro q c; congr 1; apply wrap_eq; rw [Int.natCast_add, Int.add_emod_right]
  have p1 : prev r1 = r := prev_next r
  have p2 : prev r2 = r1 := prev_next r1
  have nx1 : ∀ c : Nat, wrap hn0 ((c + 2 : Nat) : Int) = next (wrap hn0 ((c + 1 : Nat) : Int)) := by
    intro c; rw [next_wrap]; rfl
  have pv : ∀ c : Nat, wrap hn0 (c : Int) = prev (wrap hn0 ((c + 1 : Nat) : Int)) := by
    intro c; rw [prev_wrap]; congr 1; omega
  have key := three_rowsO hn (fun c => S r (wrap hn0 (c : Int))) (fun c => S r1 (wrap hn0 (c : Int)))
    (fun c => S r2 (wrap hn0 (c : Int))) (per r) (per r1) (per r2) ?_
  · have nx : ∀ c : Nat, next (wrap hn0 (c : Int)) = wrap hn0 ((c + 1 : Nat) : Int) := by
      intro c; rw [next_wrap]; rfl
    have e : (fun c : Nat => f (next (wrap hn0 (c : Int)))) = fun c : Nat =>
        costO (S r1 (wrap hn0 (c : Int))) (S r (wrap hn0 ((c+1 : Nat) : Int))) (S r1 (wrap hn0 ((c+1 : Nat) : Int)))
          (S r2 (wrap hn0 ((c+1 : Nat) : Int))) (S r (wrap hn0 ((c+2 : Nat) : Int))) (S r1 (wrap hn0 ((c+2 : Nat) : Int)))
          (S r2 (wrap hn0 ((c+2 : Nat) : Int))) := by
      funext c
      rw [nx c, nx1 c, pv c]
      generalize wrap hn0 ((c + 1 : Nat) : Int) = i
      simp only [f, costO, fee, p1]
      have a1 : (S (next r1) i).toNat + (S r i).toNat = (S r i).toNat + (S r2 i).toNat := Nat.add_comm _ _
      have a2 : (S r1 (next i)).toNat + (S r1 (prev i)).toNat = (S r1 (prev i)).toNat + (S r1 (next i)).toNat :=
        Nat.add_comm _ _
      rw [a1, a2]
    rw [e]
    exact key
  · intro c
    simp only [nx1, pv c]
    generalize wrap hn0 ((c + 1 : Nat) : Int) = i
    have a := h2 r i
    have b := h2 r1 i
    have d := h2 r2 i
    unfold nbrs at a b d
    rw [p1] at b; rw [p2] at d
    change S r i = true → (S r1 i).toNat + _ + _ + _ ≤ 2 at a
    change S r1 i = true → (S r2 i).toNat + _ + _ + _ ≤ 2 at b
    simp only [legalO, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · cases h : S r1 i with
      | false => exact Or.inl rfl
      | true => have := b h; right; omega
    · cases h : S r i with
      | false => exact Or.inl rfl
      | true => have := a h; right; omega
    · cases h : S r2 i with
      | false => exact Or.inl rfl
      | true => have := d h; right; omega

theorem sumF_two (g : Fin n → Nat) : (sumF fun c => 2 * g c) = 2 * sumF g := by
  have : (fun c => 2 * g c) = fun c => g c + g c := by funext c; omega
  rw [this, sumF_add]; omega

theorem rows_total (hn : n % 3 = 2) (S : Board m n) (h2 : ∀ r c, S r c = true → nbrs S r c ≤ 2) :
    4 * m ≤ 2 * (sumF fun r => sumF fun c => touch S r c) + sumF fun r => sumF fun c => fee S r c := by
  rw [sum_touch]
  have h := sumF_le _ _ (rows_costO hn S h2)
  simp only [sumF_const, sumF_add, sumF_two] at h
  rw [sumF_next (vert S), sumF_next (horiz S), sumF_next (fun r => horiz S (next r)), sumF_next (horiz S),
    sumF_next (fun r => sumF (fee S r))] at h
  have e1 : sumF (fun r => vert S r) = sumF (vert S) := rfl
  have e2 : sumF (fun r => horiz S r) = sumF (horiz S) := rfl
  have e3 : sumF (fun r => sumF (fee S r)) = sumF fun r => sumF fun c => fee S r c := rfl
  rw [e1, e2, e3] at h
  omega

theorem sumF_comm (f : Fin m → Fin n → Nat) : (sumF fun r => sumF fun c => f r c) = sumF fun c => sumF fun r => f r c := by
  unfold sumF
  induction List.finRange m with
  | nil => simp only [List.map_nil, List.sum_nil]; exact (by rw [listSum_const]; simp)
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, listSum_add]

/-- The board with rows and columns exchanged. -/
def flip (S : Board m n) : Board n m := fun r c => S c r

theorem nbrs_flip (S : Board m n) (r c) : nbrs (flip S) r c = nbrs S c r := by
  simp only [nbrs, flip]; omega

theorem touch_flip (S : Board m n) (r c) : touch (flip S) r c = touch S c r := by
  simp only [touch, nbrs_flip]; rfl

/-- 1 for a snake cell with exactly one neighbour (an end of the snake), otherwise 0. -/
def tip (S : Board m n) (r : Fin m) (c : Fin n) : Nat := if S r c = true ∧ nbrs S r c = 1 then 1 else 0

theorem cell_ok : ∀ s d u r l : Bool, (s = true → d.toNat + u.toNat + r.toNat + l.toNat ≤ 2) →
    (if s then pays (d.toNat + u.toNat) (r.toNat + l.toNat) else 0) +
    (if s then pays (r.toNat + l.toNat) (d.toNat + u.toNat) else 0) +
    2 * (if s = true ∧ d.toNat + u.toNat + r.toNat + l.toNat = 1 then 1 else 0) +
    2 * (2 * (if s then 0 else 4 - (d.toNat + u.toNat + r.toNat + l.toNat))) +
    2 * (2 * (d.toNat + u.toNat + r.toNat + l.toNat)) + 2 * (2 * (2 * s.toNat)) ≤ 16 := by
  decide

/-- The main inequality, for any set in which every cell has at most two neighbours. -/
theorem sparse_main (hn : n % 3 = 2) (S : Board n n) (h2 : ∀ r c, S r c = true → nbrs S r c ≤ 2) :
    12 * size S + 4 * n + (sumF fun r => sumF fun c => tip S r c) ≤ 8 * (n * n) := by
  have a := rows_total hn S h2
  have b := rows_total hn (flip S) (fun r c h => by rw [nbrs_flip]; exact h2 c r h)
  rw [sumF_comm, sumF_comm (fun r c => fee (flip S) r c)] at b
  simp only [touch_flip] at b
  have s1 := sum_nbrs S
  have s2 := size_eq S
  -- cell by cell
  have cell : ∀ r c, fee S r c + fee (flip S) c r + 2 * tip S r c + 2 * (2 * touch S r c) + 2 * (2 * nbrs S r c)
      + 2 * (2 * (2 * (S r c).toNat)) ≤ 16 := by
    intro r c
    exact cell_ok _ _ _ _ _ (h2 r c)
  have total := sumF_le _ _ fun r => sumF_le _ _ (cell r)
  simp only [sumF_add, sumF_two, sumF_const] at total
  have e : n * (n * 16) = 16 * (n * n) := by rw [← Nat.mul_assoc, Nat.mul_comm]
  rw [e] at total
  have total' : (sumF fun r => sumF fun c => fee S r c) + (sumF fun r => sumF fun c => fee (flip S) c r)
      + 2 * (sumF fun r => sumF fun c => tip S r c) + 2 * (2 * (sumF fun r => sumF fun c => touch S r c))
      + 2 * (2 * (sumF fun r => sumF fun c => nbrs S r c)) + 2 * (2 * (2 * (sumF fun r => sumF fun c => (S r c).toNat)))
      ≤ 16 * (n * n) := total
  rw [← s2, s1] at total'
  clear total
  have a' : 4 * n ≤ 2 * (sumF fun r => sumF fun c => touch S r c) + sumF fun r => sumF fun c => fee S r c := a
  have b' : 4 * n ≤ 2 * (sumF fun r => sumF fun c => touch S r c) + sumF fun r => sumF fun c => fee (flip S) c r := b
  omega

/-- **Any set** of cells of the `n × n` board in which every cell has at most two neighbours has at most `n (2n - 1) / 3` cells. -/
theorem sparse_bound (hn : n % 3 = 2) (S : Board n n) (h2 : ∀ r c, S r c = true → nbrs S r c ≤ 2) :
    3 * size S ≤ n * (2 * n - 1) := by
  have a := sparse_main hn S h2
  rw [Nat.mul_sub]
  have e : n * (2 * n) = 2 * (n * n) := by rw [Nat.mul_left_comm]
  omega

/-- An open snake with at least two cells (an induced path): a connected set of cells in which every cell has at most two
neighbours belonging to the set and some cell has exactly one. -/
structure OpenSnake (S : Board m n) : Prop where
  le_two : ∀ r c, S r c = true → nbrs S r c ≤ 2
  tip : ∃ r c, S r c = true ∧ nbrs S r c = 1
  linked : ∀ r c r' c', S r c = true → S r' c' = true → Linked S r c r' c'

/-- `n (2n - 1)` is a multiple of 3 when `n = 2 (mod 3)`. -/
theorem formula_dvd (hn : n % 3 = 2) : n * (2 * n - 1) % 3 = 0 := by
  have : (2 * n - 1) % 3 = 0 := by omega
  rw [Nat.mul_mod, this]; rfl

theorem open_bound (hn : n % 3 = 2) (S : Board n n) (hS : OpenSnake S) : 3 * size S + 3 ≤ n * (2 * n - 1) := by
  have a := sparse_main hn S hS.le_two
  have d := formula_dvd hn
  have pos : 0 < sumF fun r => sumF fun c => TorusSnake.tip S r c := by
    obtain ⟨r, c, h, h1⟩ := hS.tip
    apply Nat.pos_of_ne_zero
    intro z
    have := sumF_zero _ (sumF_zero _ z r) c
    simp [TorusSnake.tip, h, h1] at this
  have e : n * (2 * n - 1) = 2 * (n * n) - n := by rw [Nat.mul_sub, Nat.mul_left_comm, Nat.mul_one]
  rw [e] at d ⊢
  omega

/-! ### Part 3: an open snake that reaches the bound -/

/-- The closed snake `diagonal n` without the cell in the corner. -/
def cut (n : Nat) : Board n n := fun r c => diagonal n r c && !(decide (r.val = 0 ∧ c.val = 0))

theorem cut_le (r c : Fin n) : (cut n r c).toNat ≤ (diagonal n r c).toNat := by
  unfold cut; cases diagonal n r c <;> simp [Bool.toNat_le]

theorem cut_diagonal {r c : Fin n} (h : cut n r c = true) : diagonal n r c = true := by
  unfold cut at h; simp only [Bool.and_eq_true] at h; exact h.1

theorem cut_nbrs (r c : Fin n) : nbrs (cut n) r c ≤ nbrs (diagonal n) r c := by
  unfold nbrs
  have a := cut_le (next r) c
  have b := cut_le (prev r) c
  have d := cut_le r (next c)
  have e := cut_le r (prev c)
  omega

theorem cut_size (hn : 0 < n) : size (cut n) + 1 = size (diagonal n) := by
  have one : (sumF fun r : Fin n => sumF fun c : Fin n => if r.val = 0 ∧ c.val = 0 then 1 else 0) = 1 := by
    have single : (sumF fun c : Fin n => if c.val = 0 then 1 else 0) = 1 := by
      show ((List.finRange n).map fun c : Fin n => if c.val = 0 then 1 else 0).sum = 1
      rw [sum_val (fun c => if c = 0 then 1 else 0), natSum_single, if_pos hn]
    have row : (fun r : Fin n => sumF fun c : Fin n => if r.val = 0 ∧ c.val = 0 then 1 else 0)
        = fun r : Fin n => if r.val = 0 then 1 else 0 := by
      funext r
      by_cases h : r.val = 0
      · simp only [h, true_and, if_true]; exact single
      · simp only [h, false_and, if_false, sumF_const]; rfl
    rw [row, single]
  rw [size_eq, size_eq]
  conv => lhs; rw [← one]
  rw [← sumF_add]
  congr 1; funext r
  rw [← sumF_add]
  congr 1; funext c
  by_cases h : r.val = 0 ∧ c.val = 0
  · have : diagonal n r c = true := by unfold diagonal; simp [h.1, h.2]
    simp [cut, h, this]
  · simp [cut, h]

/-- Membership in terms of whole-number coordinates. -/
theorem cut_wrap (hn : 0 < n) (r c : Int) : cut n (wrap hn r) (wrap hn c) = true ↔
    OnV ((c + 2 * r) % n) ∧ ¬ (r % n = 0 ∧ c % n = 0) := by
  have a := wrap_val hn r
  have b := wrap_val hn c
  unfold cut
  rw [diagonal_wrap, ← a, ← b]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  refine and_congr Iff.rfl ?_
  omega

theorem cut_tip (h5 : 5 ≤ n) (h3 : n % 3 = 2) : ∃ r c, cut n r c = true ∧ nbrs (cut n) r c = 1 := by
  have hn : 0 < n := by omega
  refine ⟨wrap hn 1, wrap hn 0, ?_, ?_⟩
  · rw [cut_wrap]
    rw [Int.emod_eq_of_lt (a := 0 + 2 * 1) (by omega) (by omega), Int.emod_eq_of_lt (a := 1) (by omega) (by omega)]
    exact ⟨Or.inr (by omega), by omega⟩
  · rw [nbrs_lift hn hn]
    have a : lift hn hn (cut n) (1+1) 0 = true := by
      show cut n (wrap hn (1+1)) (wrap hn 0) = true
      rw [cut_wrap, Int.emod_eq_of_lt (a := 0 + 2 * (1+1)) (by omega) (by omega),
        Int.emod_eq_of_lt (a := 1 + 1) (by omega) (by omega)]
      exact ⟨Or.inr (by omega), by omega⟩
    have b : lift hn hn (cut n) (1-1) 0 = false := by
      apply Bool.eq_false_iff.mpr; intro h
      have h := (cut_wrap hn _ _).mp h
      exact h.2 ⟨by simp, by simp⟩
    have d : lift hn hn (cut n) 1 (0+1) = false := by
      apply Bool.eq_false_iff.mpr; intro h
      have h := (cut_wrap hn _ _).mp h
      rw [Int.emod_eq_of_lt (a := 0 + 1 + 2 * 1) (by omega) (by omega)] at h
      have := h.1; unfold OnV at this; omega
    have e : lift hn hn (cut n) 1 (0-1) = false := by
      apply Bool.eq_false_iff.mpr; intro h
      have h := (cut_wrap hn _ _).mp h
      rw [Int.emod_eq_of_lt (a := 0 - 1 + 2 * 1) (by omega) (by omega)] at h
      have := h.1; unfold OnV at this; omega
    rw [a, b, d, e]; rfl

theorem cut_linked (h5 : 5 ≤ n) (h3 : n % 3 = 2) (r c r' c' : Fin n) (h : cut n r c = true)
    (h' : cut n r' c' = true) : Linked (cut n) r c r' c' := by
  have hn : 0 < n := by omega
  let S := cut n
  let W : Int → Fin n := wrap hn
  obtain ⟨t, ht⟩ : ∃ t : Nat, n = 3 * t + 2 := ⟨n / 3, by omega⟩
  -- a cell with `v ≠ 0` is never the removed one
  have on : ∀ (r c v : Int), c + 2 * r = v → 0 < v → v < n → OnV v → S (W r) (W c) = true := by
    intro r c v e a b o
    refine (cut_wrap hn r c).mpr ⟨by rw [e, Int.emod_eq_of_lt (by omega) b]; exact o, fun ⟨x, y⟩ => ?_⟩
    have : v % n = 0 := by
      rw [← e, Int.add_emod, Int.mul_emod, x, y]; simp
    rw [Int.emod_eq_of_lt (by omega) b] at this; omega
  have down : ∀ (a b r c : Int), Linked S (W a) (W b) (W r) (W c) → S (W (r+1)) (W c) = true →
      Linked S (W a) (W b) (W (r+1)) (W c) := by
    intro a b r c l s
    have e : W (r+1) = next (W r) := (next_wrap hn r).symm
    rw [e] at s ⊢; exact l.down s
  have right : ∀ (a b r c : Int), Linked S (W a) (W b) (W r) (W c) → S (W r) (W (c+1)) = true →
      Linked S (W a) (W b) (W r) (W (c+1)) := by
    intro a b r c l s
    have e : W (c+1) = next (W c) := (next_wrap hn c).symm
    rw [e] at s ⊢; exact l.right s
  -- one period of the snake, starting just below the cell with `v = 0` in row `r`
  have walk : ∀ (r : Int) (i : Nat), i < t →
      Linked S (W (r+1)) (W (-2*r)) (W (r+1+i)) (W (-2*r+i)) ∧
      Linked S (W (r+1)) (W (-2*r)) (W (r+1+i+1)) (W (-2*r+i)) := by
    intro r i
    induction i with
    | zero =>
      intro hi
      have b : Linked S (W (r+1)) (W (-2*r)) (W (r+1)) (W (-2*r)) :=
        .start (on _ _ 2 (by omega) (by omega) (by omega) (Or.inr (by omega)))
      have d := down _ _ _ _ b (on _ _ 4 (by omega) (by omega) (by omega) (Or.inr (by omega)))
      simp only [Int.natCast_zero, Int.add_zero]
      exact ⟨b, d⟩
    | succ i ih =>
      intro hi
      have a := (ih (by omega)).2
      have b := right _ _ _ _ a (on _ _ (5 + 3 * i) (by omega) (by omega) (by omega) (Or.inr (by omega)))
      have d := down _ _ _ _ b (on _ _ (7 + 3 * i) (by omega) (by omega) (by omega) (Or.inr (by omega)))
      have e1 : r + 1 + ((i + 1 : Nat) : Int) = r + 1 + i + 1 := by omega
      have e2 : -2 * r + ((i + 1 : Nat) : Int) = -2 * r + i + 1 := by omega
      rw [e1, e2]; exact ⟨b, d⟩
  -- from one period to the next cell with `v = 0`, as long as that is not the removed one
  have toZero : ∀ r : Int, (r+(t+1)) % n ≠ 0 →
      Linked S (W (r+1)) (W (-2*r)) (W (r+(t+1))) (W (-2*(r+(t+1)))) := by
    intro r hr
    have a := (walk r (t-1) (by omega)).2
    have e1 : r + 1 + ((t - 1 : Nat) : Int) + 1 = r + (t + 1) := by omega
    have e2 : W (-2 * (r + (t+1))) = W (-2 * r + ((t - 1 : Nat) : Int) + 1) := by
      apply wrap_eq
      have : -2 * r + ((t - 1 : Nat) : Int) + 1 = -2 * (r + (t+1)) + n := by omega
      rw [this, Int.add_emod_right]
    have s : S (W (r + (t+1))) (W (-2 * (r + (t+1)))) = true := by
      refine (cut_wrap hn _ _).mpr ⟨?_, fun x => hr x.1⟩
      have : -2 * (r + ((t : Int)+1)) + 2 * (r + (t+1)) = 0 := by omega
      rw [this]; exact Or.inl (by simp)
    rw [e1] at a
    rw [e2] at s ⊢
    exact right _ _ _ _ a s
  -- `k` periods after the removed cell
  have mult : ∀ k : Nat, 0 < k → k < n → (((k : Int) * (t+1)) % n ≠ 0) := by
    intro k k0 k1 h
    have a : (3 * ((k : Int) * (t+1))) % n = 0 := by rw [Int.mul_emod, h]; simp
    have b : 3 * ((k : Int) * (t+1)) = k + n * k := by
      have : (n : Int) = 3 * t + 2 := by omega
      rw [this, Int.add_mul, Int.mul_add, Int.mul_assoc 3, Int.mul_comm (t : Int) k]; omega
    rw [b, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)] at a
    omega
  have chain : ∀ k : Nat, k < n → Linked S (W 1) (W 0) (W ((k : Int)*(t+1)+1)) (W (-2*((k : Int)*(t+1)))) := by
    intro k
    induction k with
    | zero =>
      intro _
      have e : ((0 : Nat) : Int) * (t+1) = 0 := by simp
      rw [e]
      exact .start (on 1 0 2 (by omega) (by omega) (by omega) (Or.inr (by omega)))
    | succ k ih =>
      intro hk
      have e : ((k + 1 : Nat) : Int) * (t+1) = (k : Int) * (t+1) + (t+1) := by
        rw [Int.natCast_add, Int.add_mul]; simp
      have nz := mult (k+1) (by omega) hk
      rw [e] at nz ⊢
      have a := (ih (by omega)).trans (toZero _ nz)
      exact down _ _ _ _ a (on _ _ 2 (by omega) (by omega) (by omega) (Or.inr (by omega)))
  -- the start of the period that begins in any given row
  have begin' : ∀ r : Int, Linked S (W 1) (W 0) (W (r+1)) (W (-2*r)) := by
    intro r
    have k0 : 0 ≤ (3 * r) % n := Int.emod_nonneg _ (by omega)
    have k1 : (3 * r) % n < n := Int.emod_lt_of_pos _ (by omega)
    have a := chain ((3 * r) % n).toNat (by omega)
    rw [Int.toNat_of_nonneg k0] at a
    have key : ((3 * r) % n * (t+1)) % n = r % n := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      have : 3 * r * ((t : Int)+1) = r + n * r := by
        have : (n : Int) = 3 * t + 2 := by omega
        rw [this, Int.add_mul, Int.mul_add, Int.mul_assoc 3 r, Int.mul_assoc 3 (t : Int) r, Int.mul_comm (t : Int) r]; omega
      rw [this, Int.add_mul_emod_self_left]
    have e1 : W ((3 * r) % n * (t+1) + 1) = W (r+1) := by
      apply wrap_eq; rw [Int.add_emod, key, ← Int.add_emod]
    have e2 : W (-2 * ((3 * r) % n * (t+1))) = W (-2 * r) := by
      apply wrap_eq; rw [Int.mul_emod, key, ← Int.mul_emod]
    rw [e1, e2] at a; exact a
  -- every cell is reached
  have all : ∀ (a b : Fin n), cut n a b = true → Linked S (W 1) (W 0) a b := by
    intro a b hab
    have hd := cut_diagonal hab
    generalize e : ((b.val : Int) + 2 * a.val) % n = v at *
    have v0 : 0 ≤ v := by rw [← e]; exact Int.emod_nonneg _ (by omega)
    have v1 : v < n := by rw [← e]; exact Int.emod_lt_of_pos _ (by omega)
    rw [diagonal_cell hn a b v e] at hd
    have o := of_decide_eq_true hd
    have col : ∀ x : Int, x = -2 * a.val + v → W x = b := by
      intro x hx
      rw [← wrap_self hn b]; apply wrap_eq
      rw [hx, ← e, Int.add_emod_emod]; congr 1; omega
    have rowa : W a.val = a := wrap_self hn a
    unfold OnV at o
    by_cases c0 : v = 0
    · have nz : (a.val : Int) % n ≠ 0 := by
        intro z
        rw [← wrap_self hn a, ← wrap_self hn b, cut_wrap] at hab
        refine hab.2 ⟨z, ?_⟩
        have : ((b.val : Int) + 2 * a.val) % n = b.val % n := by
          rw [Int.add_emod, Int.mul_emod, z]; simp
        rw [← this, e, c0]
      have e1 : (a.val : Int) - (t+1) + (t+1) = a.val := by omega
      have := toZero (a.val - (t+1)) (by rw [e1]; exact nz)
      rw [e1, rowa, col (-2 * a.val) (by omega)] at this
      exact (begin' _).trans this
    · by_cases c2 : v % 3 = 2
      · have q := (walk (a.val - 1 - (v / 3).toNat) (v / 3).toNat (by omega)).1
        have := (begin' _).trans q
        rw [col (-2 * (a.val - 1 - (v / 3).toNat) + (v / 3).toNat) (by omega)] at this
        have e1 : (a.val : Int) - 1 - (v / 3).toNat + 1 + (v / 3).toNat = a.val := by omega
        rw [e1, rowa] at this; exact this
      · have q := (walk (a.val - 2 - (v / 3 - 1).toNat) (v / 3 - 1).toNat (by omega)).2
        have := (begin' _).trans q
        rw [col (-2 * (a.val - 2 - (v / 3 - 1).toNat) + (v / 3 - 1).toNat) (by omega)] at this
        have e1 : (a.val : Int) - 2 - (v / 3 - 1).toNat + 1 + (v / 3 - 1).toNat + 1 = a.val := by omega
        rw [e1, rowa] at this; exact this
  exact (all r c h).symm.trans (all r' c' h')

theorem cut_open (h5 : 5 ≤ n) (h3 : n % 3 = 2) : OpenSnake (cut n) :=
  ⟨fun r c h => Nat.le_trans (cut_nbrs r c) (Nat.le_of_eq (diagonal_two h5 h3 r c (cut_diagonal h))), cut_tip h5 h3,
    fun r c r' c' => cut_linked h5 h3 r c r' c'⟩

/-- **The formula for open snakes.** For `n = 5, 8, 11, 14, ...` the longest open snake on the `n × n` board with wrapped edges
has exactly `n (2n - 1) / 3 - 1` cells. -/
theorem open_formula (n : Nat) (h5 : 5 ≤ n) (h3 : n % 3 = 2) :
    (∀ S : Board n n, OpenSnake S → 3 * size S + 3 ≤ n * (2 * n - 1)) ∧
    (∃ S : Board n n, OpenSnake S ∧ 3 * size S + 3 = n * (2 * n - 1)) := by
  refine ⟨open_bound h3, cut n, cut_open h5 h3, ?_⟩
  have a := cut_size (n := n) (by omega)
  have b := diagonal_size h5 h3
  omega

end TorusSnake

#print axioms TorusSnake.sparse_bound
#print axioms TorusSnake.open_formula
