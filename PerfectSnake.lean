/-
Perfect snakes on a board with wrapped edges.

A closed snake is an induced cycle in the torus grid graph C_m x C_n (OEIS A357358 is the case m = n).

Main theorem (`TorusSnake.perfect_snake`), for m, n >= 3:
  * no closed snake covers more than two thirds of the cells;
  * a closed snake covering exactly two thirds of the cells exists if and only if gcd m n = 3.

Checked with Lean 4.33.0. No other library is needed: run `lean PerfectSnake.lean`.
The proof was written by Claude (an AI system by Anthropic) and checked by Lean.
-/

namespace TorusSnake

/-- The next index; after the last one comes the first one. -/
def next {k : Nat} (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- The previous index; before the first one comes the last one. -/
def prev {k : Nat} (i : Fin k) : Fin k :=
  ⟨(i.val + (k - 1)) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- A pattern on the board with `m` rows and `n` columns: `true` marks a snake cell. -/
abbrev Board (m n : Nat) := Fin m → Fin n → Bool

variable {m n : Nat}

/-- How many of the four neighbours of a cell are snake cells (edges wrap around). -/
def nbrs (S : Board m n) (r : Fin m) (c : Fin n) : Nat :=
  (S (next r) c).toNat + (S (prev r) c).toNat + (S r (next c)).toNat + (S r (prev c)).toNat

/-- `Linked S r c r' c'`: one can walk from cell `(r, c)` to cell `(r', c')` on snake cells, one step at a time. -/
inductive Linked (S : Board m n) (r : Fin m) (c : Fin n) : Fin m → Fin n → Prop
  | start : S r c = true → Linked S r c r c
  | down {r' c'} : Linked S r c r' c' → S (next r') c' = true → Linked S r c (next r') c'
  | up {r' c'} : Linked S r c r' c' → S (prev r') c' = true → Linked S r c (prev r') c'
  | right {r' c'} : Linked S r c r' c' → S r' (next c') = true → Linked S r c r' (next c')
  | left {r' c'} : Linked S r c r' c' → S r' (prev c') = true → Linked S r c r' (prev c')

/-- A closed snake (an induced cycle): a nonempty connected set of cells in which every cell has exactly two
neighbours belonging to the set. -/
structure ClosedSnake (S : Board m n) : Prop where
  nonempty : ∃ r c, S r c = true
  two : ∀ r c, S r c = true → nbrs S r c = 2
  linked : ∀ r c r' c', S r c = true → S r' c' = true → Linked S r c r' c'

/-- The number of snake cells, added up row by row. -/
def size (S : Board m n) : Nat :=
  ((List.finRange m).map fun r => (List.finRange n).countP fun c => S r c).sum

/-! ### Part 1: the local structure on the unrolled (infinite) board -/

/-- No two empty cells touch, and every snake cell has exactly two snake neighbours. -/
structure Perfect (P : Int → Int → Bool) : Prop where
  empty : ∀ r c, P r c = false → P (r+1) c = true ∧ P (r-1) c = true ∧ P r (c+1) = true ∧ P r (c-1) = true
  two : ∀ r c, P r c = true →
    (P (r+1) c).toNat + (P (r-1) c).toNat + (P r (c+1)).toNat + (P r (c-1)).toNat = 2

theorem Perfect.neg {P} (h : Perfect P) : Perfect (fun r c => P (-r) (-c)) := by
  constructor
  · intro r c h0
    have := h.empty _ _ h0
    have e1 : -(r+1) = -r-1 := by omega
    have e2 : -(r-1) = -r+1 := by omega
    have e3 : -(c+1) = -c-1 := by omega
    have e4 : -(c-1) = -c+1 := by omega
    simp only [e1, e2, e3, e4]; exact ⟨this.2.1, this.1, this.2.2.2, this.2.2.1⟩
  · intro r c h0
    have := h.two _ _ h0
    have e1 : -(r+1) = -r-1 := by omega
    have e2 : -(r-1) = -r+1 := by omega
    have e3 : -(c+1) = -c-1 := by omega
    have e4 : -(c-1) = -c+1 := by omega
    simp only [e1, e2, e3, e4]; omega

theorem Perfect.flip {P} (h : Perfect P) : Perfect (fun r c => P (-r) c) := by
  constructor
  · intro r c h0
    have := h.empty _ _ h0
    have e1 : -(r+1) = -r-1 := by omega
    have e2 : -(r-1) = -r+1 := by omega
    simp only [e1, e2]; exact ⟨this.2.1, this.1, this.2.2.1, this.2.2.2⟩
  · intro r c h0
    have := h.two _ _ h0
    have e1 : -(r+1) = -r-1 := by omega
    have e2 : -(r-1) = -r+1 := by omega
    simp only [e1, e2]; omega

/-- "Empty, snake, empty" in a row is impossible. -/
theorem Perfect.noGap {P} (h : Perfect P) (r c : Int) (h0 : P r c = false) : P r (c+2) = true := by
  cases h2 : P r (c+2) with
  | true => rfl
  | false =>
    exfalso
    have a := h.empty _ _ h0
    have b := h.empty _ _ h2
    have d := h.two _ _ a.2.2.1
    have x1 : c+1+1 = c+2 := by omega
    have x2 : c+1-1 = c := by omega
    have x3 : r+1-1 = r := by omega
    rw [x1, x2, h0, h2] at d
    have e1 : P (r+1) (c+1) = true := by
      cases h3 : P (r+1) (c+1) with
      | true => rfl
      | false => rw [h3] at d; cases h4 : P (r-1) (c+1) <;> rw [h4] at d <;> simp at d
    have f := h.two _ _ e1
    rw [x1, x2, x3, a.1, b.1, a.2.2.1] at f
    simp at f

/-- Two empty cells in diagonal position. -/
def Diag (P : Int → Int → Bool) (r c : Int) : Prop := P r c = false ∧ P (r+1) (c+1) = false

theorem Perfect.diagStep {P} (h : Perfect P) {r c : Int} (d : Diag P r c) : Diag P (r+1) (c+1) := by
  refine ⟨d.2, ?_⟩
  have a := h.empty _ _ d.2
  have t := h.two _ _ a.2.2.1
  have g1 := h.noGap _ _ d.2
  have g2 := h.noGap _ _ d.1
  have x1 : c+1+1+1 = c+1+2 := by omega
  have x2 : c+1+1-1 = c+1 := by omega
  have x3 : r+1-1 = r := by omega
  have x4 : c+1+1 = c+2 := by omega
  rw [x1, x2, x3, g1, d.2, x4, g2] at t
  rw [x4]
  cases h5 : P (r+1+1) (c+2) with
  | false => rfl
  | true => rw [h5] at t; simp at t

theorem Perfect.diagRight {P} (h : Perfect P) {r c : Int} (d : Diag P r c) : Diag P r (c+3) := by
  have a := h.empty _ _ d.1
  have b := h.empty _ _ d.2
  have g := h.noGap _ _ d.1
  have t := h.two _ _ g
  have x1 : c+2+1 = c+3 := by omega
  have x2 : c+2-1 = c+1 := by omega
  have x3 : c+1+1 = c+2 := by omega
  have x4 : c+1-1 = c := by omega
  rw [x3] at b
  rw [x1, x2, b.2.2.1, a.2.2.1] at t
  have e1 : P r (c+3) = false := by
    cases h5 : P r (c+3) with
    | false => rfl
    | true => rw [h5] at t; simp at t
  have e2 : P (r-1) (c+2) = false := by
    cases h5 : P (r-1) (c+2) with
    | false => rfl
    | true => rw [h5, e1] at t; simp at t
  have q : Diag P (r-1) (c+2) := ⟨e2, by
    have : r-1+1 = r := by omega
    rw [this, x1]; exact e1⟩
  have q2 := h.diagStep q
  have y1 : r-1+1 = r := by omega
  rw [y1, x1] at q2
  exact q2

theorem Diag.neg {P} {r c : Int} (d : Diag P r c) : Diag (fun r c => P (-r) (-c)) (-r-1) (-c-1) := by
  constructor
  · have e1 : -(-r-1) = r+1 := by omega
    have e2 : -(-c-1) = c+1 := by omega
    simp only [e1, e2]; exact d.2
  · have e1 : -(-r-1+1) = r := by omega
    have e2 : -(-c-1+1) = c := by omega
    simp only [e1, e2]; exact d.1

theorem Perfect.diagBack {P} (h : Perfect P) {r c : Int} (d : Diag P r c) : Diag P (r-1) (c-1) := by
  have q := (h.neg.diagStep d.neg).neg
  have e1 : -(-r-1+1)-1 = r-1 := by omega
  have e2 : -(-c-1+1)-1 = c-1 := by omega
  rw [e1, e2] at q
  simpa [Diag, Int.neg_neg] using q

theorem Perfect.diagLeft {P} (h : Perfect P) {r c : Int} (d : Diag P r c) : Diag P r (c-3) := by
  have q := (h.neg.diagRight d.neg).neg
  have e1 : -(-r-1)-1 = r := by omega
  have e2 : -(-c-1+3)-1 = c-3 := by omega
  rw [e1, e2] at q
  simpa [Diag, Int.neg_neg] using q

theorem Perfect.diagAll {P} (h : Perfect P) {r c : Int} (d : Diag P r c) (a b : Int) :
    Diag P (r+a) (c+a+3*b) := by
  have s1 : ∀ k : Nat, Diag P (r+k) (c+k) ∧ Diag P (r-k) (c-k) := by
    intro k
    induction k with
    | zero => simpa using d
    | succ k ih =>
      have p := h.diagStep ih.1
      have q := h.diagBack ih.2
      have e1 : r+k+1 = r+((k+1 : Nat) : Int) := by omega
      have e2 : c+k+1 = c+((k+1 : Nat) : Int) := by omega
      have e3 : r-k-1 = r-((k+1 : Nat) : Int) := by omega
      have e4 : c-k-1 = c-((k+1 : Nat) : Int) := by omega
      rw [e1, e2] at p; rw [e3, e4] at q
      exact ⟨p, q⟩
  have s2 : Diag P (r+a) (c+a) := by
    rcases Int.le_total 0 a with ha | ha
    · have := (s1 a.toNat).1
      have e : (a.toNat : Int) = a := by omega
      rwa [e] at this
    · have := (s1 (-a).toNat).2
      have e1 : r - ((-a).toNat : Int) = r+a := by omega
      have e2 : c - ((-a).toNat : Int) = c+a := by omega
      rwa [e1, e2] at this
  have s3 : ∀ k : Nat, Diag P (r+a) (c+a+3*k) ∧ Diag P (r+a) (c+a-3*k) := by
    intro k
    induction k with
    | zero => simpa using s2
    | succ k ih =>
      have p := h.diagRight ih.1
      have q := h.diagLeft ih.2
      have e1 : c+a+3*(k:Int)+3 = c+a+3*((k+1 : Nat) : Int) := by omega
      have e2 : c+a-3*(k:Int)-3 = c+a-3*((k+1 : Nat) : Int) := by omega
      rw [e1] at p; rw [e2] at q
      exact ⟨p, q⟩
  rcases Int.le_total 0 b with hb | hb
  · have := (s3 b.toNat).1
    have e : (b.toNat : Int) = b := by omega
    rwa [e] at this
  · have := (s3 (-b).toNat).2
    have e1 : c + a - 3*((-b).toNat : Int) = c+a+3*b := by omega
    rwa [e1] at this

theorem Perfect.ofDiag {P} (h : Perfect P) {r0 c0 : Int} (d : Diag P r0 c0) (r c : Int) :
    P r c = false ↔ (c - r - (c0 - r0)) % 3 = 0 := by
  have key : ∀ x : Int, (x - r - (c0 - r0)) % 3 = 0 → P r x = false := by
    intro x hx
    have := (h.diagAll d (r - r0) ((x - r - (c0 - r0)) / 3)).1
    have e1 : r0 + (r - r0) = r := by omega
    have e2 : c0 + (r - r0) + 3 * ((x - r - (c0 - r0)) / 3) = x := by omega
    rwa [e1, e2] at this
  constructor
  · intro hf
    have h3 : (c - r - (c0 - r0)) % 3 = 0 ∨ (c - r - (c0 - r0)) % 3 = 1 ∨ (c - r - (c0 - r0)) % 3 = 2 := by omega
    rcases h3 with h3 | h3 | h3
    · exact h3
    · exfalso
      have := (h.empty _ _ (key (c-1) (by omega))).2.2.1
      have e : c-1+1 = c := by omega
      rw [e, hf] at this; simp at this
    · exfalso
      have := (h.empty _ _ (key (c+1) (by omega))).2.2.2
      have e : c+1-1 = c := by omega
      rw [e, hf] at this; simp at this
  · exact key c

/-- **Structure theorem.** In a perfect pattern with an empty cell the empty cells are exactly every third diagonal,
in one of the two diagonal directions. -/
theorem Perfect.structure {P} (h : Perfect P) (r0 c0 : Int) (h0 : P r0 c0 = false) :
    ∃ s a : Int, (s = 1 ∨ s = -1) ∧ ∀ r c, P r c = false ↔ (c - s * r - a) % 3 = 0 := by
  have a := h.empty _ _ h0
  have t := h.two _ _ a.2.2.1
  have g := h.noGap _ _ h0
  have x1 : c0+1+1 = c0+2 := by omega
  have x2 : c0+1-1 = c0 := by omega
  rw [x1, x2, h0, g] at t
  cases h5 : P (r0+1) (c0+1) with
  | false =>
    refine ⟨1, c0 - r0, Or.inl rfl, fun r c => ?_⟩
    rw [h.ofDiag ⟨h0, h5⟩ r c]
    have : c - r - (c0 - r0) = c - 1 * r - (c0 - r0) := by omega
    rw [this]
  | true =>
    have h6 : P (r0-1) (c0+1) = false := by
      cases h6 : P (r0-1) (c0+1) with
      | false => rfl
      | true => rw [h5, h6] at t; simp at t
    have d : Diag (fun r c => P (-r) c) (-r0) c0 := by
      constructor
      · simpa using h0
      · have e : -(-r0+1) = r0-1 := by omega
        simp only [e]; exact h6
    refine ⟨-1, c0 + r0, Or.inr rfl, fun r c => ?_⟩
    have := h.flip.ofDiag d (-r) c
    simp only [Int.neg_neg] at this
    rw [this]
    have : c - -r - (c0 - -r0) = c - -1 * r - (c0 + r0) := by omega
    rw [this]

/-! ### Part 2: from the board to the unrolled board -/

/-- Reads an integer coordinate modulo the board size. -/
def wrap {k : Nat} (hk : 0 < k) (x : Int) : Fin k :=
  ⟨(x % k).toNat, by
    have h1 := Int.emod_nonneg x (b := (k : Int)) (by omega)
    have h2 := Int.emod_lt_of_pos x (b := (k : Int)) (by omega)
    omega⟩

theorem wrap_val {k : Nat} (hk : 0 < k) (x : Int) : ((wrap hk x).val : Int) = x % k := by
  have h1 := Int.emod_nonneg x (b := (k : Int)) (by omega)
  simp only [wrap]; omega

theorem wrap_eq {k : Nat} (hk : 0 < k) {x y : Int} (h : x % k = y % k) : wrap hk x = wrap hk y := by
  apply Fin.ext
  have a := wrap_val hk x
  have b := wrap_val hk y
  omega

theorem wrap_self {k : Nat} (hk : 0 < k) (i : Fin k) : wrap hk (i.val : Int) = i := by
  apply Fin.ext
  have a := wrap_val hk (i.val : Int)
  rw [Int.emod_eq_of_lt (by omega) (by have := i.isLt; omega)] at a
  omega

theorem next_wrap {k : Nat} (hk : 0 < k) (x : Int) : next (wrap hk x) = wrap hk (x+1) := by
  apply Fin.ext
  have a := wrap_val hk x
  have b := wrap_val hk (x+1)
  have c : ((next (wrap hk x)).val : Int) = (x+1) % k := by
    simp only [next, Int.natCast_emod, Int.natCast_add]
    rw [a, Int.emod_add_emod]; rfl
  omega

theorem prev_wrap {k : Nat} (hk : 0 < k) (x : Int) : prev (wrap hk x) = wrap hk (x-1) := by
  apply Fin.ext
  have a := wrap_val hk x
  have b := wrap_val hk (x-1)
  have c : ((prev (wrap hk x)).val : Int) = (x-1) % k := by
    simp only [prev, Int.natCast_emod, Int.natCast_add]
    rw [a, Int.emod_add_emod]
    have : x + ((k - 1 : Nat) : Int) = x - 1 + k := by omega
    rw [this, Int.add_emod_right]
  omega

theorem next_prev {k : Nat} (i : Fin k) : next (prev i) = i := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have h := wrap_self hk i
  rw [← h, prev_wrap, next_wrap]; congr 1; omega

theorem prev_next {k : Nat} (i : Fin k) : prev (next i) = i := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have h := wrap_self hk i
  rw [← h, next_wrap, prev_wrap]; congr 1; omega

/-! ### Part 3: counting -/

/-- Sum of a function over all indices. -/
def sumF {k : Nat} (f : Fin k → Nat) : Nat := ((List.finRange k).map f).sum

theorem listSum_add {α} (l : List α) (f g : α → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sumF_add {k : Nat} (f g : Fin k → Nat) : sumF (fun i => f i + g i) = sumF f + sumF g :=
  listSum_add _ f g

theorem listSum_const {α} (l : List α) (c : Nat) : (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul]; omega

theorem sumF_const {k : Nat} (c : Nat) : sumF (fun _ : Fin k => c) = k * c := by
  simp only [sumF, listSum_const, List.length_finRange]

theorem listSum_zero {α} (l : List α) (f : α → Nat) (h : (l.map f).sum = 0) : ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact ih (by omega) x hx

theorem sumF_zero {k : Nat} (f : Fin k → Nat) (h : sumF f = 0) (i : Fin k) : f i = 0 :=
  listSum_zero _ f h i (List.mem_finRange i)

theorem sumF_perm {k : Nat} (p q : Fin k → Fin k) (h1 : ∀ i, q (p i) = i) (h2 : ∀ i, p (q i) = i)
    (f : Fin k → Nat) : sumF (fun i => f (p i)) = sumF f := by
  have e : (List.finRange k).map (fun i => f (p i)) = ((List.finRange k).map p).map f := by
    rw [List.map_map]; rfl
  unfold sumF
  rw [e]
  apply List.Perm.sum_nat
  apply List.Perm.map
  rw [List.perm_ext_iff_of_nodup]
  · intro a
    constructor
    · intro _; exact List.mem_finRange a
    · intro _; exact List.mem_map.mpr ⟨q a, List.mem_finRange _, h2 a⟩
  · apply List.Pairwise.map p _ (List.nodup_finRange k)
    intro a b hab hp
    exact hab (by rw [← h1 a, ← h1 b, hp])
  · exact List.nodup_finRange k

theorem sumF_next {k : Nat} (f : Fin k → Nat) : sumF (fun i => f (next i)) = sumF f :=
  sumF_perm next prev prev_next next_prev f
theorem sumF_prev {k : Nat} (f : Fin k → Nat) : sumF (fun i => f (prev i)) = sumF f :=
  sumF_perm prev next next_prev prev_next f

theorem countP_sum {α} (l : List α) (p : α → Bool) : l.countP p = (l.map fun x => (p x).toNat).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.countP_cons, List.map_cons, List.sum_cons, ih]
    cases p a <;> simp <;> omega

theorem size_eq (S : Board m n) : size S = sumF fun r => sumF fun c => (S r c).toNat := by
  unfold size sumF
  congr 1
  apply List.map_congr_left
  intro r _
  exact countP_sum _ _

/-- For an empty cell: the number of its empty neighbours. For a snake cell: 0. -/
def touch (S : Board m n) (r : Fin m) (c : Fin n) : Nat := if S r c then 0 else 4 - nbrs S r c

theorem nbrs_le (S : Board m n) (r c) : nbrs S r c ≤ 4 := by
  have h (b : Bool) : b.toNat ≤ 1 := by cases b <;> simp
  have h1 := h (S (next r) c)
  have h2 := h (S (prev r) c)
  have h3 := h (S r (next c))
  have h4 := h (S r (prev c))
  unfold nbrs; omega

/-- Every snake cell is counted once by each of its four neighbours. -/
theorem sum_nbrs (S : Board m n) : (sumF fun r => sumF fun c => nbrs S r c) = 4 * size S := by
  unfold nbrs
  simp only [sumF_add]
  rw [sumF_next (fun r => sumF fun c => (S r c).toNat), sumF_prev (fun r => sumF fun c => (S r c).toNat)]
  have e1 : (sumF fun r => sumF fun c => (S r (next c)).toNat) = size S := by
    rw [size_eq]; congr 1; funext r; exact sumF_next fun c => (S r c).toNat
  have e2 : (sumF fun r => sumF fun c => (S r (prev c)).toNat) = size S := by
    rw [size_eq]; congr 1; funext r; exact sumF_prev fun c => (S r c).toNat
  rw [e1, e2, ← size_eq]; omega

/-- **Counting identity**: 6 · (snake cells) + (touching pairs of empty cells, each counted twice) = 4 · (all cells). -/
theorem counting (S : Board m n) (h2 : ∀ r c, S r c = true → nbrs S r c = 2) :
    6 * size S + (sumF fun r => sumF fun c => touch S r c) = 4 * (m * n) := by
  have pt : ∀ r c, nbrs S r c + touch S r c + (S r c).toNat + (S r c).toNat = 4 := by
    intro r c
    have := nbrs_le S r c
    unfold touch
    cases h : S r c with
    | true => have := h2 r c h; simp; omega
    | false => simp; omega
  have total : (sumF fun r : Fin m => sumF fun c : Fin n =>
      nbrs S r c + touch S r c + (S r c).toNat + (S r c).toNat) = m * (n * 4) := by
    simp only [pt, sumF_const]
  simp only [sumF_add] at total
  rw [sum_nbrs, ← size_eq] at total
  have e4 : m * (n * 4) = 4 * (m * n) := by rw [← Nat.mul_assoc, Nat.mul_comm]
  rw [e4] at total
  show 6 * size S + (sumF fun r => sumF (touch S r)) = 4 * (m * n)
  omega

/-- **Upper bound.** No closed snake covers more than two thirds of the board. -/
theorem ClosedSnake.le {S : Board m n} (h : ClosedSnake S) : 3 * size S ≤ 2 * (m * n) := by
  have := counting S h.two; omega

/-! ### Part 4: a perfect snake forces gcd = 3 -/

/-- The pattern on the unrolled board. -/
def lift (hm : 0 < m) (hn : 0 < n) (S : Board m n) : Int → Int → Bool :=
  fun r c => S (wrap hm r) (wrap hn c)

theorem nbrs_lift (hm : 0 < m) (hn : 0 < n) (S : Board m n) (r c : Int) :
    nbrs S (wrap hm r) (wrap hn c) = (lift hm hn S (r+1) c).toNat + (lift hm hn S (r-1) c).toNat
      + (lift hm hn S r (c+1)).toNat + (lift hm hn S r (c-1)).toNat := by
  simp only [nbrs, next_wrap, prev_wrap, lift]

theorem perfect_lift (hm : 0 < m) (hn : 0 < n) (S : Board m n)
    (h2 : ∀ r c, S r c = true → nbrs S r c = 2) (h0 : ∀ r c, touch S r c = 0) :
    Perfect (lift hm hn S) := by
  constructor
  · intro r c h
    have t := h0 (wrap hm r) (wrap hn c)
    have h' : S (wrap hm r) (wrap hn c) = false := h
    simp only [touch, h', nbrs_lift] at t
    revert t
    cases lift hm hn S (r+1) c <;> cases lift hm hn S (r-1) c <;> cases lift hm hn S r (c+1) <;>
      cases lift hm hn S r (c-1) <;> simp
  · intro r c h
    have t := h2 _ _ h
    rwa [nbrs_lift] at t

theorem next_val {k : Nat} (i : Fin k) : ∃ w : Int, ((next i).val : Int) = i.val + 1 + k * w := by
  refine ⟨-((i.val + 1 : Int) / k), ?_⟩
  have : ((next i).val : Int) = (i.val + 1 : Int) % k := by simp [next]
  rw [this, Int.emod_def, Int.mul_neg]; omega

theorem prev_val {k : Nat} (i : Fin k) : ∃ w : Int, ((prev i).val : Int) = i.val - 1 + k * w := by
  obtain ⟨w, hw⟩ := next_val (prev i)
  rw [next_prev] at hw
  exact ⟨-w, by rw [Int.mul_neg]; omega⟩

/-- The number of the strip (modulo `q`) does not change along a step between two snake cells. -/
theorem strip_step (q x x' e w : Int) (he : e = 1 ∨ e = -1) (hx' : x' = x + e + 3 * (q * w))
    (h1 : x % 3 ≠ 0) (h2 : x' % 3 ≠ 0) : x' / 3 % q = x / 3 % q := by
  have : x' / 3 = x / 3 + q * w := by omega
  rw [this, Int.add_mul_emod_self_left]

theorem gcd_of_perfect (hm : 3 ≤ m) (hn : 3 ≤ n) (S : Board m n) (hS : ClosedSnake S)
    (hsize : 3 * size S = 2 * (m * n)) : Nat.gcd m n = 3 := by
  have hm0 : 0 < m := by omega
  have hn0 : 0 < n := by omega
  -- no two empty cells touch
  have h0 : ∀ r c, touch S r c = 0 := by
    have hc := counting S hS.two
    have : (sumF fun r => sumF fun c => touch S r c) = 0 := by omega
    intro r c
    exact sumF_zero _ (sumF_zero _ this r) c
  have hP := perfect_lift hm0 hn0 S hS.two h0
  -- there is an empty cell
  obtain ⟨r1, c1, h1⟩ := hS.nonempty
  have hex : ∃ r c, lift hm0 hn0 S r c = false := by
    have t := hP.two r1.val c1.val (by simpa [lift, wrap_self] using h1)
    cases e1 : lift hm0 hn0 S (r1.val+1) c1.val with
    | false => exact ⟨_, _, e1⟩
    | true =>
      cases e2 : lift hm0 hn0 S (r1.val-1) c1.val with
      | false => exact ⟨_, _, e2⟩
      | true =>
        cases e3 : lift hm0 hn0 S r1.val (c1.val+1) with
        | false => exact ⟨_, _, e3⟩
        | true => rw [e1, e2, e3] at t; simp at t; omega
  obtain ⟨r0, c0, hf⟩ := hex
  obtain ⟨s, a, hs, hst⟩ := hP.structure r0 c0 hf
  -- 3 divides both sides
  have h3m : m % 3 = 0 := by
    have e : lift hm0 hn0 S (r0+m) c0 = false := by
      have : wrap hm0 (r0+m) = wrap hm0 r0 := wrap_eq hm0 (by rw [Int.add_emod_right])
      simp only [lift, this]; exact hf
    have p := (hst _ _).mp hf
    have q := (hst _ _).mp e
    rcases hs with rfl | rfl <;> omega
  have h3n : n % 3 = 0 := by
    have e : lift hm0 hn0 S r0 (c0+n) = false := by
      have : wrap hn0 (c0+n) = wrap hn0 c0 := wrap_eq hn0 (by rw [Int.add_emod_right])
      simp only [lift, this]; exact hf
    have p := (hst _ _).mp hf
    have q := (hst _ _).mp e
    omega
  obtain ⟨q, hq⟩ : 3 ∣ Nat.gcd m n := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h3m) (Nat.dvd_of_mod_eq_zero h3n)
  have hgpos : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left _ hm0
  obtain ⟨m', hm'⟩ := Nat.gcd_dvd_left m n
  obtain ⟨n', hn'⟩ := Nat.gcd_dvd_right m n
  rw [hq] at hm' hn'
  have hmZ : (m : Int) = 3 * (q * m') := by rw [← Int.mul_assoc]; exact_mod_cast hm'
  have hnZ : (n : Int) = 3 * (q * n') := by rw [← Int.mul_assoc]; exact_mod_cast hn'
  -- coordinates of a cell across the strips
  let X : Fin m → Fin n → Int := fun r c => (c.val : Int) - s * r.val - a
  have hX : ∀ r c, S r c = true → X r c % 3 ≠ 0 := by
    intro r c h hx
    have := (hst r.val c.val).mpr hx
    simp only [lift, wrap_self] at this
    rw [h] at this; simp at this
  have inv : ∀ r c r' c', Linked S r c r' c' → S r' c' = true ∧ X r' c' / 3 % q = X r c / 3 % q := by
    intro r c r' c' hl
    induction hl with
    | start h => exact ⟨h, rfl⟩
    | @down r' c' _ h ih =>
      refine ⟨h, ?_⟩
      rw [← ih.2]
      obtain ⟨w, hw⟩ := next_val r'
      have z : (m : Int) * w = 3 * (q * (m' * w)) := by rw [hmZ]; simp only [Int.mul_assoc]
      refine strip_step q _ _ (-s) (-s * (m' * w)) (by omega) ?_ (hX _ _ ih.1) (hX _ _ h)
      simp only [X]
      rcases hs with rfl | rfl
      · have : (q : Int) * (-1 * (m' * w)) = -(q * (m' * w)) := by simp [Int.mul_neg, Int.neg_mul]
        rw [this]; omega
      · have : (q : Int) * (- -1 * (m' * w)) = q * (m' * w) := by simp
        rw [this]; omega
    | @up r' c' _ h ih =>
      refine ⟨h, ?_⟩
      rw [← ih.2]
      obtain ⟨w, hw⟩ := prev_val r'
      have z : (m : Int) * w = 3 * (q * (m' * w)) := by rw [hmZ]; simp only [Int.mul_assoc]
      refine strip_step q _ _ s (-s * (m' * w)) (by omega) ?_ (hX _ _ ih.1) (hX _ _ h)
      simp only [X]
      rcases hs with rfl | rfl
      · have : (q : Int) * (-1 * (m' * w)) = -(q * (m' * w)) := by simp [Int.mul_neg, Int.neg_mul]
        rw [this]; omega
      · have : (q : Int) * (- -1 * (m' * w)) = q * (m' * w) := by simp
        rw [this]; omega
    | @right r' c' _ h ih =>
      refine ⟨h, ?_⟩
      rw [← ih.2]
      obtain ⟨w, hw⟩ := next_val c'
      have z : (n : Int) * w = 3 * (q * (n' * w)) := by rw [hnZ]; simp only [Int.mul_assoc]
      refine strip_step q _ _ 1 (n' * w) (by omega) ?_ (hX _ _ ih.1) (hX _ _ h)
      simp only [X]; omega
    | @left r' c' _ h ih =>
      refine ⟨h, ?_⟩
      rw [← ih.2]
      obtain ⟨w, hw⟩ := prev_val c'
      have z : (n : Int) * w = 3 * (q * (n' * w)) := by rw [hnZ]; simp only [Int.mul_assoc]
      refine strip_step q _ _ (-1) (n' * w) (by omega) ?_ (hX _ _ ih.1) (hX _ _ h)
      simp only [X]; omega
  -- two cells in neighbouring strips
  have cell : ∀ j : Int, j % 3 = 1 → S (wrap hm0 0) (wrap hn0 (a + j)) = true ∧
      X (wrap hm0 0) (wrap hn0 (a + j)) / 3 % q = j / 3 % q := by
    intro j hj
    constructor
    · cases h : S (wrap hm0 0) (wrap hn0 (a + j)) with
      | true => rfl
      | false =>
        exfalso
        have := (hst 0 (a+j)).mp h
        rw [Int.mul_zero] at this; omega
    · simp only [X]
      rw [wrap_val, wrap_val, Int.emod_def (a+j)]
      have z : (n : Int) * ((a + j) / n) = 3 * (q * (n' * ((a + j) / n))) := by
        rw (occs := .pos [1]) [hnZ]; simp only [Int.mul_assoc]
      rw [z, Int.zero_emod, Int.mul_zero]
      have : (a + j - 3 * (q * (n' * ((a + j) / n))) - 0 - a) / 3 = j / 3 + q * (-(n' * ((a + j) / n))) := by
        rw [Int.mul_neg]; omega
      rw [this, Int.add_mul_emod_self_left]
  have c1 := cell 1 (by omega)
  have c4 := cell 4 (by omega)
  have same := (inv _ _ _ _ (hS.linked _ _ _ _ c1.1 c4.1)).2
  rw [c1.2, c4.2] at same
  have hq1 : q = 1 := by
    rcases Nat.lt_or_ge q 2 with h | h
    · omega
    · exfalso
      have e1 : (1 : Int) / 3 % q = 0 := by simp
      have e2 : (4 : Int) / 3 % q = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [e1, e2] at same; omega
  omega

/-! ### Part 5: if gcd = 3 then a perfect snake exists -/

theorem Linked.isSnake {S : Board m n} {r c r' c'} (h : Linked S r c r' c') : S r' c' = true := by
  cases h <;> assumption

theorem Linked.trans {S : Board m n} {r c r1 c1 r2 c2} (h : Linked S r c r1 c1) (k : Linked S r1 c1 r2 c2) :
    Linked S r c r2 c2 := by
  induction k with
  | start _ => exact h
  | down _ hs ih => exact ih.down hs
  | up _ hs ih => exact ih.up hs
  | right _ hs ih => exact ih.right hs
  | left _ hs ih => exact ih.left hs

theorem Linked.symm {S : Board m n} {r c r' c'} (h : Linked S r c r' c') : Linked S r' c' r c := by
  induction h with
  | start hs => exact .start hs
  | @down r1 c1 h1 hs ih =>
    have := (Linked.start hs).up (by rw [prev_next]; exact h1.isSnake)
    rw [prev_next] at this; exact this.trans ih
  | @up r1 c1 h1 hs ih =>
    have := (Linked.start hs).down (by rw [next_prev]; exact h1.isSnake)
    rw [next_prev] at this; exact this.trans ih
  | @right r1 c1 h1 hs ih =>
    have := (Linked.start hs).left (by rw [prev_next]; exact h1.isSnake)
    rw [prev_next] at this; exact this.trans ih
  | @left r1 c1 h1 hs ih =>
    have := (Linked.start hs).right (by rw [next_prev]; exact h1.isSnake)
    rw [next_prev] at this; exact this.trans ih

theorem bezout (a b : Nat) : ∃ x y : Int, (Nat.gcd a b : Int) = a * x + b * y := by
  induction a, b using Nat.gcd.induction with
  | H0 b => exact ⟨0, 1, by simp⟩
  | H1 a b _ ih =>
    obtain ⟨x, y, h⟩ := ih
    refine ⟨y - (b / a : Int) * x, x, ?_⟩
    rw [Nat.gcd_rec, h, Int.natCast_emod, Int.emod_def, Int.sub_mul, Int.mul_sub, Int.mul_assoc]
    omega

/-- A common shift along the diagonal reaching two prescribed residues (Chinese remainder theorem, gcd = 3). -/
theorem common_shift (hm : 0 < m) (hn : 0 < n) (hg : Nat.gcd m n = 3) (d1 d2 : Int) (hd : (d2 - d1) % 3 = 0) :
    ∃ t : Nat, (t : Int) % m = d1 % m ∧ (t : Int) % n = d2 % n := by
  obtain ⟨x, y, hxy⟩ := bezout m n
  rw [hg] at hxy
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hd
  have hmn : 0 < (m : Int) * n := Int.mul_pos (by omega) (by omega)
  have h1 : d1 + m * (x * k) = d2 + n * (-(y * k)) := by
    have : ((3 : Nat) : Int) * k = (m * x + n * y) * k := by rw [hxy]
    rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc] at this
    rw [Int.mul_neg]; omega
  refine ⟨((d1 + m * (x * k)) % (m * n)).toNat, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_emod_of_dvd _ (Int.dvd_mul_right _ _),
      Int.add_mul_emod_self_left]
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_emod_of_dvd _ (Int.dvd_mul_left _ _), h1,
      Int.add_mul_emod_self_left]

/-- The staircase pattern: a cell is empty when `column + 2 * row` is a multiple of 3. -/
def staircase (m n : Nat) : Board m n := fun r c => decide ((c.val + 2 * r.val) % 3 ≠ 0)

theorem lift_staircase (hm : 0 < m) (hn : 0 < n) (h3m : m % 3 = 0) (h3n : n % 3 = 0) (r c : Int) :
    lift hm hn (staircase m n) r c = decide ((c - r) % 3 ≠ 0) := by
  have a := wrap_val hm r
  have b := wrap_val hn c
  obtain ⟨m', hm'⟩ := Nat.dvd_of_mod_eq_zero h3m
  obtain ⟨n', hn'⟩ := Nat.dvd_of_mod_eq_zero h3n
  have a' : ((wrap hm r).val : Int) % 3 = r % 3 := by
    rw [a]; exact Int.emod_emod_of_dvd _ ⟨m', by omega⟩
  have b' : ((wrap hn c).val : Int) % 3 = c % 3 := by
    rw [b]; exact Int.emod_emod_of_dvd _ ⟨n', by omega⟩
  simp only [lift, staircase, decide_eq_decide]
  omega

theorem perfect_of_gcd (hm : 3 ≤ m) (hn : 3 ≤ n) (hg : Nat.gcd m n = 3) :
    ClosedSnake (staircase m n) ∧ 3 * size (staircase m n) = 2 * (m * n) := by
  have hm0 : 0 < m := by omega
  have hn0 : 0 < n := by omega
  have h3m : m % 3 = 0 := Nat.mod_eq_zero_of_dvd (hg ▸ Nat.gcd_dvd_left m n)
  have h3n : n % 3 = 0 := Nat.mod_eq_zero_of_dvd (hg ▸ Nat.gcd_dvd_right m n)
  have L := lift_staircase hm0 hn0 h3m h3n
  have cellL : ∀ (r : Fin m) (c : Fin n), staircase m n r c = lift hm0 hn0 (staircase m n) r.val c.val := by
    intro r c; simp only [lift, wrap_self]
  have nb : ∀ (r : Fin m) (c : Fin n), nbrs (staircase m n) r c =
      (decide (((c.val : Int) - (r.val + 1)) % 3 ≠ 0)).toNat + (decide (((c.val : Int) - (r.val - 1)) % 3 ≠ 0)).toNat
      + (decide (((c.val : Int) + 1 - r.val) % 3 ≠ 0)).toNat + (decide (((c.val : Int) - 1 - r.val) % 3 ≠ 0)).toNat := by
    intro r c
    have := nbrs_lift hm0 hn0 (staircase m n) r.val c.val
    rw [wrap_self, wrap_self, L, L, L, L] at this
    exact this
  have three : ∀ x : Int, x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by intro x; omega
  have two : ∀ r c, staircase m n r c = true → nbrs (staircase m n) r c = 2 := by
    intro r c h
    rw [cellL, L] at h
    have h := of_decide_eq_true h
    rw [nb]
    rcases three ((c.val : Int) - r.val) with e | e | e
    · exact absurd e h
    · have e1 : ((c.val : Int) - (r.val + 1)) % 3 = 0 := by omega
      have e2 : ((c.val : Int) - (r.val - 1)) % 3 = 2 := by omega
      have e3 : ((c.val : Int) + 1 - r.val) % 3 = 2 := by omega
      have e4 : ((c.val : Int) - 1 - r.val) % 3 = 0 := by omega
      rw [e1, e2, e3, e4]; decide
    · have e1 : ((c.val : Int) - (r.val + 1)) % 3 = 1 := by omega
      have e2 : ((c.val : Int) - (r.val - 1)) % 3 = 0 := by omega
      have e3 : ((c.val : Int) + 1 - r.val) % 3 = 0 := by omega
      have e4 : ((c.val : Int) - 1 - r.val) % 3 = 1 := by omega
      rw [e1, e2, e3, e4]; decide
  have t0 : ∀ r c, touch (staircase m n) r c = 0 := by
    intro r c
    unfold touch
    cases h : staircase m n r c with
    | true => simp
    | false =>
      rw [cellL, L] at h
      have h := of_decide_eq_false h
      have e : ((c.val : Int) - r.val) % 3 = 0 := by omega
      have e1 : ((c.val : Int) - (r.val + 1)) % 3 = 2 := by omega
      have e2 : ((c.val : Int) - (r.val - 1)) % 3 = 1 := by omega
      have e3 : ((c.val : Int) + 1 - r.val) % 3 = 1 := by omega
      have e4 : ((c.val : Int) - 1 - r.val) % 3 = 2 := by omega
      rw [nb, e1, e2, e3, e4]; decide
  -- walking down the staircase
  have walk : ∀ r c : Int, (c - r) % 3 = 1 → ∀ t : Nat,
      Linked (staircase m n) (wrap hm0 r) (wrap hn0 c) (wrap hm0 (r+t)) (wrap hn0 (c+t)) := by
    intro r c hrc t
    have on : ∀ r c : Int, (c - r) % 3 ≠ 0 → staircase m n (wrap hm0 r) (wrap hn0 c) = true := by
      intro r c h
      have := L r c
      simp only [lift] at this
      rw [this]; exact decide_eq_true h
    induction t with
    | zero => simpa using Linked.start (on r c (by omega))
    | succ t ih =>
      have s1 := ih.right (by rw [next_wrap]; exact on _ _ (by omega))
      have s2 := s1.down (by rw [next_wrap, next_wrap]; exact on _ _ (by omega))
      rw [next_wrap, next_wrap] at s2
      have e1 : r + (t : Int) + 1 = r + ((t + 1 : Nat) : Int) := by omega
      have e2 : c + (t : Int) + 1 = c + ((t + 1 : Nat) : Int) := by omega
      rwa [e1, e2] at s2
  -- every snake cell is linked to a cell with column - row = 1 (mod 3)
  have base : ∀ (r : Fin m) (c : Fin n), staircase m n r c = true → ∃ c' : Int, (c' - r.val) % 3 = 1 ∧
      Linked (staircase m n) r c (wrap hm0 r.val) (wrap hn0 c') := by
    intro r c h
    have h' := h
    rw [cellL, L] at h
    have h := of_decide_eq_true h
    rcases three ((c.val : Int) - r.val) with e | e | e
    · exact absurd e h
    · exact ⟨c.val, e, by rw [wrap_self, wrap_self]; exact .start h'⟩
    · refine ⟨(c.val : Int) - 1, by omega, ?_⟩
      have p : prev c = wrap hn0 ((c.val : Int) - 1) := by
        have := prev_wrap hn0 (c.val : Int)
        rwa [wrap_self] at this
      rw [wrap_self, ← p]
      refine (Linked.start h').left ?_
      rw [p]
      have := L r.val ((c.val : Int) - 1)
      simp only [lift, wrap_self] at this
      rw [this]; exact decide_eq_true (by omega)
  refine ⟨⟨⟨wrap hm0 0, wrap hn0 1, ?_⟩, two, ?_⟩, ?_⟩
  · have := L 0 1
    simp only [lift] at this
    rw [this]; decide
  · intro r c r' c' h h'
    obtain ⟨x, hx, lx⟩ := base r c h
    obtain ⟨y, hy, ly⟩ := base r' c' h'
    obtain ⟨t, ht1, ht2⟩ := common_shift hm0 hn0 hg ((r'.val : Int) - r.val) (y - x) (by omega)
    have w := walk r.val x hx t
    have e1 : wrap hm0 ((r.val : Int) + t) = wrap hm0 r'.val := by
      apply wrap_eq
      rw [Int.add_emod, ht1, ← Int.add_emod]; congr 1; omega
    have e2 : wrap hn0 (x + t) = wrap hn0 y := by
      apply wrap_eq
      rw [Int.add_emod, ht2, ← Int.add_emod]; congr 1; omega
    rw [e1, e2] at w
    exact (lx.trans w).trans ly.symm
  · have hc := counting _ two
    have : (sumF fun r => sumF fun c => touch (staircase m n) r c) = 0 := by
      simp only [t0, sumF_const, Nat.mul_zero]
    omega

/-- **Main theorem.** On an `m × n` board with wrapped edges (`m, n ≥ 3`) no closed snake covers more than two thirds
of the cells, and a closed snake covering exactly two thirds exists if and only if `gcd m n = 3`. -/
theorem perfect_snake (m n : Nat) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (∀ S : Board m n, ClosedSnake S → 3 * size S ≤ 2 * (m * n)) ∧
    ((∃ S : Board m n, ClosedSnake S ∧ 3 * size S = 2 * (m * n)) ↔ Nat.gcd m n = 3) :=
  ⟨fun _ h => h.le,
   fun ⟨S, hS, h⟩ => gcd_of_perfect hm hn S hS h,
   fun h => ⟨staircase m n, perfect_of_gcd hm hn h⟩⟩

end TorusSnake

#print axioms TorusSnake.perfect_snake
