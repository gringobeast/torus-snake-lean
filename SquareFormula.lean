/-
The longest closed snake on an n x n board with wrapped edges, for n = 5, 8, 11, 14, ... (n = 2 mod 3).

Main theorem (`TorusSnake.square_formula`): the maximum length is exactly n (2n - 1) / 3.
This gives the terms 15, 40, 77, 126, 187, ... of OEIS A357358; the bound extends to m x n boards (`TorusSnake.upper_bound`).

Idea of the upper bound: count the pairs of touching empty cells. Three neighbouring rows always contain enough of them
(`three_rows`); this is proved with a finite table, checked by Lean, that bounds the cost of every walk along the rows.
Idea of the example: membership of a cell depends only on column + 2 * row (mod n).

Checked with Lean 4.33.0. No library is needed besides the file PerfectSnake.lean next to this one.
The proof was written by Claude (an AI system by Anthropic) and checked by Lean.
-/

import PerfectSnake

namespace TorusSnake

variable {m n : Nat}

/-! ### Part 1: a finite certificate for three neighbouring rows

Three neighbouring rows are read column by column. A state is a pair of neighbouring columns (6 bits). The tables below hold, for five
groups of starting states, a lower bound for the cost of a walk of length 0, 1, 2 (mod 3) from the group to each state. -/

/-- 1 if both cells are empty, otherwise 0. -/
def emp (x y : Bool) : Nat := if x || y then 0 else 1

def code (a b c a' b' c' : Bool) : Nat :=
  a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * a'.toNat + 16 * b'.toNat + 32 * c'.toNat

def group (s : Nat) : Nat := (33592524920403375008501416961744155402655858150045959180185178505399513088 >>> (4 * s)) % 16

def table : Nat → Nat
  | 0 => 139277442943485072866225113256835642904125558395408111496902928929266709421277502362311843951062181730919485594742066743715142203237964741791621880629493706551962647326230528
  | 1 => 141329771002912582478490474644340760085885417119420638583199640387624744185713393034851867832666486914210543003843124387015322010181103739214108475043074837062406531896592676
  | 2 => 141313731662100949369445582377164633900035810135028136579853063145493178909487607038491939531786046503148632770223304744200635842030345226903291912211318010677582240194316068
  | 3 => 132621116545747386058776243693953638733975744337670599728958748350693324909185994188347797161315984488560179603666444249097903875196562543497189113540579260078793847434527012
  | 4 => 132515681467818645076130024921953365913525432164164150303181341863315618224467357611017332831823433658258501520328024260322679261626773480636209480882455191840170991053326116
  | _ => 0

def bound (g k s : Nat) : Nat := (table g >>> (3 * (64 * k + s))) % 8

/-- Empty pairs met at column `(a, b, c)` followed by column `(a', b', c')`: twice the two vertical pairs, plus the horizontal
pairs, where the middle row counts twice. -/
def cost (a b c a' b' c' : Bool) : Nat :=
  2 * emp a b + 2 * emp b c + emp a a' + 2 * emp b b' + emp c c'

/-- What the snake condition says about the middle one of three neighbouring columns. -/
def legal (a b c a' b' c' a'' b'' c'' : Bool) : Bool :=
  (!b' || a'.toNat + c'.toNat + b.toNat + b''.toNat == 2) &&
  (!a' || decide (b'.toNat + a.toNat + a''.toNat ≤ 2)) &&
  (!c' || decide (b'.toNat + c.toNat + c''.toNat ≤ 2))

theorem bound_step : ∀ (g : Fin 5) (k : Fin 3) (a b c a' b' c' a'' b'' c'' : Bool),
    legal a b c a' b' c' a'' b'' c'' = true →
    bound g.val ((k.val + 1) % 3) (code a' b' c' a'' b'' c'') ≤
      bound g.val k.val (code a b c a' b' c') + cost a' b' c' a'' b'' c'' := by
  decide +kernel

theorem bound_ends : ∀ (a b c a' b' c' : Bool), group (code a b c a' b' c') < 5 ∧
    bound (group (code a b c a' b' c')) 0 (code a b c a' b' c') = 0 ∧
    bound (group (code a b c a' b' c')) 2 (code a b c a' b' c') = 4 := by
  decide +kernel

/-- Sum of `f 0, ..., f (k-1)`. -/
def natSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => natSum f k + f k

/-- **Three-row inequality.** For `n = 2 (mod 3)` three neighbouring cyclic rows have total cost at least 4. -/
theorem three_rows (hn : n % 3 = 2) (x y z : Nat → Bool)
    (hx : ∀ c, x (c + n) = x c) (hy : ∀ c, y (c + n) = y c) (hz : ∀ c, z (c + n) = z c)
    (hl : ∀ c, legal (x c) (y c) (z c) (x (c+1)) (y (c+1)) (z (c+1)) (x (c+2)) (y (c+2)) (z (c+2)) = true) :
    4 ≤ natSum (fun c => cost (x (c+1)) (y (c+1)) (z (c+1)) (x (c+2)) (y (c+2)) (z (c+2))) n := by
  obtain ⟨hg, h0, h2⟩ := bound_ends (x 0) (y 0) (z 0) (x 1) (y 1) (z 1)
  generalize hG : group (code (x 0) (y 0) (z 0) (x 1) (y 1) (z 1)) = g at hg h0 h2
  have walk : ∀ k : Nat, bound g (k % 3) (code (x k) (y k) (z k) (x (k+1)) (y (k+1)) (z (k+1))) ≤
      natSum (fun c => cost (x (c+1)) (y (c+1)) (z (c+1)) (x (c+2)) (y (c+2)) (z (c+2))) k := by
    intro k
    induction k with
    | zero => simp only [Nat.zero_mod, natSum]; rw [Nat.zero_add, h0]; exact Nat.le_refl 0
    | succ k ih =>
      have s := bound_step ⟨g, hg⟩ ⟨k % 3, Nat.mod_lt _ (by omega)⟩ _ _ _ _ _ _ _ _ _ (hl k)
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

theorem sum_val {k : Nat} (g : Nat → Nat) : ((List.finRange k).map fun i => g i.val).sum = natSum g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.finRange_succ_last, List.map_append, List.map_map, List.sum_append]
    simp only [natSum, ← ih]
    simp [Function.comp_def]

theorem sumF_natSum (hn : 0 < n) (f : Fin n → Nat) : sumF f = natSum (fun c => f (wrap hn (c : Int))) n := by
  rw [← sum_val]
  unfold sumF
  congr 1
  apply List.map_congr_left
  intro i _
  rw [wrap_self]

theorem emp_comm (x y : Bool) : emp x y = emp y x := by cases x <;> cases y <;> rfl

theorem touch_eq (S : Board m n) (r c) : touch S r c = emp (S r c) (S (next r) c) + emp (S r c) (S (prev r) c)
    + emp (S r c) (S r (next c)) + emp (S r c) (S r (prev c)) := by
  unfold touch nbrs emp
  cases S r c <;> cases S (next r) c <;> cases S (prev r) c <;> cases S r (next c) <;> cases S r (prev c) <;> rfl

/-- Empty pairs between row `r` and the next row. -/
def vert (S : Board m n) (r : Fin m) : Nat := sumF fun c => emp (S r c) (S (next r) c)
/-- Empty pairs inside row `r`. -/
def horiz (S : Board m n) (r : Fin m) : Nat := sumF fun c => emp (S r c) (S r (next c))

theorem sum_touch (S : Board m n) :
    (sumF fun r => sumF fun c => touch S r c) = 2 * sumF (vert S) + 2 * sumF (horiz S) := by
  simp only [touch_eq, sumF_add]
  have e1 : (sumF fun r => sumF fun c => emp (S r c) (S (prev r) c)) = sumF (vert S) := by
    rw [← sumF_next (fun r => sumF fun c => emp (S r c) (S (prev r) c))]
    congr 1; funext r
    simp only [prev_next, vert]
    congr 1; funext c; exact emp_comm _ _
  have e2 : (sumF fun r => sumF fun c => emp (S r c) (S r (prev c))) = sumF (horiz S) := by
    congr 1; funext r
    rw [← sumF_next (fun c => emp (S r c) (S r (prev c)))]
    simp only [prev_next, horiz]
    congr 1; funext c; exact emp_comm _ _
  have e3 : (sumF fun r => sumF fun c => emp (S r c) (S (next r) c)) = sumF (vert S) := rfl
  have e4 : (sumF fun r => sumF fun c => emp (S r c) (S r (next c))) = sumF (horiz S) := rfl
  rw [e1, e2, e3, e4]; omega

theorem rows_cost (hn : n % 3 = 2) (S : Board m n) (h2 : ∀ r c, S r c = true → nbrs S r c = 2) (r : Fin m) :
    4 ≤ 2 * vert S r + 2 * vert S (next r) + horiz S r + 2 * horiz S (next r) + horiz S (next (next r)) := by
  have hn0 : 0 < n := by omega
  let r1 := next r
  let r2 := next r1
  let f : Fin n → Nat := fun c => cost (S r c) (S r1 c) (S r2 c) (S r (next c)) (S r1 (next c)) (S r2 (next c))
  have hf : sumF f = 2 * vert S r + 2 * vert S r1 + horiz S r + 2 * horiz S r1 + horiz S r2 := by
    have two (g : Fin n → Nat) : (sumF fun c => 2 * g c) = 2 * sumF g := by
      have : (fun c => 2 * g c) = fun c => g c + g c := by funext c; omega
      rw [this, sumF_add]; omega
    simp only [f, cost, sumF_add, two]; rfl
  show 4 ≤ 2 * vert S r + 2 * vert S r1 + horiz S r + 2 * horiz S r1 + horiz S r2
  rw [← hf, ← sumF_next f, sumF_natSum hn0]
  have per : ∀ (q : Fin m) (c : Nat), S q (wrap hn0 ((c + n : Nat) : Int)) = S q (wrap hn0 (c : Int)) := by
    intro q c; congr 1; apply wrap_eq; rw [Int.natCast_add, Int.add_emod_right]
  have key := three_rows hn (fun c => S r (wrap hn0 (c : Int))) (fun c => S r1 (wrap hn0 (c : Int)))
    (fun c => S r2 (wrap hn0 (c : Int))) (per r) (per r1) (per r2) ?_
  · have nx : ∀ c : Nat, next (wrap hn0 (c : Int)) = wrap hn0 ((c + 1 : Nat) : Int) := by
      intro c; rw [next_wrap]; rfl
    simp only [f, nx]
    exact key
  · intro c
    have nx : wrap hn0 ((c + 2 : Nat) : Int) = next (wrap hn0 ((c + 1 : Nat) : Int)) := by
      rw [next_wrap]; rfl
    have pv : wrap hn0 (c : Int) = prev (wrap hn0 ((c + 1 : Nat) : Int)) := by
      rw [prev_wrap]; congr 1; omega
    simp only [nx, pv]
    generalize wrap hn0 ((c + 1 : Nat) : Int) = i
    have a := h2 r i
    have b := h2 r1 i
    have d := h2 r2 i
    unfold nbrs at a b d
    have p1 : prev r1 = r := prev_next r
    have p2 : prev r2 = r1 := prev_next r1
    rw [p1] at b; rw [p2] at d
    change S r i = true → (S r1 i).toNat + _ + _ + _ = 2 at a
    change S r1 i = true → (S r2 i).toNat + _ + _ + _ = 2 at b
    simp only [legal, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq]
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

theorem sumF_le {k : Nat} (f g : Fin k → Nat) (h : ∀ i, f i ≤ g i) : sumF f ≤ sumF g := by
  unfold sumF
  induction List.finRange k with
  | nil => exact Nat.le_refl _
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; have := h a; omega

/-- **Upper bound** on an `m × n` board with `n = 2 (mod 3)`: at most `m (2n - 1) / 3` cells. -/
theorem upper_bound (hn : n % 3 = 2) (S : Board m n) (h2 : ∀ r c, S r c = true → nbrs S r c = 2) :
    3 * size S + m ≤ 2 * (m * n) := by
  have hc := counting S h2
  rw [sum_touch] at hc
  have h := sumF_le _ _ (rows_cost hn S h2)
  have two (g : Fin m → Nat) : (sumF fun c => 2 * g c) = 2 * sumF g := by
    have : (fun c => 2 * g c) = fun c => g c + g c := by funext c; omega
    rw [this, sumF_add]; omega
  simp only [sumF_const, sumF_add, two] at h
  rw [sumF_next (vert S), sumF_next (horiz S), sumF_next (fun r => horiz S (next r)), sumF_next (horiz S)] at h
  have e1 : sumF (fun r => vert S r) = sumF (vert S) := rfl
  have e2 : sumF (fun r => horiz S r) = sumF (horiz S) := rfl
  rw [e1, e2] at h
  omega

/-! ### Part 3: a closed snake that reaches the bound when `n = 2 (mod 3)` -/

/-- The diagonal snake: whether a cell belongs to it depends only on `v = (column + 2 * row) mod n`. -/
def diagonal (n : Nat) : Board n n := fun r c =>
  decide ((c.val + 2 * r.val) % n = 0 ∨ ((c.val + 2 * r.val) % n % 3 ≠ 0 ∧ (c.val + 2 * r.val) % n ≠ 1))

def OnV (v : Int) : Prop := v = 0 ∨ (v % 3 ≠ 0 ∧ v ≠ 1)
instance (v : Int) : Decidable (OnV v) := inferInstanceAs (Decidable (v = 0 ∨ (v % 3 ≠ 0 ∧ v ≠ 1)))

theorem diagonal_wrap (hn : 0 < n) (r c : Int) :
    diagonal n (wrap hn r) (wrap hn c) = decide (OnV ((c + 2 * r) % n)) := by
  have a := wrap_val hn r
  have b := wrap_val hn c
  have h : (((wrap hn c).val + 2 * (wrap hn r).val) % n : Nat) = (c + 2 * r) % (n : Int) := by
    rw [Int.natCast_emod, Int.natCast_add, Int.natCast_mul, a, b]
    simp [Int.add_emod, Int.mul_emod]
  unfold diagonal OnV
  apply decide_eq_decide.mpr
  rw [← h]
  omega

/-- Reducing a number that is less than `n` out of range. -/
theorem emod_near {n x v d : Int} (e : x % n = v) (h1 : -n ≤ v + d) (h2 : v + d < 2 * n) :
    (x + d) % n = if v + d < 0 then v + d + n else if v + d < n then v + d else v + d - n := by
  rw [← Int.emod_add_emod, e]
  split
  · rw [← Int.add_emod_right, Int.emod_eq_of_lt] <;> omega
  · split
    · rw [Int.emod_eq_of_lt] <;> omega
    · rw [← Int.sub_emod_right, Int.emod_eq_of_lt] <;> omega

theorem toNat_decide (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by
  split <;> simp_all

theorem ite_01 (p : Prop) [Decidable p] : (p ∧ (if p then 1 else 0) = 1) ∨ (¬p ∧ (if p then 1 else 0) = 0) := by
  by_cases h : p <;> simp [h]

theorem on_down {n v : Int} (_ : 5 ≤ n) (h3 : n % 3 = 2) (v0 : 0 ≤ v) (v1 : v < n) :
    OnV (if v + 2 < 0 then v + 2 + n else if v + 2 < n then v + 2 else v + 2 - n) ↔ v % 3 ≠ 1 := by
  rw [if_neg (by omega)]; unfold OnV; split <;> omega

theorem on_up {n v : Int} (h5 : 5 ≤ n) (h3 : n % 3 = 2) (v0 : 0 ≤ v) (v1 : v < n) :
    OnV (if v + -2 < 0 then v + -2 + n else if v + -2 < n then v + -2 else v + -2 - n) ↔
      v = 1 ∨ v = 2 ∨ (4 ≤ v ∧ v % 3 ≠ 2) := by
  unfold OnV; split
  · omega
  · rw [if_pos (by omega)]; omega

theorem on_right {n v : Int} (h5 : 5 ≤ n) (h3 : n % 3 = 2) (v0 : 0 ≤ v) (v1 : v < n) :
    OnV (if v + 1 < 0 then v + 1 + n else if v + 1 < n then v + 1 else v + 1 - n) ↔
      v = n - 1 ∨ (v ≠ 0 ∧ v % 3 ≠ 2) := by
  rw [if_neg (by omega)]; unfold OnV; split <;> omega

theorem on_left {n v : Int} (h5 : 5 ≤ n) (h3 : n % 3 = 2) (v0 : 0 ≤ v) (v1 : v < n) :
    OnV (if v + -1 < 0 then v + -1 + n else if v + -1 < n then v + -1 else v + -1 - n) ↔
      v = 0 ∨ v = 1 ∨ (3 ≤ v ∧ v % 3 ≠ 1) := by
  unfold OnV; split
  · omega
  · rw [if_pos (by omega)]; omega

theorem nbrs_diagonal (hn : 0 < n) (hn5 : 5 ≤ n) (r c : Fin n) (v : Int) (e : ((c.val : Int) + 2 * r.val) % n = v) :
    nbrs (diagonal n) r c =
      (if OnV (if v + 2 < 0 then v + 2 + n else if v + 2 < n then v + 2 else v + 2 - n) then 1 else 0) +
      (if OnV (if v + -2 < 0 then v + -2 + n else if v + -2 < n then v + -2 else v + -2 - n) then 1 else 0) +
      (if OnV (if v + 1 < 0 then v + 1 + n else if v + 1 < n then v + 1 else v + 1 - n) then 1 else 0) +
      (if OnV (if v + -1 < 0 then v + -1 + n else if v + -1 < n then v + -1 else v + -1 - n) then 1 else 0) := by
  have v0 : 0 ≤ v := by rw [← e]; exact Int.emod_nonneg _ (by omega)
  have v1 : v < n := by rw [← e]; exact Int.emod_lt_of_pos _ (by omega)
  have h := nbrs_lift hn hn (diagonal n) r.val c.val
  rw [wrap_self, wrap_self] at h
  simp only [lift, diagonal_wrap, toNat_decide] at h
  rw [h, ← emod_near e (by omega) (by omega), ← emod_near e (by omega) (by omega), ← emod_near e (by omega) (by omega),
    ← emod_near e (by omega) (by omega)]
  have e1 : (c.val : Int) + 2 * (r.val + 1) = c.val + 2 * r.val + 2 := by omega
  have e2 : (c.val : Int) + 2 * (r.val - 1) = c.val + 2 * r.val + -2 := by omega
  have e3 : (c.val : Int) + 1 + 2 * r.val = c.val + 2 * r.val + 1 := by omega
  have e4 : (c.val : Int) - 1 + 2 * r.val = c.val + 2 * r.val + -1 := by omega
  rw [e1, e2, e3, e4]

theorem diagonal_cell (hn : 0 < n) (r c : Fin n) (v : Int) (e : ((c.val : Int) + 2 * r.val) % n = v) :
    diagonal n r c = decide (OnV v) := by
  have h := diagonal_wrap hn r.val c.val
  rw [wrap_self, wrap_self, e] at h
  exact h

theorem diagonal_two (h5 : 5 ≤ n) (h3 : n % 3 = 2) (r c : Fin n) (h : diagonal n r c = true) :
    nbrs (diagonal n) r c = 2 := by
  have hn : 0 < n := by omega
  generalize e : ((c.val : Int) + 2 * r.val) % n = v
  have v0 : 0 ≤ v := by rw [← e]; exact Int.emod_nonneg _ (by omega)
  have v1 : v < n := by rw [← e]; exact Int.emod_lt_of_pos _ (by omega)
  rw [diagonal_cell hn r c v e] at h
  have h := of_decide_eq_true h
  rw [nbrs_diagonal hn h5 r c v e]
  have h5' : (5 : Int) ≤ n := by omega
  have h3' : (n : Int) % 3 = 2 := by omega
  simp only [on_down h5' h3' v0 v1, on_up h5' h3' v0 v1, on_right h5' h3' v0 v1, on_left h5' h3' v0 v1]
  have i1 := ite_01 (v % 3 ≠ 1)
  have i2 := ite_01 (v = 1 ∨ v = 2 ∨ (4 ≤ v ∧ v % 3 ≠ 2))
  have i3 := ite_01 (v = n - 1 ∨ (v ≠ 0 ∧ v % 3 ≠ 2))
  have i4 := ite_01 (v = 0 ∨ v = 1 ∨ (3 ≤ v ∧ v % 3 ≠ 1))
  generalize (if v % 3 ≠ 1 then 1 else 0) = j1 at *
  generalize (if v = 1 ∨ v = 2 ∨ (4 ≤ v ∧ v % 3 ≠ 2) then 1 else 0) = j2 at *
  generalize (if v = n - 1 ∨ (v ≠ 0 ∧ v % 3 ≠ 2) then 1 else 0) = j3 at *
  generalize (if v = 0 ∨ v = 1 ∨ (3 ≤ v ∧ v % 3 ≠ 1) then 1 else 0) = j4 at *
  clear e
  unfold OnV at h
  omega

theorem diagonal_touch (h5 : 5 ≤ n) (h3 : n % 3 = 2) (r c : Fin n) :
    touch (diagonal n) r c = (if ((c.val : Int) + 2 * r.val) % n = 1 then 1 else 0)
      + (if ((c.val : Int) + 2 * r.val) % n = 3 then 1 else 0) := by
  have hn : 0 < n := by omega
  generalize e : ((c.val : Int) + 2 * r.val) % n = v
  have v0 : 0 ≤ v := by rw [← e]; exact Int.emod_nonneg _ (by omega)
  have v1 : v < n := by rw [← e]; exact Int.emod_lt_of_pos _ (by omega)
  unfold touch
  rw [diagonal_cell hn r c v e, nbrs_diagonal hn h5 r c v e]
  have h5' : (5 : Int) ≤ n := by omega
  have h3' : (n : Int) % 3 = 2 := by omega
  simp only [on_down h5' h3' v0 v1, on_up h5' h3' v0 v1, on_right h5' h3' v0 v1, on_left h5' h3' v0 v1]
  have i1 := ite_01 (v % 3 ≠ 1)
  have i2 := ite_01 (v = 1 ∨ v = 2 ∨ (4 ≤ v ∧ v % 3 ≠ 2))
  have i3 := ite_01 (v = n - 1 ∨ (v ≠ 0 ∧ v % 3 ≠ 2))
  have i4 := ite_01 (v = 0 ∨ v = 1 ∨ (3 ≤ v ∧ v % 3 ≠ 1))
  generalize (if v % 3 ≠ 1 then 1 else 0) = j1 at *
  generalize (if v = 1 ∨ v = 2 ∨ (4 ≤ v ∧ v % 3 ≠ 2) then 1 else 0) = j2 at *
  generalize (if v = n - 1 ∨ (v ≠ 0 ∧ v % 3 ≠ 2) then 1 else 0) = j3 at *
  generalize (if v = 0 ∨ v = 1 ∨ (3 ≤ v ∧ v % 3 ≠ 1) then 1 else 0) = j4 at *
  clear e
  by_cases o : OnV v
  · unfold OnV at o
    rw [if_neg (show ¬ v = 1 by omega), if_neg (show ¬ v = 3 by omega)]; simp [OnV, o]
  · have k1 := ite_01 (v = 1)
    have k3 := ite_01 (v = 3)
    generalize (if v = 1 then 1 else 0) = l1 at *
    generalize (if v = 3 then 1 else 0) = l3 at *
    simp only [o, decide_false, Bool.false_eq_true, if_false]
    unfold OnV at o
    omega

theorem natSum_add (f g : Nat → Nat) (k : Nat) : natSum (fun i => f i + g i) k = natSum f k + natSum g k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [natSum, ih]; omega

theorem natSum_single (a : Nat) (k : Nat) : natSum (fun i => if i = a then 1 else 0) k = if a < k then 1 else 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [natSum, ih]
    by_cases h1 : a < k
    · rw [if_pos h1, if_neg (by omega), if_pos (by omega)]
    · by_cases h2 : k = a
      · rw [if_neg h1, if_pos h2, if_pos (by omega)]
      · rw [if_neg h1, if_neg h2, if_neg (by omega)]

theorem diagonal_size (h5 : 5 ≤ n) (h3 : n % 3 = 2) : 3 * size (diagonal n) = n * (2 * n - 1) := by
  have hn : 0 < n := by omega
  have hc := counting _ (diagonal_two h5 h3)
  have row : ∀ r : Fin n, (sumF fun c => touch (diagonal n) r c) = 2 := by
    intro r
    let f : Fin n → Nat := fun v => (if v.val = 1 then 1 else 0) + (if v.val = 3 then 1 else 0)
    have hf : sumF f = 2 := by
      have := sum_val (k := n) (fun v => (if v = 1 then 1 else 0) + (if v = 3 then 1 else 0))
      rw [natSum_add, natSum_single, natSum_single] at this
      show ((List.finRange n).map f).sum = 2
      rw [this, if_pos (by omega), if_pos (by omega)]
    rw [← hf, ← sumF_perm (fun c => wrap hn (c.val + 2 * r.val)) (fun c => wrap hn (c.val - 2 * r.val)) _ _ f]
    · congr 1; funext c
      rw [diagonal_touch h5 h3]
      have := wrap_val hn ((c.val : Int) + 2 * r.val)
      have a1 : (wrap hn ((c.val : Int) + 2 * r.val)).val = 1 ↔ ((c.val : Int) + 2 * r.val) % n = 1 := by omega
      have a3 : (wrap hn ((c.val : Int) + 2 * r.val)).val = 3 ↔ ((c.val : Int) + 2 * r.val) % n = 3 := by omega
      simp only [f, a1, a3]
    · intro i
      rw [← wrap_self hn i]; apply wrap_eq
      rw [wrap_val, wrap_self, Int.emod_sub_emod]; congr 1; omega
    · intro i
      rw [← wrap_self hn i]; apply wrap_eq
      rw [wrap_val, wrap_self, Int.emod_add_emod]; congr 1; omega
  have : (sumF fun r => sumF fun c => touch (diagonal n) r c) = n * 2 := by
    simp only [row, sumF_const]
  rw [this] at hc
  rw [Nat.mul_sub]
  have : n * (2 * n) = 2 * (n * n) := by rw [Nat.mul_left_comm]
  omega

theorem diagonal_linked (h5 : 5 ≤ n) (h3 : n % 3 = 2) (r c r' c' : Fin n) (h : diagonal n r c = true)
    (h' : diagonal n r' c' = true) : Linked (diagonal n) r c r' c' := by
  have hn : 0 < n := by omega
  let S := diagonal n
  let W : Int → Fin n := wrap hn
  obtain ⟨t, ht⟩ : ∃ t : Nat, n = 3 * t + 2 := ⟨n / 3, by omega⟩
  -- the value of `v` decides membership
  have on : ∀ (r c v : Int), c + 2 * r = v → 0 ≤ v → v < n → OnV v → S (W r) (W c) = true := by
    intro r c v e a b o
    show diagonal n (wrap hn r) (wrap hn c) = true
    rw [diagonal_wrap, e, Int.emod_eq_of_lt a b]; exact decide_eq_true o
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
  -- one period of the snake, starting from the cell with `v = 0` in row `r`
  have walk : ∀ (r : Int) (i : Nat), i < t →
      Linked S (W r) (W (-2*r)) (W (r+1+i)) (W (-2*r+i)) ∧ Linked S (W r) (W (-2*r)) (W (r+1+i+1)) (W (-2*r+i)) := by
    intro r i
    induction i with
    | zero =>
      intro hi
      have a : Linked S (W r) (W (-2*r)) (W r) (W (-2*r)) := .start (on _ _ 0 (by omega) (by omega) (by omega) (Or.inl rfl))
      have b := down _ _ _ _ a (on _ _ 2 (by omega) (by omega) (by omega) (Or.inr (by omega)))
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
  have start : ∀ r : Int, Linked S (W r) (W (-2*r)) (W r) (W (-2*r)) := fun r =>
    .start (on _ _ 0 (by omega) (by omega) (by omega) (Or.inl rfl))
  -- the next cell with `v = 0`
  have period : ∀ r : Int, Linked S (W r) (W (-2*r)) (W (r+(t+1))) (W (-2*(r+(t+1)))) := by
    intro r
    have a := (walk r (t-1) (by omega)).2
    have e1 : r + 1 + ((t - 1 : Nat) : Int) + 1 = r + (t + 1) := by omega
    have e2 : W (-2 * (r + (t+1))) = W (-2 * r + ((t - 1 : Nat) : Int) + 1) := by
      apply wrap_eq
      have : -2 * r + ((t - 1 : Nat) : Int) + 1 = -2 * (r + (t+1)) + n := by omega
      rw [this, Int.add_emod_right]
    have s : S (W (r + (t+1))) (W (-2 * (r + (t+1)))) = true :=
      on _ _ 0 (by omega) (by omega) (by omega) (Or.inl rfl)
    rw [e1] at a
    rw [e2] at s ⊢
    exact right _ _ _ _ a s
  have step : ∀ r : Int, Linked S (W r) (W (-2*r)) (W (r+1)) (W (-2*(r+1))) := by
    intro r
    have a := ((period r).trans (period _)).trans (period _)
    have e1 : W (r+(t+1)+(t+1)+(t+1)) = W (r+1) := by
      apply wrap_eq
      have : r+(t+1)+(t+1)+(t+1) = (r + 1) + (n : Int) := by omega
      rw [this, Int.add_emod_right]
    have e2 : W (-2*(r+(t+1)+(t+1)+(t+1))) = W (-2*(r+1)) := by
      apply wrap_eq
      have : -2*(r+(t+1)+(t+1)+(t+1)) = -2*(r + 1) + (n : Int) * (-2) := by omega
      rw [this, Int.add_mul_emod_self_left]
    rw [e1, e2] at a; exact a
  have fromZero : ∀ k : Nat, Linked S (W 0) (W (-2*0)) (W k) (W (-2*k)) := by
    intro k
    induction k with
    | zero => exact start 0
    | succ k ih => exact ih.trans (step k)
  have zero : ∀ r : Int, Linked S (W 0) (W (-2*0)) (W r) (W (-2*r)) := by
    intro r
    have a := fromZero (r % n).toNat
    have e : ((r % n).toNat : Int) = r % n := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    rw [e] at a
    have e1 : W (r % n) = W r := by apply wrap_eq; exact Int.emod_emod _ _
    have e2 : W (-2 * (r % n)) = W (-2 * r) := by apply wrap_eq; simp [Int.mul_emod]
    rw [e1, e2] at a; exact a
  -- every snake cell is reached
  have all : ∀ (a b : Fin n), diagonal n a b = true → Linked S (W 0) (W (-2*0)) a b := by
    intro a b hab
    generalize e : ((b.val : Int) + 2 * a.val) % n = v at *
    have v0 : 0 ≤ v := by rw [← e]; exact Int.emod_nonneg _ (by omega)
    have v1 : v < n := by rw [← e]; exact Int.emod_lt_of_pos _ (by omega)
    rw [diagonal_cell hn a b v e] at hab
    have o := of_decide_eq_true hab
    have col : ∀ x : Int, x = -2 * a.val + v → W x = b := by
      intro x hx
      rw [← wrap_self hn b]; apply wrap_eq
      rw [hx, ← e, Int.add_emod_emod]; congr 1; omega
    have rowa : W a.val = a := wrap_self hn a
    unfold OnV at o
    by_cases c0 : v = 0
    · have := zero a.val
      rw [rowa, col (-2 * a.val) (by omega)] at this; exact this
    · by_cases c2 : v % 3 = 2
      · have q := (walk (a.val - 1 - (v / 3).toNat) (v / 3).toNat (by omega)).1
        have := (zero _).trans q
        rw [col (-2 * (a.val - 1 - (v / 3).toNat) + (v / 3).toNat) (by omega)] at this
        have e1 : (a.val : Int) - 1 - (v / 3).toNat + 1 + (v / 3).toNat = a.val := by omega
        rw [e1, rowa] at this; exact this
      · have q := (walk (a.val - 2 - (v / 3 - 1).toNat) (v / 3 - 1).toNat (by omega)).2
        have := (zero _).trans q
        rw [col (-2 * (a.val - 2 - (v / 3 - 1).toNat) + (v / 3 - 1).toNat) (by omega)] at this
        have e1 : (a.val : Int) - 2 - (v / 3 - 1).toNat + 1 + (v / 3 - 1).toNat + 1 = a.val := by omega
        rw [e1, rowa] at this; exact this
  exact (all r c h).symm.trans (all r' c' h')

theorem diagonal_closed (h5 : 5 ≤ n) (h3 : n % 3 = 2) : ClosedSnake (diagonal n) := by
  have hn : 0 < n := by omega
  refine ⟨⟨wrap hn 0, wrap hn 0, ?_⟩, diagonal_two h5 h3, fun r c r' c' => diagonal_linked h5 h3 r c r' c'⟩
  rw [diagonal_wrap]; simp [OnV]

/-- **The square formula.** For `n = 5, 8, 11, 14, ...` the longest closed snake on the `n × n` board with wrapped edges has
exactly `n (2n - 1) / 3` cells. -/
theorem square_formula (n : Nat) (h5 : 5 ≤ n) (h3 : n % 3 = 2) :
    (∀ S : Board n n, ClosedSnake S → 3 * size S ≤ n * (2 * n - 1)) ∧
    (∃ S : Board n n, ClosedSnake S ∧ 3 * size S = n * (2 * n - 1)) := by
  refine ⟨fun S hS => ?_, diagonal n, diagonal_closed h5 h3, diagonal_size h5 h3⟩
  have := upper_bound h3 S hS.two
  rw [Nat.mul_sub]
  have e : n * (2 * n) = 2 * (n * n) := by rw [Nat.mul_left_comm]
  omega

end TorusSnake

#print axioms TorusSnake.square_formula
