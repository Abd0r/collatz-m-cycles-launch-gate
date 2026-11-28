/-
  Half 1 (Track 2): Exact Product Identity & Eliahou Bounds in Nat.

  Proves (sorry-free, standard axioms only):
  1. `orbit_prod_identity`: Along any Syracuse orbit with values `vals`,
       2^(sum exps) * (vals.prod) = (vals.map (q * · + 1)).prod  (for a cycle)
  2. `eliahou_upper_bound`: For any cycle with minimum element `n_min`,
       2^S * n_min^k <= (q * n_min + 1)^k
  3. `eliahou_lower_bound`: For any cycle with maximum element `n_max`,
       (q * n_max + 1)^k <= 2^S * n_max^k
-/

import CollatzCycles.CycleEquation

namespace CollatzCycles

/-- Inductive witness of an explicit Syracuse orbit recording every intermediate value. -/
inductive OrbitTrace (q : Nat) : List Nat → List Nat → Nat → Prop
  | nil (n : Nat) : OrbitTrace q [] [] n
  | cons {n n₁ m a : Nat} {vals rest : List Nat}
      (hstep : 2 ^ a * n₁ = q * n + 1)
      (hrest : OrbitTrace q (n₁ :: vals) rest m) :
      OrbitTrace q (n :: n₁ :: vals) (a :: rest) m
  | single {n m a : Nat}
      (hstep : 2 ^ a * m = q * n + 1) :
      OrbitTrace q [n] [a] m

/-- Every `OrbitTrace` induces an `IsSyracuseOrbit` with the same endpoints and exponents. -/
theorem OrbitTrace.toSyracuseOrbit {q m : Nat} {vals exps : List Nat}
    (h : OrbitTrace q vals exps m) :
    match vals with
    | [] => exps = []
    | n :: _ => IsSyracuseOrbit q n exps m := by
  induction h with
  | nil n => rfl
  | @cons n n₁ m a vals rest hstep hrest ih =>
    exact IsSyracuseOrbit.cons hstep ih
  | @single n m a hstep =>
    exact IsSyracuseOrbit.cons hstep (IsSyracuseOrbit.nil m)

/-- The length of `vals` equals the length of `exps` in an `OrbitTrace`. -/
theorem OrbitTrace.length_eq {q m : Nat} {vals exps : List Nat}
    (h : OrbitTrace q vals exps m) :
    vals.length = exps.length := by
  induction h with
  | nil _ => rfl
  | cons _ _ ih => simp [ih]
  | single _ => rfl

/-- Exact product identity along an orbit from `n_start` to `m`:
    2^(exps.sum) * (tail_vals * m) = (vals.map (q * · + 1)).prod.
    For a cycle (m = head of vals), this simplifies to:
      2^(exps.sum) * vals.prod = (vals.map (q * · + 1)).prod. -/
theorem OrbitTrace.prod_identity_aux {q m : Nat} {vals exps : List Nat}
    (h : OrbitTrace q vals exps m) :
    match vals with
    | [] => True
    | n :: rest_vals =>
      2 ^ exps.sum * (rest_vals.prod * m) = ((n :: rest_vals).map (fun x => q * x + 1)).prod := by
  induction h with
  | nil _ => trivial
  | @single n m a hstep =>
    simp [hstep]
  | @cons n n₁ m a vals rest hstep hrest ih =>
    simp only [List.sum_cons, List.prod_cons, List.map_cons]
    rw [Nat.pow_add]
    have hrearr :
        2 ^ a * 2 ^ rest.sum * (n₁ * vals.prod * m) =
        (2 ^ a * n₁) * (2 ^ rest.sum * (vals.prod * m)) := by
      ac_rfl
    rw [hrearr, hstep, ih]
    simp [List.map_cons, List.prod_cons]

/-- Exact Cycle Product Identity:
    For a closed cycle starting and ending at `n`,
      2^(exps.sum) * vals.prod = (vals.map (fun x => q * x + 1)).prod. -/
theorem cycle_prod_identity {q n : Nat} {rest_vals exps : List Nat}
    (h : OrbitTrace q (n :: rest_vals) exps n) :
    2 ^ exps.sum * (n :: rest_vals).prod = ((n :: rest_vals).map (fun x => q * x + 1)).prod := by
  have haux := h.prod_identity_aux
  simp only [List.prod_cons]
  have hcomm : rest_vals.prod * n = n * rest_vals.prod := Nat.mul_comm _ _
  rw [← hcomm]
  exact haux

/-- Helper: product of positive numbers is positive. -/
theorem list_prod_pos : ∀ {l : List Nat}, (∀ x ∈ l, x > 0) → l.prod > 0
  | [], _ => by simp
  | x :: xs, hall => by
    simp only [List.prod_cons]
    have hx : x > 0 := hall x (List.Mem.head _)
    have hxs : xs.prod > 0 := list_prod_pos (fun y hy => hall y (List.Mem.tail _ hy))
    exact Nat.mul_pos hx hxs

/-- Helper: pointwise bound `(q * x + 1) * n_min <= (q * n_min + 1) * x` for `n_min <= x`. -/
theorem step_upper_bound {q x n_min : Nat} (hle : n_min ≤ x) :
    (q * x + 1) * n_min ≤ (q * n_min + 1) * x := by
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul]
  have h1 : q * x * n_min = q * n_min * x := by ac_rfl
  omega

/-- Helper: pointwise bound `(q * n_max + 1) * x <= (q * x + 1) * n_max` for `x <= n_max`. -/
theorem step_lower_bound {q x n_max : Nat} (hle : x ≤ n_max) :
    (q * n_max + 1) * x ≤ (q * x + 1) * n_max := by
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul]
  have h1 : q * n_max * x = q * x * n_max := by ac_rfl
  omega

/-- List-product version of the upper bound:
    (l.map (q * · + 1)).prod * n_min^(l.length) <= (q * n_min + 1)^(l.length) * l.prod. -/
theorem list_prod_upper_bound {q n_min : Nat} :
    ∀ (l : List Nat), (∀ x ∈ l, n_min ≤ x) →
      (l.map (fun x => q * x + 1)).prod * n_min ^ l.length ≤
      (q * n_min + 1) ^ l.length * l.prod
  | [], _ => by simp
  | x :: xs, hall => by
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.pow_succ]
    have hx : n_min ≤ x := hall x (List.Mem.head _)
    have hxs := list_prod_upper_bound (q := q) (n_min := n_min) xs (fun y hy => hall y (List.Mem.tail _ hy))
    have hstep := step_upper_bound (q := q) hx
    have hmul := Nat.mul_le_mul hstep hxs
    have hlhs :
        (q * x + 1) * n_min * ((xs.map (fun y => q * y + 1)).prod * n_min ^ xs.length) =
        (q * x + 1) * (xs.map (fun y => q * y + 1)).prod * (n_min ^ xs.length * n_min) := by
      ac_rfl
    have hrhs :
        (q * n_min + 1) * x * ((q * n_min + 1) ^ xs.length * xs.prod) =
        (q * n_min + 1) ^ xs.length * (q * n_min + 1) * (x * xs.prod) := by
      ac_rfl
    rw [← hlhs, ← hrhs]
    exact hmul

/-- List-product version of the lower bound:
    (q * n_max + 1)^(l.length) * l.prod <= (l.map (q * · + 1)).prod * n_max^(l.length). -/
theorem list_prod_lower_bound {q n_max : Nat} :
    ∀ (l : List Nat), (∀ x ∈ l, x ≤ n_max) →
      (q * n_max + 1) ^ l.length * l.prod ≤
      (l.map (fun x => q * x + 1)).prod * n_max ^ l.length
  | [], _ => by simp
  | x :: xs, hall => by
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.pow_succ]
    have hx : x ≤ n_max := hall x (List.Mem.head _)
    have hxs := list_prod_lower_bound (q := q) (n_max := n_max) xs (fun y hy => hall y (List.Mem.tail _ hy))
    have hstep := step_lower_bound (q := q) hx
    have hmul := Nat.mul_le_mul hstep hxs
    have hlhs :
        (q * n_max + 1) * x * ((q * n_max + 1) ^ xs.length * xs.prod) =
        (q * n_max + 1) ^ xs.length * (q * n_max + 1) * (x * xs.prod) := by
      ac_rfl
    have hrhs :
        (q * x + 1) * n_max * ((xs.map (fun y => q * y + 1)).prod * n_max ^ xs.length) =
        (q * x + 1) * (xs.map (fun y => q * y + 1)).prod * (n_max ^ xs.length * n_max) := by
      ac_rfl
    rw [← hlhs, ← hrhs]
    exact hmul

/-- Eliahou's Exact Upper Bound in Nat:
    If every element of a positive cycle satisfies `n_min <= x`, then
      2^S * n_min^k <= (q * n_min + 1)^k. -/
theorem eliahou_upper_bound {q n n_min : Nat} {rest_vals exps : List Nat}
    (h : OrbitTrace q (n :: rest_vals) exps n)
    (hpos : ∀ x ∈ (n :: rest_vals), x > 0)
    (hmin : ∀ x ∈ (n :: rest_vals), n_min ≤ x) :
    2 ^ exps.sum * n_min ^ exps.length ≤ (q * n_min + 1) ^ exps.length := by
  have hprod := cycle_prod_identity h
  have hlen : (n :: rest_vals).length = exps.length := h.length_eq
  have hub := list_prod_upper_bound (q := q) (n_min := n_min) (n :: rest_vals) hmin
  rw [hlen, ← hprod] at hub
  have hrearr :
      2 ^ exps.sum * (n :: rest_vals).prod * n_min ^ exps.length =
      (2 ^ exps.sum * n_min ^ exps.length) * (n :: rest_vals).prod := by
    ac_rfl
  rw [hrearr] at hub
  exact Nat.le_of_mul_le_mul_right hub (list_prod_pos hpos)

/-- Eliahou's Exact Lower Bound in Nat:
    If every element of a positive cycle satisfies `x <= n_max`, then
      (q * n_max + 1)^k <= 2^S * n_max^k. -/
theorem eliahou_lower_bound {q n n_max : Nat} {rest_vals exps : List Nat}
    (h : OrbitTrace q (n :: rest_vals) exps n)
    (hpos : ∀ x ∈ (n :: rest_vals), x > 0)
    (hmax : ∀ x ∈ (n :: rest_vals), x ≤ n_max) :
    (q * n_max + 1) ^ exps.length ≤ 2 ^ exps.sum * n_max ^ exps.length := by
  have hprod := cycle_prod_identity h
  have hlen : (n :: rest_vals).length = exps.length := h.length_eq
  have hlb := list_prod_lower_bound (q := q) (n_max := n_max) (n :: rest_vals) hmax
  rw [hlen, ← hprod] at hlb
  have hrearr :
      2 ^ exps.sum * (n :: rest_vals).prod * n_max ^ exps.length =
      (2 ^ exps.sum * n_max ^ exps.length) * (n :: rest_vals).prod := by
    ac_rfl
  rw [hrearr] at hlb
  exact Nat.le_of_mul_le_mul_right hlb (list_prod_pos hpos)

end CollatzCycles
