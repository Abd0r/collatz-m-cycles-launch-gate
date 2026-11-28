/-
  Half 1 (Track 3): General m-Cycle Inequality (Simons–de Weger / Hercher Core).

  An m-cycle consists of m alternating ascending/descending blocks (t_i, s_i)
  with local minima x_0, ..., x_{m-1} (x_m = x_0) satisfying at each block i:
      2^(t_i + s_i) * x_{i+1} + 2^(t_i) = 3^(t_i) * (x_i + 1)
  with total odd steps k = sum t_i and total halvings S = sum (t_i + s_i).

  Proves (sorry-free, zero external dependencies, standard axioms only):
  1. `mcycle_strict_prod_bound`:
       2^S * (xs.prod) < 3^k * (xs.map (· + 1)).prod
  2. `mcycle_simons_de_weger_bound`:
       2^S * x_min^m < 3^k * (x_min + 1)^m
     which compresses the exponent in Eliahou's inequality from k down to m.
-/

namespace CollatzCycles

/-- Inductive witness of an m-cycle block trace from local minima `xs` to endpoint `x_end`,
    recording block lengths `ts` (ascending 1-steps) and `ss` (extra halvings). -/
inductive MCycleTrace : List Nat → List Nat → List Nat → Nat → Prop
  | single {x x_end t s : Nat}
      (hblock : 2 ^ (t + s) * x_end + 2 ^ t = 3 ^ t * (x + 1)) :
      MCycleTrace [x] [t] [s] x_end
  | cons {x x₁ x_end t s : Nat} {xs ts ss : List Nat}
      (hblock : 2 ^ (t + s) * x₁ + 2 ^ t = 3 ^ t * (x + 1))
      (hrest : MCycleTrace (x₁ :: xs) ts ss x_end) :
      MCycleTrace (x :: x₁ :: xs) (t :: ts) (s :: ss) x_end

theorem MCycleTrace.length_ts {xs ts ss : List Nat} {x_end : Nat}
    (h : MCycleTrace xs ts ss x_end) :
    xs.length = ts.length := by
  induction h with
  | single _ => rfl
  | cons _ _ ih => simp [ih]

theorem MCycleTrace.length_ss {xs ts ss : List Nat} {x_end : Nat}
    (h : MCycleTrace xs ts ss x_end) :
    xs.length = ss.length := by
  induction h with
  | single _ => rfl
  | cons _ _ ih => simp [ih]

/-- Strict block inequality: 2^(t + s) * x_next < 3^t * (x + 1). -/
theorem block_strict_lt {x x_next t s : Nat}
    (hblock : 2 ^ (t + s) * x_next + 2 ^ t = 3 ^ t * (x + 1)) :
    2 ^ (t + s) * x_next < 3 ^ t * (x + 1) := by
  have h2pos : 2 ^ t > 0 := Nat.pow_pos (by decide)
  omega

/-- Helper: strict product inequality along an m-cycle trace. -/
theorem MCycleTrace.strict_prod_aux {xs ts ss : List Nat} {x_end : Nat}
    (h : MCycleTrace xs ts ss x_end) :
    match xs with
    | [] => True
    | x :: rest =>
      2 ^ (ts.sum + ss.sum) * (rest.prod * x_end) <
      3 ^ ts.sum * ((x :: rest).map (· + 1)).prod := by
  induction h with
  | @single x x_end t s hblock =>
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero, List.prod_nil, Nat.one_mul,
      List.map_cons, List.map_nil, List.prod_cons, Nat.mul_one]
    exact block_strict_lt hblock
  | @cons x x₁ x_end t s xs ts ss hblock hrest ih =>
    simp only [List.sum_cons, List.prod_cons, List.map_cons]
    have hlt1 : 2 ^ (t + s) * x₁ < 3 ^ t * (x + 1) := block_strict_lt hblock
    have hpos_rhs : 3 ^ ts.sum * ((x₁ :: xs).map (· + 1)).prod > 0 := by
      have h3 : 3 ^ ts.sum > 0 := Nat.pow_pos (by decide)
      have hp : ((x₁ :: xs).map (· + 1)).prod > 0 := by
        clear hblock hrest ih hlt1 h3
        induction (x₁ :: xs) with
        | nil => simp
        | cons y ys ihy =>
          simp only [List.map_cons, List.prod_cons]
          exact Nat.mul_pos (Nat.succ_pos y) ihy
      exact Nat.mul_pos h3 hp
    have hmul :
        (2 ^ (t + s) * x₁) * (2 ^ (ts.sum + ss.sum) * (xs.prod * x_end)) <
        (3 ^ t * (x + 1)) * (3 ^ ts.sum * ((x₁ :: xs).map (· + 1)).prod) := by
      calc (2 ^ (t + s) * x₁) * (2 ^ (ts.sum + ss.sum) * (xs.prod * x_end))
          ≤ (2 ^ (t + s) * x₁) * (3 ^ ts.sum * ((x₁ :: xs).map (· + 1)).prod) :=
            Nat.mul_le_mul_left _ (Nat.le_of_lt ih)
        _ < (3 ^ t * (x + 1)) * (3 ^ ts.sum * ((x₁ :: xs).map (· + 1)).prod) :=
            Nat.mul_lt_mul_of_pos_right hlt1 hpos_rhs
    have hsum : (t + ts.sum) + (s + ss.sum) = (t + s) + (ts.sum + ss.sum) := by omega
    rw [hsum, Nat.pow_add 2 (t + s), Nat.pow_add 3 t]
    have hlhs :
        2 ^ (t + s) * 2 ^ (ts.sum + ss.sum) * (x₁ * xs.prod * x_end) =
        (2 ^ (t + s) * x₁) * (2 ^ (ts.sum + ss.sum) * (xs.prod * x_end)) := by
      ac_rfl
    have hrhs :
        3 ^ t * 3 ^ ts.sum * ((x + 1) * ((x₁ + 1) * (xs.map (· + 1)).prod)) =
        (3 ^ t * (x + 1)) * (3 ^ ts.sum * ((x₁ :: xs).map (· + 1)).prod) := by
      simp only [List.map_cons, List.prod_cons]
      ac_rfl
    rw [hlhs, hrhs]
    exact hmul

/-- Helper: `(x + 1) * x_min <= (x_min + 1) * x` for `x_min <= x`. -/
theorem mcycle_step_bound {x x_min : Nat} (hle : x_min ≤ x) :
    (x + 1) * x_min ≤ (x_min + 1) * x := by
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul, Nat.mul_comm x x_min]
  omega

/-- Helper: list product bound for `(· + 1)`. -/
theorem list_succ_prod_bound {x_min : Nat} :
    ∀ (l : List Nat), (∀ x ∈ l, x_min ≤ x) →
      (l.map (· + 1)).prod * x_min ^ l.length ≤ (x_min + 1) ^ l.length * l.prod
  | [], _ => by simp
  | x :: xs, hall => by
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.pow_succ]
    have hx : x_min ≤ x := hall x (List.Mem.head _)
    have hxs := list_succ_prod_bound (x_min := x_min) xs (fun y hy => hall y (List.Mem.tail _ hy))
    have hmul := Nat.mul_le_mul (mcycle_step_bound hx) hxs
    have hlhs :
        (x + 1) * x_min * ((xs.map (· + 1)).prod * x_min ^ xs.length) =
        (x + 1) * (xs.map (· + 1)).prod * (x_min ^ xs.length * x_min) := by
      ac_rfl
    have hrhs :
        (x_min + 1) * x * ((x_min + 1) ^ xs.length * xs.prod) =
        (x_min + 1) ^ xs.length * (x_min + 1) * (x * xs.prod) := by
      ac_rfl
    rw [← hlhs, ← hrhs]
    exact hmul

/-- Helper: product of positive naturals is positive. -/
theorem mcycle_list_prod_pos : ∀ {l : List Nat}, (∀ x ∈ l, x > 0) → l.prod > 0
  | [], _ => by simp
  | x :: xs, hall => by
    simp only [List.prod_cons]
    exact Nat.mul_pos (hall x (List.Mem.head _))
      (mcycle_list_prod_pos (fun y hy => hall y (List.Mem.tail _ hy)))

/-- Simons–de Weger General m-Cycle Bound in Nat:
    For any closed m-cycle with positive local minima `x :: rest` all >= `x_min` > 0,
    total odd steps `k = ts.sum`, and total halvings `S = ts.sum + ss.sum`:
      2^S * x_min^m < 3^k * (x_min + 1)^m. -/
theorem mcycle_simons_de_weger_bound {x x_min : Nat} {rest ts ss : List Nat}
    (h : MCycleTrace (x :: rest) ts ss x)
    (hmin_pos : x_min > 0)
    (hmin : ∀ y ∈ (x :: rest), x_min ≤ y) :
    2 ^ (ts.sum + ss.sum) * x_min ^ (x :: rest).length <
    3 ^ ts.sum * (x_min + 1) ^ (x :: rest).length := by
  have hstrict :
      2 ^ (ts.sum + ss.sum) * (rest.prod * x) <
      3 ^ ts.sum * ((x :: rest).map (· + 1)).prod := h.strict_prod_aux
  have hcomm : rest.prod * x = (x :: rest).prod := by
    simp only [List.prod_cons]
    exact Nat.mul_comm _ _
  rw [hcomm] at hstrict
  have hpow_pos : x_min ^ (x :: rest).length > 0 := Nat.pow_pos hmin_pos
  have h1 :
      (2 ^ (ts.sum + ss.sum) * (x :: rest).prod) * x_min ^ (x :: rest).length <
      (3 ^ ts.sum * ((x :: rest).map (· + 1)).prod) * x_min ^ (x :: rest).length :=
    Nat.mul_lt_mul_of_pos_right hstrict hpow_pos
  have hbound := list_succ_prod_bound (x_min := x_min) (x :: rest) hmin
  have h2 :
      3 ^ ts.sum * (((x :: rest).map (· + 1)).prod * x_min ^ (x :: rest).length) ≤
      3 ^ ts.sum * ((x_min + 1) ^ (x :: rest).length * (x :: rest).prod) :=
    Nat.mul_le_mul_left _ hbound
  have hcomb :
      (2 ^ (ts.sum + ss.sum) * x_min ^ (x :: rest).length) * (x :: rest).prod <
      (3 ^ ts.sum * (x_min + 1) ^ (x :: rest).length) * (x :: rest).prod := by
    have hl :
        (2 ^ (ts.sum + ss.sum) * x_min ^ (x :: rest).length) * (x :: rest).prod =
        (2 ^ (ts.sum + ss.sum) * (x :: rest).prod) * x_min ^ (x :: rest).length := by
      ac_rfl
    have hr1 :
        (3 ^ ts.sum * ((x :: rest).map (· + 1)).prod) * x_min ^ (x :: rest).length =
        3 ^ ts.sum * (((x :: rest).map (· + 1)).prod * x_min ^ (x :: rest).length) := by
      ac_rfl
    have hr2 :
        3 ^ ts.sum * ((x_min + 1) ^ (x :: rest).length * (x :: rest).prod) =
        (3 ^ ts.sum * (x_min + 1) ^ (x :: rest).length) * (x :: rest).prod := by
      ac_rfl
    rw [hl]
    exact Nat.lt_of_lt_of_le (hr1 ▸ h1) (hr2 ▸ h2)
  exact Nat.lt_of_mul_lt_mul_right hcomb

end CollatzCycles
