/-
  Half 1 (Track 1 + Track 3): Exact 3-Adic Valuation Parity & Doubled-Floor
  m-Cycle Bound for Bounded-Exponent (a_j in {1, 2}, i.e. all s_i = 1) Cycles.

  Proves (sorry-free, zero external dependencies, standard axioms only):
  1. `two_pow_mod_three`: 2^s % 3 = if s % 2 = 0 then 1 else 2.
  2. `three_dvd_h_iff_even_s`: For any compressed m-cycle step
       2^(t_next + s) * h_next = 3^t * h + (2^s - 1)   with t >= 1,
     we have:  3 ∣ h_next ↔ 2 ∣ s.
  3. `s_one_mod_four`: For any s = 1 compressed step with t_next >= 1,
       4 ∣ (3^t * h + 1).
  4. `s_one_doubled_floor_bound`: For any closed m-cycle with all s_i = 1
     (equivalently all Syracuse exponents a_j in {1, 2}) and all local minima
     x_i >= x_min:
       2^(k + m) * (2 * x_min + 1)^m <= 3^k * (2 * x_min + 2)^m,
     doubling the effective verification floor from x_min to 2 * x_min + 1.
-/

namespace CollatzCycles

/-- Exact residue of 2^s modulo 3. -/
theorem two_pow_mod_three (s : Nat) : 2 ^ s % 3 = if s % 2 = 0 then 1 else 2 := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    split <;> rename_i h
    · have hodd : (s + 1) % 2 ≠ 0 := by omega
      simp [hodd]
    · have heven : (s + 1) % 2 = 0 := by omega
      simp [heven]

/-- 3 divides (2^s - 1) if and only if s is even. -/
theorem three_dvd_two_pow_sub_one_iff (s : Nat) : 3 ∣ (2 ^ s - 1) ↔ 2 ∣ s := by
  have h2pos : 2 ^ s ≥ 1 := Nat.one_le_pow s 2 (by decide)
  have hmod := two_pow_mod_three s
  constructor
  · intro ⟨q, hq⟩
    have hrem : 2 ^ s % 3 = 1 := by omega
    rw [hrem] at hmod
    split at hmod
    · rename_i hev
      exact Nat.dvd_of_mod_eq_zero hev
    · omega
  · intro ⟨r, hr⟩
    have hev : s % 2 = 0 := by omega
    simp [hev] at hmod
    exact Nat.dvd_of_mod_eq_zero (by omega)

/-- Coprimality of 3 and 2^e. -/
theorem coprime_three_two_pow (e : Nat) : Nat.Coprime 3 (2 ^ e) :=
  (by decide : Nat.Coprime 3 2).pow_right e

/-- Exact 3-Adic Valuation Parity Theorem for the Compressed m-Cycle System:
    For any compressed step 2^(t_next + s) * h_next = 3^t * h + (2^s - 1) with t >= 1,
      3 ∣ h_next ↔ 2 ∣ s. -/
theorem three_dvd_h_iff_even_s {h h_next t t_next s : Nat}
    (ht : t ≥ 1)
    (hstep : 2 ^ (t_next + s) * h_next = 3 ^ t * h + (2 ^ s - 1)) :
    3 ∣ h_next ↔ 2 ∣ s := by
  have h3pow : 3 ∣ 3 ^ t := by
    cases t with
    | zero => omega
    | succ t' =>
      rw [Nat.pow_succ]
      exact ⟨3 ^ t', Nat.mul_comm _ _⟩
  have h3term : 3 ∣ 3 ^ t * h := Nat.dvd_trans h3pow (Nat.dvd_mul_right _ _)
  have hlhs_iff : 3 ∣ (2 ^ (t_next + s) * h_next) ↔ 3 ∣ h_next := by
    constructor
    · intro hdvd
      exact (coprime_three_two_pow (t_next + s)).dvd_of_dvd_mul_left hdvd
    · intro ⟨c, hc⟩
      exact ⟨2 ^ (t_next + s) * c, by rw [hc]; ac_rfl⟩
  rw [← hlhs_iff, hstep, Nat.dvd_add_right h3term]
  exact three_dvd_two_pow_sub_one_iff s

/-- For any s = 1 compressed step (2^(t_next + 1) * h_next = 3^t * h + 1) with t_next >= 1,
    4 divides 3^t * h + 1. -/
theorem s_one_mod_four {h h_next t t_next : Nat}
    (ht_next : t_next ≥ 1)
    (hstep : 2 ^ (t_next + 1) * h_next = 3 ^ t * h + 1) :
    4 ∣ (3 ^ t * h + 1) := by
  rw [← hstep]
  cases t_next with
  | zero => omega
  | succ k =>
    have hpow : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by
      rw [Nat.pow_succ, Nat.pow_succ]
      omega
    rw [hpow, Nat.mul_assoc]
    exact Nat.dvd_mul_right 4 _

/-- Inductive witness for an m-cycle with all s_i = 1 (all Syracuse exponents in {1, 2}):
    each block satisfies 2^(t_i + 1) * x_{i+1} + 2^(t_i) = 3^(t_i) * (x_i + 1),
    equivalently 2^(t_i + 1) * (2 * x_{i+1} + 1) = 3^(t_i) * (2 * x_i + 2). -/
inductive SOneTrace : List Nat → List Nat → Nat → Prop
  | single {x x_end t : Nat}
      (hblock : 2 ^ (t + 1) * x_end + 2 ^ t = 3 ^ t * (x + 1)) :
      SOneTrace [x] [t] x_end
  | cons {x x₁ x_end t : Nat} {xs ts : List Nat}
      (hblock : 2 ^ (t + 1) * x₁ + 2 ^ t = 3 ^ t * (x + 1))
      (hrest : SOneTrace (x₁ :: xs) ts x_end) :
      SOneTrace (x :: x₁ :: xs) (t :: ts) x_end

/-- Exact doubled-block equation: 2^(t + 1) * (2 * x_next + 1) = 3^t * (2 * x + 2). -/
theorem s_one_block_eq {x x_next t : Nat}
    (hblock : 2 ^ (t + 1) * x_next + 2 ^ t = 3 ^ t * (x + 1)) :
    2 ^ (t + 1) * (2 * x_next + 1) = 3 ^ t * (2 * x + 2) := by
  have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ]; omega
  rw [Nat.mul_add, Nat.mul_one]
  have hl : 2 ^ (t + 1) * (2 * x_next) + 2 ^ (t + 1) = 2 * (2 ^ (t + 1) * x_next + 2 ^ t) := by
    rw [Nat.mul_add, ← h2]
    have hcomm : 2 ^ (t + 1) * (2 * x_next) = 2 * (2 ^ (t + 1) * x_next) := by ac_rfl
    rw [hcomm]
  rw [hl, hblock]
  have hr : 2 * (3 ^ t * (x + 1)) = 3 ^ t * (2 * x + 2) := by
    have hcomm : 2 * (3 ^ t * (x + 1)) = 3 ^ t * (2 * (x + 1)) := by ac_rfl
    rw [hcomm, Nat.mul_add, Nat.mul_one]
  exact hr

/-- Exact product identity along an SOneTrace:
    2^(ts.sum + ts.length) * ((rest.map (2*·+1)).prod * (2*x_end+1))
      = 3^(ts.sum) * ((xs.map (2*·+2)).prod). -/
theorem SOneTrace.prod_eq_aux {xs ts : List Nat} {x_end : Nat}
    (h : SOneTrace xs ts x_end) :
    match xs with
    | [] => True
    | x :: rest =>
      2 ^ (ts.sum + ts.length) * ((rest.map (fun y => 2 * y + 1)).prod * (2 * x_end + 1)) =
      3 ^ ts.sum * ((x :: rest).map (fun y => 2 * y + 2)).prod := by
  induction h with
  | @single x x_end t hblock =>
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero, List.length_cons, List.length_nil,
      Nat.zero_add, List.map_nil, List.prod_nil, Nat.one_mul, List.map_cons, List.prod_cons,
      Nat.mul_one]
    exact s_one_block_eq hblock
  | @cons x x₁ x_end t xs ts hblock hrest ih =>
    simp only [List.sum_cons, List.length_cons, List.map_cons, List.prod_cons]
    have hbe := s_one_block_eq hblock
    have hsum : t + ts.sum + (ts.length + 1) = (t + 1) + (ts.sum + ts.length) := by omega
    rw [hsum, Nat.pow_add 2 (t + 1), Nat.pow_add 3 t]
    have hlhs :
        2 ^ (t + 1) * 2 ^ (ts.sum + ts.length) *
          ((2 * x₁ + 1) * (xs.map (fun y => 2 * y + 1)).prod * (2 * x_end + 1)) =
        (2 ^ (t + 1) * (2 * x₁ + 1)) *
          (2 ^ (ts.sum + ts.length) * ((xs.map (fun y => 2 * y + 1)).prod * (2 * x_end + 1))) := by
      ac_rfl
    rw [hlhs, hbe, ih]
    simp only [List.map_cons, List.prod_cons]
    ac_rfl

/-- Length equality for SOneTrace. -/
theorem SOneTrace.length_eq {xs ts : List Nat} {x_end : Nat}
    (h : SOneTrace xs ts x_end) :
    xs.length = ts.length := by
  induction h with
  | single _ => rfl
  | cons _ _ ih => simp [ih]

/-- Pointwise bound: (2 * x + 2) * (2 * x_min + 1) <= (2 * x_min + 2) * (2 * x + 1)
    for x_min <= x. -/
theorem s_one_step_bound {x x_min : Nat} (hle : x_min ≤ x) :
    (2 * x + 2) * (2 * x_min + 1) ≤ (2 * x_min + 2) * (2 * x + 1) := by
  have hl : (2 * x + 2) * (2 * x_min + 1) = 4 * (x * x_min) + 2 * x + 4 * x_min + 2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have h1 : 2 * x * (2 * x_min) = 4 * (x * x_min) := by ac_rfl
    omega
  have hr : (2 * x_min + 2) * (2 * x + 1) = 4 * (x * x_min) + 4 * x + 2 * x_min + 2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have h1 : 2 * x_min * (2 * x) = 4 * (x * x_min) := by ac_rfl
    omega
  omega

/-- List-product bound for the doubled-floor inequality. -/
theorem list_s_one_prod_bound {x_min : Nat} :
    ∀ (l : List Nat), (∀ x ∈ l, x_min ≤ x) →
      (l.map (fun y => 2 * y + 2)).prod * (2 * x_min + 1) ^ l.length ≤
      (2 * x_min + 2) ^ l.length * (l.map (fun y => 2 * y + 1)).prod
  | [], _ => by simp
  | x :: xs, hall => by
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.pow_succ]
    have hx : x_min ≤ x := hall x (List.Mem.head _)
    have hxs := list_s_one_prod_bound (x_min := x_min) xs (fun y hy => hall y (List.Mem.tail _ hy))
    have hmul := Nat.mul_le_mul (s_one_step_bound hx) hxs
    have hlhs :
        (2 * x + 2) * (2 * x_min + 1) *
          ((xs.map (fun y => 2 * y + 2)).prod * (2 * x_min + 1) ^ xs.length) =
        (2 * x + 2) * (xs.map (fun y => 2 * y + 2)).prod *
          ((2 * x_min + 1) ^ xs.length * (2 * x_min + 1)) := by
      ac_rfl
    have hrhs :
        (2 * x_min + 2) * (2 * x + 1) *
          ((2 * x_min + 2) ^ xs.length * (xs.map (fun y => 2 * y + 1)).prod) =
        (2 * x_min + 2) ^ xs.length * (2 * x_min + 2) *
          ((2 * x + 1) * (xs.map (fun y => 2 * y + 1)).prod) := by
      ac_rfl
    rw [← hlhs, ← hrhs]
    exact hmul

/-- Helper: product of `(2 * y + 1)` over any list is positive. -/
theorem list_two_mul_add_one_prod_pos :
    ∀ (l : List Nat), (l.map (fun y => 2 * y + 1)).prod > 0
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (by omega) (list_two_mul_add_one_prod_pos xs)

/-- Doubled-Floor m-Cycle Bound for Bounded-Exponent (a_j in {1, 2}) Cycles:
    For any closed m-cycle with all s_i = 1 and all local minima >= x_min,
      2^(k + m) * (2 * x_min + 1)^m <= 3^k * (2 * x_min + 2)^m. -/
theorem s_one_doubled_floor_bound {x x_min : Nat} {rest ts : List Nat}
    (h : SOneTrace (x :: rest) ts x)
    (hmin : ∀ y ∈ (x :: rest), x_min ≤ y) :
    2 ^ (ts.sum + ts.length) * (2 * x_min + 1) ^ ts.length ≤
    3 ^ ts.sum * (2 * x_min + 2) ^ ts.length := by
  have heq :
      2 ^ (ts.sum + ts.length) * ((rest.map (fun y => 2 * y + 1)).prod * (2 * x + 1)) =
      3 ^ ts.sum * ((x :: rest).map (fun y => 2 * y + 2)).prod := h.prod_eq_aux
  have hcomm :
      (rest.map (fun y => 2 * y + 1)).prod * (2 * x + 1) =
      ((x :: rest).map (fun y => 2 * y + 1)).prod := by
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_comm _ _
  rw [hcomm] at heq
  have hlen : (x :: rest).length = ts.length := h.length_eq
  have hbound := list_s_one_prod_bound (x_min := x_min) (x :: rest) hmin
  rw [hlen] at hbound
  have hmul :
      3 ^ ts.sum * (((x :: rest).map (fun y => 2 * y + 2)).prod * (2 * x_min + 1) ^ ts.length) ≤
      3 ^ ts.sum * ((2 * x_min + 2) ^ ts.length * ((x :: rest).map (fun y => 2 * y + 1)).prod) :=
    Nat.mul_le_mul_left _ hbound
  have hl :
      3 ^ ts.sum * (((x :: rest).map (fun y => 2 * y + 2)).prod * (2 * x_min + 1) ^ ts.length) =
      (2 ^ (ts.sum + ts.length) * (2 * x_min + 1) ^ ts.length) *
        ((x :: rest).map (fun y => 2 * y + 1)).prod := by
    have h1 :
        3 ^ ts.sum * (((x :: rest).map (fun y => 2 * y + 2)).prod * (2 * x_min + 1) ^ ts.length) =
        (3 ^ ts.sum * ((x :: rest).map (fun y => 2 * y + 2)).prod) * (2 * x_min + 1) ^ ts.length := by
      ac_rfl
    rw [h1, ← heq]
    ac_rfl
  have hr :
      3 ^ ts.sum * ((2 * x_min + 2) ^ ts.length * ((x :: rest).map (fun y => 2 * y + 1)).prod) =
      (3 ^ ts.sum * (2 * x_min + 2) ^ ts.length) *
        ((x :: rest).map (fun y => 2 * y + 1)).prod := by
    ac_rfl
  rw [hl, hr] at hmul
  exact Nat.le_of_mul_le_mul_right hmul (list_two_mul_add_one_prod_pos (x :: rest))

end CollatzCycles
