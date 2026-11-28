/-
  Half 1 (No Nontrivial Cycles): Foundational Exact Algebraic Identities.

  Proves (sorry-free, zero external dependencies, standard axioms only):
  1. `orbit_recurrence_identity`: Exact Syracuse orbit equation
       2^(sum exps) * m = q^(length exps) * n + cycleNumerator q exps
  2. `cycleNumerator_pos`: Positivity of the cycle numerator for non-empty cycles.
  3. `cycle_positivity_bound`: Any positive integer cycle forces 2^S > q^k.
  4. `cycle_equation_nat`: n * (2^S - q^k) = cycleNumerator q exps.
  5. `collatz_length_one_cycle`: The only positive 1-step Collatz cycle is n = 1, a = 2.
-/

namespace CollatzCycles

/-- Exact cycle numerator C_q(a_0, ..., a_{k-1}) = sum_{j=0}^{k-1} q^{k-1-j} * 2^{A_j}. -/
def cycleNumerator (q : Nat) : List Nat → Nat
  | [] => 0
  | a :: rest => q ^ rest.length + 2 ^ a * cycleNumerator q rest

/-- Inductive relation capturing an exact Syracuse orbit from `n` to `m` along `exps`. -/
inductive IsSyracuseOrbit (q : Nat) : Nat → List Nat → Nat → Prop
  | nil (n : Nat) : IsSyracuseOrbit q n [] n
  | cons {n n₁ m a : Nat} {rest : List Nat}
      (hstep : 2 ^ a * n₁ = q * n + 1)
      (hrest : IsSyracuseOrbit q n₁ rest m) :
      IsSyracuseOrbit q n (a :: rest) m

/-- Exact orbit identity: 2^(exps.sum) * m = q^(exps.length) * n + cycleNumerator q exps. -/
theorem orbit_recurrence_identity {q n m : Nat} {exps : List Nat}
    (h : IsSyracuseOrbit q n exps m) :
    2 ^ exps.sum * m = q ^ exps.length * n + cycleNumerator q exps := by
  induction h with
  | nil n =>
    simp [cycleNumerator]
  | @cons n n₁ m a rest hstep hrest ih =>
    simp only [List.sum_cons, List.length_cons, cycleNumerator]
    rw [Nat.pow_add, Nat.mul_assoc, ih]
    rw [Nat.mul_add]
    have hmul : 2 ^ a * (q ^ rest.length * n₁) = q ^ rest.length * (2 ^ a * n₁) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ a) (q ^ rest.length), Nat.mul_assoc]
    rw [hmul, hstep, Nat.mul_add, Nat.mul_one]
    rw [Nat.pow_succ, Nat.mul_assoc]
    omega

/-- For q >= 1 and any non-empty exponent list, cycleNumerator q exps > 0. -/
theorem cycleNumerator_pos {q : Nat} (hq : q ≥ 1) :
    ∀ {exps : List Nat}, exps ≠ [] → cycleNumerator q exps > 0
  | [], hne => absurd rfl hne
  | a :: rest, _ => by
    simp only [cycleNumerator]
    have hpow : q ^ rest.length ≥ 1 := Nat.one_le_pow rest.length q hq
    omega

/-- Any Nat cycle (non-empty, q >= 1) automatically has 2^S > q^k (and n > 0). -/
theorem cycle_positivity_bound {q n : Nat} {exps : List Nat}
    (hq : q ≥ 1) (hne : exps ≠ [])
    (hcyc : IsSyracuseOrbit q n exps n) :
    2 ^ exps.sum > q ^ exps.length := by
  have heq := orbit_recurrence_identity hcyc
  have hpos := cycleNumerator_pos hq hne
  have hgt : 2 ^ exps.sum * n > q ^ exps.length * n := by omega
  exact Nat.lt_of_mul_lt_mul_right hgt

/-- Exact cycle equation in Nat: n * (2^S - q^k) = cycleNumerator q exps. -/
theorem cycle_equation_nat {q n : Nat} {exps : List Nat}
    (hq : q ≥ 1) (hne : exps ≠ [])
    (hcyc : IsSyracuseOrbit q n exps n) :
    n * (2 ^ exps.sum - q ^ exps.length) = cycleNumerator q exps := by
  have heq := orbit_recurrence_identity hcyc
  have hgt := cycle_positivity_bound hq hne hcyc
  rw [Nat.mul_sub_left_distrib, Nat.mul_comm n (2 ^ exps.sum), Nat.mul_comm n (q ^ exps.length)]
  omega

/-- Warm-up exclusion: the only positive 1-step Collatz cycle is n = 1 with a = 2. -/
theorem collatz_length_one_cycle {n a : Nat}
    (hcyc : IsSyracuseOrbit 3 n [a] n) :
    n = 1 ∧ a = 2 := by
  have heq := cycle_equation_nat (by decide) (by simp) hcyc
  simp [cycleNumerator] at heq
  have hn1 : n = 1 := Nat.eq_one_of_mul_eq_one_right heq
  subst hn1
  simp at heq
  have hpow4 : 2 ^ a = 4 := by omega
  have ha2 : a = 2 := by
    match a with
    | 0 => simp at hpow4
    | 1 => simp at hpow4
    | 2 => rfl
    | k + 3 =>
      have : 2 ^ (k + 3) ≥ 8 := by
        rw [Nat.pow_add]
        have h1 : 2 ^ k ≥ 1 := Nat.one_le_pow k 2 (by decide)
        omega
      omega
  exact ⟨rfl, ha2⟩

end CollatzCycles
