/-
  Half 1 (Track 3): Compressed m-Cycle Linear System & Closed-Form Equation.

  Eliminates the local minima x_i = h_i * 2^(t_i) - 1 from the m-cycle block
  equations to obtain the compressed m x m cyclic system in the odd multipliers h_i:
      h_{i+1} * 2^(t_{i+1} + s_i) = h_i * 3^(t_i) + (2^(s_i) - 1).

  Solving this cyclic system yields the exact m-term compressed cycle equation:
      h_0 * (2^S - 3^k) = compressedNumerator (ts, ss)
  which generalizes Steiner's 1-cycle equation h * (2^S - 3^k) = 2^(s_0) - 1
  to EVERY m >= 1.

  Proves (sorry-free, zero external dependencies, standard axioms only):
  1. `block_to_compressed_step`: Derives the compressed step from the block equations.
  2. `compressed_orbit_identity`:
       2^(sum t + sum s) * h_end = 3^(sum t) * h_0 + compressedNumerator blocks
  3. `compressed_cycle_equation`:
       h_0 * (2^S - 3^k) = compressedNumerator blocks
-/

namespace CollatzCycles

/-- Each compressed block stores `(t_i, s_i)` along with the next block's `t_{i+1}`
    via the shifted exponent `e_i = t_{i+1} + s_i`.
    A list of triples `(t_i, s_i, e_i)` satisfies `sum e_i = sum t_i + sum s_i` on a cycle. -/
def compressedNumerator : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (_, s, e) :: rest =>
    3 ^ (rest.map (·.1)).sum * (2 ^ s - 1) + 2 ^ e * compressedNumerator rest

/-- Inductive witness of a compressed m-cycle trace on the multipliers `h_i`. -/
inductive CompressedTrace : Nat → List (Nat × Nat × Nat) → Nat → Prop
  | nil (h : Nat) : CompressedTrace h [] h
  | cons {h h₁ h_end t s e : Nat} {rest : List (Nat × Nat × Nat)}
      (hstep : 2 ^ e * h₁ = 3 ^ t * h + (2 ^ s - 1))
      (hrest : CompressedTrace h₁ rest h_end) :
      CompressedTrace h ((t, s, e) :: rest) h_end

/-- Exact derivation of the compressed step from the m-cycle block equations:
    given `x + 1 = h * 2^t`, `x_next + 1 = h_next * 2^t_next`, and
    `2^s * x_next + 1 = h * 3^t` (with `s >= 1`), we obtain:
      2^(t_next + s) * h_next = 3^t * h + (2^s - 1). -/
theorem block_to_compressed_step {x_next h h_next t t_next s : Nat}
    (hx_next : x_next + 1 = h_next * 2 ^ t_next)
    (hpeak : 2 ^ s * x_next + 1 = h * 3 ^ t) :
    2 ^ (t_next + s) * h_next = 3 ^ t * h + (2 ^ s - 1) := by
  have h2s : 2 ^ s ≥ 1 := Nat.one_le_pow s 2 (by decide)
  have hpow : 2 ^ (t_next + s) * h_next = 2 ^ s * (h_next * 2 ^ t_next) := by
    rw [Nat.pow_add]
    ac_rfl
  rw [hpow, ← hx_next, Nat.mul_add, Nat.mul_one]
  have hcomm : 3 ^ t * h = h * 3 ^ t := Nat.mul_comm _ _
  rw [hcomm]
  omega

/-- Exact compressed orbit identity along any `CompressedTrace`:
    2^(sum e_i) * h_end = 3^(sum t_i) * h_0 + compressedNumerator blocks. -/
theorem compressed_orbit_identity {h h_end : Nat} {blocks : List (Nat × Nat × Nat)}
    (tr : CompressedTrace h blocks h_end) :
    2 ^ (blocks.map (·.2.2)).sum * h_end =
    3 ^ (blocks.map (·.1)).sum * h + compressedNumerator blocks := by
  induction tr with
  | nil h =>
    simp [compressedNumerator]
  | @cons h h₁ h_end t s e rest hstep hrest ih =>
    simp only [List.map_cons, List.sum_cons, compressedNumerator]
    rw [Nat.pow_add 2 e, Nat.mul_assoc, ih, Nat.mul_add]
    have hmul :
        2 ^ e * (3 ^ (rest.map (·.1)).sum * h₁) =
        3 ^ (rest.map (·.1)).sum * (2 ^ e * h₁) := by
      ac_rfl
    rw [hmul, hstep, Nat.mul_add, Nat.pow_add 3 t]
    have hcomm :
        3 ^ (rest.map (·.1)).sum * (3 ^ t * h) =
        3 ^ t * 3 ^ (rest.map (·.1)).sum * h := by
      ac_rfl
    rw [hcomm]
    omega

/-- Positivity of `compressedNumerator` when at least one block has `s >= 1`. -/
theorem compressedNumerator_pos_of_head {t s e : Nat} {rest : List (Nat × Nat × Nat)}
    (hs : s ≥ 1) :
    compressedNumerator ((t, s, e) :: rest) > 0 := by
  simp only [compressedNumerator]
  have h3 : 3 ^ (rest.map (·.1)).sum ≥ 1 := Nat.one_le_pow _ 3 (by decide)
  have h2s : 2 ^ s ≥ 2 := by
    cases s with
    | zero => omega
    | succ s' =>
      rw [Nat.pow_succ]
      have h1 : 2 ^ s' ≥ 1 := Nat.one_le_pow s' 2 (by decide)
      omega
  have hterm : 3 ^ (rest.map (·.1)).sum * (2 ^ s - 1) ≥ 1 := by
    calc 3 ^ (rest.map (·.1)).sum * (2 ^ s - 1)
        ≥ 1 * 1 := Nat.mul_le_mul h3 (by omega)
      _ = 1 := by decide
  omega

/-- Exact Compressed m-Cycle Equation in Nat:
    For any closed `CompressedTrace` starting and ending at `h` with head `s >= 1`,
      2^S > 3^k   and   h * (2^S - 3^k) = compressedNumerator blocks
    where `S = sum e_i` and `k = sum t_i`. -/
theorem compressed_cycle_equation {h t s e : Nat} {rest : List (Nat × Nat × Nat)}
    (hs : s ≥ 1)
    (tr : CompressedTrace h ((t, s, e) :: rest) h) :
    2 ^ (((t, s, e) :: rest).map (·.2.2)).sum > 3 ^ (((t, s, e) :: rest).map (·.1)).sum ∧
    h * (2 ^ (((t, s, e) :: rest).map (·.2.2)).sum - 3 ^ (((t, s, e) :: rest).map (·.1)).sum) =
      compressedNumerator ((t, s, e) :: rest) := by
  have heq := compressed_orbit_identity tr
  have hpos := compressedNumerator_pos_of_head (t := t) (e := e) (rest := rest) hs
  have hgt_mul :
      2 ^ (((t, s, e) :: rest).map (·.2.2)).sum * h >
      3 ^ (((t, s, e) :: rest).map (·.1)).sum * h := by
    omega
  have hgt :
      2 ^ (((t, s, e) :: rest).map (·.2.2)).sum >
      3 ^ (((t, s, e) :: rest).map (·.1)).sum :=
    Nat.lt_of_mul_lt_mul_right hgt_mul
  refine ⟨hgt, ?_⟩
  rw [Nat.mul_sub_left_distrib, Nat.mul_comm h _, Nat.mul_comm h _]
  omega

end CollatzCycles
