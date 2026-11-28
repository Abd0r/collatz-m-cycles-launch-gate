/-
  Half 1 (Track 3): Steiner's 1-Cycle (Circuit) Algebraic Compression.

  A 1-cycle (circuit) of odd length k >= 1 has exponent vector
      circuitExps k b = [1, 1, ..., 1, b]   ((k - 1) ones followed by b >= 2),
  with total halvings S = (k - 1) + b.

  Proves (sorry-free, standard axioms only):
  1. `cycleNumerator_circuit`: C_3(circuitExps (m + 1) b) = 3^(m + 1) - 2^(m + 1).
  2. `steiner_divisibility`: 2^k ∣ (n + 1) for any positive 1-cycle starting at n.
  3. `steiner_compression_eq`: Writing n + 1 = h * 2^k (with h >= 1),
       h * (2^S - 3^k) = 2^(S - k) - 1.
  4. `steiner_exponential_squeeze`: 2^S - 3^k < 2^(S - k).
     (Combined with Baker/Rhin lower bounds on |2^S - 3^k|, this rules out all
     nontrivial 1-cycles.)
-/

import CollatzCycles.CycleEquation

namespace CollatzCycles

/-- Exponent vector of a 1-cycle (circuit) with `m` initial 1-steps followed by `b`.
    Total odd steps: k = m + 1. Total halvings: S = m + b. -/
def circuitExps (m b : Nat) : List Nat :=
  List.replicate m 1 ++ [b]

theorem circuitExps_length (m b : Nat) : (circuitExps m b).length = m + 1 := by
  simp [circuitExps]

theorem circuitExps_sum (m b : Nat) : (circuitExps m b).sum = m + b := by
  induction m with
  | zero => simp [circuitExps]
  | succ m ih =>
    simp only [circuitExps, List.replicate_succ, List.cons_append, List.sum_cons] at ih ⊢
    omega

theorem circuitExps_ne_nil (m b : Nat) : circuitExps m b ≠ [] := by
  cases m <;> simp [circuitExps]

/-- Exact closed form for the 1-cycle numerator:
    cycleNumerator 3 (circuitExps m b) = 3^(m + 1) - 2^(m + 1). -/
theorem cycleNumerator_circuit (m b : Nat) :
    cycleNumerator 3 (circuitExps m b) = 3 ^ (m + 1) - 2 ^ (m + 1) := by
  induction m with
  | zero =>
    simp [circuitExps, cycleNumerator]
  | succ m ih =>
    simp only [circuitExps, List.replicate_succ, List.cons_append, cycleNumerator] at ih ⊢
    rw [ih]
    have hlen : (List.replicate m 1 ++ [b]).length = m + 1 := by simp
    rw [hlen]
    have h2le3 : 2 ^ (m + 1) ≤ 3 ^ (m + 1) := Nat.pow_le_pow_left (by decide) (m + 1)
    rw [Nat.pow_one, Nat.mul_sub_left_distrib]
    have h3 : 3 ^ (m + 1) + 2 * 3 ^ (m + 1) = 3 ^ (m + 1 + 1) := by
      rw [Nat.pow_succ]
      omega
    have h2 : 2 * 2 ^ (m + 1) = 2 ^ (m + 1 + 1) := by
      rw [Nat.pow_succ]
      omega
    have h2m : 2 * 2 ^ (m + 1) ≤ 2 * 3 ^ (m + 1) := Nat.mul_le_mul_left 2 h2le3
    omega

/-- Coprimality of 2^k and 3^k. -/
theorem coprime_pow_two_three (k : Nat) : Nat.Coprime (2 ^ k) (3 ^ k) :=
  Nat.Coprime.pow k k (by decide)

/-- Steiner's Exact Compression Equation & Exponential Squeeze:
    For any positive 1-cycle with m >= 0 initial 1-steps and final halving b >= 1
    (so k = m + 1, S = m + b), we have:
      1. 2^k ∣ (n + 1)
      2. For h = (n + 1) / 2^k, h >= 1 and h * (2^S - 3^k) = 2^(b - 1) - 1
      3. In particular, b >= 2 and 2^S - 3^k < 2^(b - 1) = 2^(S - k). -/
theorem steiner_compression {n m b : Nat}
    (hb : b ≥ 1)
    (hcyc : IsSyracuseOrbit 3 n (circuitExps m b) n) :
    ∃ h : Nat, h ≥ 1 ∧ n + 1 = h * 2 ^ (m + 1) ∧
      h * (2 ^ (m + b) - 3 ^ (m + 1)) = 2 ^ (b - 1) - 1 ∧
      2 ^ (m + b) - 3 ^ (m + 1) < 2 ^ (b - 1) := by
  have heq := cycle_equation_nat (by decide) (circuitExps_ne_nil m b) hcyc
  have hgt := cycle_positivity_bound (by decide) (circuitExps_ne_nil m b) hcyc
  rw [circuitExps_sum, circuitExps_length, cycleNumerator_circuit] at heq
  rw [circuitExps_sum, circuitExps_length] at hgt
  have h2le3 : 2 ^ (m + 1) ≤ 3 ^ (m + 1) := Nat.pow_le_pow_left (by decide) (m + 1)
  have hbm : m + b = (m + 1) + (b - 1) := by omega
  -- Rearrange n * (2^S - 3^k) = 3^k - 2^k into 2^k * (n * 2^(b-1) + 1) = (n + 1) * 3^k
  have hkey : 2 ^ (m + 1) * (n * 2 ^ (b - 1) + 1) = (n + 1) * 3 ^ (m + 1) := by
    have hpow : 2 ^ (m + b) = 2 ^ (m + 1) * 2 ^ (b - 1) := by
      rw [hbm, Nat.pow_add]
    have h1 : n * 2 ^ (m + b) + 2 ^ (m + 1) = n * 3 ^ (m + 1) + 3 ^ (m + 1) := by
      rw [Nat.mul_sub_left_distrib] at heq
      have hle : n * 3 ^ (m + 1) ≤ n * 2 ^ (m + b) := Nat.mul_le_mul_left n (Nat.le_of_lt hgt)
      omega
    rw [hpow] at h1
    have hlhs : 2 ^ (m + 1) * (n * 2 ^ (b - 1) + 1) = n * (2 ^ (m + 1) * 2 ^ (b - 1)) + 2 ^ (m + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      have : 2 ^ (m + 1) * (n * 2 ^ (b - 1)) = n * (2 ^ (m + 1) * 2 ^ (b - 1)) := by ac_rfl
      rw [this]
    have hrhs : (n + 1) * 3 ^ (m + 1) = n * 3 ^ (m + 1) + 3 ^ (m + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hlhs, hrhs]
    exact h1
  -- Since gcd(2^k, 3^k) = 1, 2^k divides (n + 1)
  have hdvd_prod : 2 ^ (m + 1) ∣ (n + 1) * 3 ^ (m + 1) := ⟨n * 2 ^ (b - 1) + 1, hkey.symm⟩
  have hdvd : 2 ^ (m + 1) ∣ (n + 1) :=
    (coprime_pow_two_three (m + 1)).dvd_of_dvd_mul_right hdvd_prod
  rcases hdvd with ⟨h, hh⟩
  have hh_comm : n + 1 = h * 2 ^ (m + 1) := by rw [hh, Nat.mul_comm]
  have hh_pos : h ≥ 1 := by
    cases h with
    | zero => simp at hh_comm
    | succ _ => omega
  -- Substitute n + 1 = h * 2^k into hkey and cancel 2^k
  have h2pos : 2 ^ (m + 1) > 0 := Nat.pow_pos (by decide)
  have hpow : 2 ^ (m + b) = 2 ^ (m + 1) * 2 ^ (b - 1) := by rw [hbm, Nat.pow_add]
  -- Now prove h * (2^S - 3^k) = 2^(b-1) - 1 by multiplying both sides by 2^(m+1)
  have hscaled :
      2 ^ (m + 1) * (h * (2 ^ (m + b) - 3 ^ (m + 1))) = 2 ^ (m + 1) * (2 ^ (b - 1) - 1) := by
    have hleft :
        2 ^ (m + 1) * (h * (2 ^ (m + b) - 3 ^ (m + 1))) =
        (n + 1) * (2 ^ (m + b) - 3 ^ (m + 1)) := by
      rw [hh_comm]
      ac_rfl
    rw [hleft, Nat.add_mul, Nat.one_mul, heq]
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hpow]
    omega
  have hcomp : h * (2 ^ (m + b) - 3 ^ (m + 1)) = 2 ^ (b - 1) - 1 :=
    Nat.eq_of_mul_eq_mul_left h2pos hscaled
  have hDpos : 2 ^ (m + b) - 3 ^ (m + 1) ≥ 1 := by omega
  have hle_b : 2 ^ (m + b) - 3 ^ (m + 1) ≤ 2 ^ (b - 1) - 1 := by
    calc 2 ^ (m + b) - 3 ^ (m + 1)
        = 1 * (2 ^ (m + b) - 3 ^ (m + 1)) := (Nat.one_mul _).symm
      _ ≤ h * (2 ^ (m + b) - 3 ^ (m + 1)) := Nat.mul_le_mul_right _ hh_pos
      _ = 2 ^ (b - 1) - 1 := hcomp
  have h2b_pos : 2 ^ (b - 1) ≥ 1 := Nat.one_le_pow (b - 1) 2 (by decide)
  have hlt : 2 ^ (m + b) - 3 ^ (m + 1) < 2 ^ (b - 1) := by omega
  exact ⟨h, hh_pos, hh_comm, hcomp, hlt⟩

end CollatzCycles
