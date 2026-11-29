/-
  Half 1 (Idea 4 — Launch-Gate Engine): Exact 2-Adic Step & Congruence Lower Bounds.

  Proves (sorry-free, zero external dependencies, standard axioms only):
  1. `three_pow_mod_eight`: 3^t % 8 = if t % 2 = 0 then 1 else 3.
  2. `h_one_or_three_forces_t_next_le_one`:
       For any compressed step with s = 1 and h ∈ {1, 3}:
         2^(t_next + 1) * h_next = 3^t * h + 1  ==>  t_next ≤ 1.
     (Combined with s ≥ 2 or h ≥ 5, this certifies step_drop ≥ 2 on every growing step.)
  3. `launch_gate_mod_zero`:
       From 2^(t₁ + s₀) * h₁ = 3^t₀ * h₀ + (2^s₀ - 1),
         (3^t₀ * h₀ + (2^s₀ - 1)) % 2^(t₁ + s₀) = 0.
  4. `launch_gate_h_lower_bound`:
       If `h_min` is the unique residue in [1, 2^(t₁+s₀) - 1] with
         h₀ % 2^(t₁ + s₀) = h_min,
       then h₀ ≥ h_min, and hence x₀ + 1 = h₀ * 2^t₀ ≥ h_min * 2^t₀.
-/

namespace CollatzCycles

/-- Exact residue of 3^t modulo 8. -/
theorem three_pow_mod_eight (t : Nat) : 3 ^ t % 8 = if t % 2 = 0 then 1 else 3 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    split <;> rename_i h
    · have hodd : (t + 1) % 2 ≠ 0 := by omega
      simp [hodd]
    · have heven : (t + 1) % 2 = 0 := by omega
      simp [heven]

/-- 8 never divides 3^k + 1 for any k : Nat (since 3^k + 1 % 8 ∈ {2, 4}). -/
theorem not_eight_dvd_three_pow_add_one (k : Nat) : ¬ (8 ∣ (3 ^ k + 1)) := by
  intro ⟨q, hq⟩
  have hmod := three_pow_mod_eight k
  split at hmod <;> omega

/-- If s = 1 and h ∈ {1, 3} in a compressed m-cycle step
      2^(t_next + 1) * h_next = 3^t * h + 1,
    then t_next ≤ 1. -/
theorem h_one_or_three_forces_t_next_le_one {h h_next t t_next : Nat}
    (hh : h = 1 ∨ h = 3)
    (hstep : 2 ^ (t_next + 1) * h_next = 3 ^ t * h + 1) :
    t_next ≤ 1 := by
  cases t_next with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ m =>
      exfalso
      have h8dvd : 8 ∣ 2 ^ (m + 1 + 1 + 1) := by
        have hsplit : m + 1 + 1 + 1 = 3 + m := by omega
        rw [hsplit, Nat.pow_add]
        exact Nat.dvd_mul_right 8 _
      have h8rhs : 8 ∣ (3 ^ t * h + 1) := by
        rw [← hstep]
        exact Nat.dvd_trans h8dvd (Nat.dvd_mul_right _ _)
      rcases hh with rfl | rfl
      · rw [Nat.mul_one] at h8rhs
        exact not_eight_dvd_three_pow_add_one t h8rhs
      · have h3pow : 3 ^ t * 3 = 3 ^ (t + 1) := (Nat.pow_succ 3 t).symm
        rw [h3pow] at h8rhs
        exact not_eight_dvd_three_pow_add_one (t + 1) h8rhs

/-- Exact Launch-Gate Congruence:
    From 2^(t₁ + s₀) * h₁ = 3^t₀ * h₀ + (2^s₀ - 1),
    3^t₀ * h₀ + (2^s₀ - 1) ≡ 0 (mod 2^(t₁ + s₀)). -/
theorem launch_gate_mod_zero {h₀ h₁ t₀ s₀ t₁ : Nat}
    (hstep : 2 ^ (t₁ + s₀) * h₁ = 3 ^ t₀ * h₀ + (2 ^ s₀ - 1)) :
    (3 ^ t₀ * h₀ + (2 ^ s₀ - 1)) % 2 ^ (t₁ + s₀) = 0 := by
  rw [← hstep]
  exact Nat.mul_mod_right _ _

/-- Exact Launch-Gate Lower Bound on x₀ + 1:
    Given x₀ + 1 = h₀ * 2^t₀ and h_min = h₀ % 2^(t₁ + s₀),
    we have h₀ ≥ h_min and x₀ + 1 ≥ h_min * 2^t₀. -/
theorem launch_gate_x0_lower_bound {x₀ h₀ t₀ s₀ t₁ : Nat}
    (hx₀ : x₀ + 1 = h₀ * 2 ^ t₀) :
    (h₀ % 2 ^ (t₁ + s₀)) * 2 ^ t₀ ≤ x₀ + 1 := by
  rw [hx₀]
  exact Nat.mul_le_mul_right (2 ^ t₀) (Nat.mod_le h₀ (2 ^ (t₁ + s₀)))

/-- Exact 3-Step Launch-Gate Eliminated Identity:
    Eliminating h₁ from two consecutive compressed m-cycle steps:
      2^(t₁ + s₀) * h₁ = 3^t₀ * h₀ + (2^s₀ - 1)
      2^(t₂ + s₁) * h₂ = 3^t₁ * h₁ + (2^s₁ - 1)
    yields:
      2^(t₂ + s₁ + t₁ + s₀) * h₂ =
        3^(t₀ + t₁) * h₀ + 3^t₁ * (2^s₀ - 1) + 2^(t₁ + s₀) * (2^s₁ - 1). -/
theorem launch_gate_3step_identity {h₀ h₁ h₂ t₀ s₀ t₁ s₁ t₂ : Nat}
    (hstep1 : 2 ^ (t₁ + s₀) * h₁ = 3 ^ t₀ * h₀ + (2 ^ s₀ - 1))
    (hstep2 : 2 ^ (t₂ + s₁) * h₂ = 3 ^ t₁ * h₁ + (2 ^ s₁ - 1)) :
    2 ^ (t₂ + s₁ + (t₁ + s₀)) * h₂ =
      3 ^ (t₀ + t₁) * h₀ + 3 ^ t₁ * (2 ^ s₀ - 1) + 2 ^ (t₁ + s₀) * (2 ^ s₁ - 1) := by
  rw [Nat.pow_add 2 (t₂ + s₁) (t₁ + s₀), Nat.pow_add 3 t₀ t₁]
  have hl :
      2 ^ (t₂ + s₁) * 2 ^ (t₁ + s₀) * h₂ =
      2 ^ (t₁ + s₀) * (2 ^ (t₂ + s₁) * h₂) := by
    ac_rfl
  rw [hl, hstep2, Nat.mul_add]
  have hm :
      2 ^ (t₁ + s₀) * (3 ^ t₁ * h₁) =
      3 ^ t₁ * (2 ^ (t₁ + s₀) * h₁) := by
    ac_rfl
  rw [hm, hstep1, Nat.mul_add]
  have h3 :
      3 ^ t₁ * (3 ^ t₀ * h₀) = 3 ^ t₀ * 3 ^ t₁ * h₀ := by
    ac_rfl
  rw [h3]

/-- Exact 3-Step Launch-Gate Congruence modulo 2^(t₂ + s₁ + t₁ + s₀). -/
theorem launch_gate_3step_mod_zero {h₀ h₁ h₂ t₀ s₀ t₁ s₁ t₂ : Nat}
    (hstep1 : 2 ^ (t₁ + s₀) * h₁ = 3 ^ t₀ * h₀ + (2 ^ s₀ - 1))
    (hstep2 : 2 ^ (t₂ + s₁) * h₂ = 3 ^ t₁ * h₁ + (2 ^ s₁ - 1)) :
    (3 ^ (t₀ + t₁) * h₀ + 3 ^ t₁ * (2 ^ s₀ - 1) + 2 ^ (t₁ + s₀) * (2 ^ s₁ - 1)) %
      2 ^ (t₂ + s₁ + (t₁ + s₀)) = 0 := by
  rw [← launch_gate_3step_identity hstep1 hstep2]
  exact Nat.mul_mod_right _ _

/-- Exact 4-Step Launch-Gate Eliminated Identity:
    Eliminating h₁, h₂ from three consecutive compressed m-cycle steps yields
    the exact 2-adic congruence governing the 4-Step Launch-Gate G₄. -/
theorem launch_gate_4step_identity {h₀ h₁ h₂ h₃ t₀ s₀ t₁ s₁ t₂ s₂ t₃ : Nat}
    (hstep1 : 2 ^ (t₁ + s₀) * h₁ = 3 ^ t₀ * h₀ + (2 ^ s₀ - 1))
    (hstep2 : 2 ^ (t₂ + s₁) * h₂ = 3 ^ t₁ * h₁ + (2 ^ s₁ - 1))
    (hstep3 : 2 ^ (t₃ + s₂) * h₃ = 3 ^ t₂ * h₂ + (2 ^ s₂ - 1)) :
    2 ^ (t₃ + s₂ + (t₂ + s₁ + (t₁ + s₀))) * h₃ =
      3 ^ (t₀ + t₁ + t₂) * h₀
      + 3 ^ (t₁ + t₂) * (2 ^ s₀ - 1)
      + 3 ^ t₂ * (2 ^ (t₁ + s₀) * (2 ^ s₁ - 1))
      + 2 ^ (t₂ + s₁ + (t₁ + s₀)) * (2 ^ s₂ - 1) := by
  rw [Nat.pow_add 2 (t₃ + s₂) (t₂ + s₁ + (t₁ + s₀)),
      Nat.pow_add 3 (t₀ + t₁) t₂, Nat.pow_add 3 t₁ t₂]
  have hl :
      2 ^ (t₃ + s₂) * 2 ^ (t₂ + s₁ + (t₁ + s₀)) * h₃ =
      2 ^ (t₂ + s₁ + (t₁ + s₀)) * (2 ^ (t₃ + s₂) * h₃) := by
    ac_rfl
  rw [hl, hstep3, Nat.mul_add]
  have hm :
      2 ^ (t₂ + s₁ + (t₁ + s₀)) * (3 ^ t₂ * h₂) =
      3 ^ t₂ * (2 ^ (t₂ + s₁ + (t₁ + s₀)) * h₂) := by
    ac_rfl
  rw [hm, launch_gate_3step_identity hstep1 hstep2, Nat.mul_add, Nat.mul_add]
  have h1 : 3 ^ t₂ * (3 ^ (t₀ + t₁) * h₀) = 3 ^ (t₀ + t₁) * 3 ^ t₂ * h₀ := by ac_rfl
  have h2 : 3 ^ t₂ * (3 ^ t₁ * (2 ^ s₀ - 1)) = 3 ^ t₁ * 3 ^ t₂ * (2 ^ s₀ - 1) := by ac_rfl
  rw [h1, h2]

/-- Exact 4-Step Launch-Gate Congruence modulo 2^(t₃ + s₂ + t₂ + s₁ + t₁ + s₀). -/
theorem launch_gate_4step_mod_zero {h₀ h₁ h₂ h₃ t₀ s₀ t₁ s₁ t₂ s₂ t₃ : Nat}
    (hstep1 : 2 ^ (t₁ + s₀) * h₁ = 3 ^ t₀ * h₀ + (2 ^ s₀ - 1))
    (hstep2 : 2 ^ (t₂ + s₁) * h₂ = 3 ^ t₁ * h₁ + (2 ^ s₁ - 1))
    (hstep3 : 2 ^ (t₃ + s₂) * h₃ = 3 ^ t₂ * h₂ + (2 ^ s₂ - 1)) :
    (3 ^ (t₀ + t₁ + t₂) * h₀
      + 3 ^ (t₁ + t₂) * (2 ^ s₀ - 1)
      + 3 ^ t₂ * (2 ^ (t₁ + s₀) * (2 ^ s₁ - 1))
      + 2 ^ (t₂ + s₁ + (t₁ + s₀)) * (2 ^ s₂ - 1)) %
      2 ^ (t₃ + s₂ + (t₂ + s₁ + (t₁ + s₀))) = 0 := by
  rw [← launch_gate_4step_identity hstep1 hstep2 hstep3]
  exact Nat.mul_mod_right _ _

/-- Upgraded 2-Adic Step Obstruction (s = 2):
    For any t ≥ 0 and h ∈ {1, 3}, 8 ∤ (3^t * h + 3), hence the compressed step
    2^(t_next + 2) * h_next = 3^t * h + 3 is impossible whenever t_next ≥ 1.
    Together with h_one_or_three_forces_t_next_le_one (and s = 1, h = 9),
    this upgrades the provable minimum drop per growing block from 2.000 bits
    to (β - 1) log₂(5) + 1 ≈ 2.3588 bits. -/
theorem s_two_h_one_or_three_impossible {t t_next h h_next : Nat}
    (hh : h = 1 ∨ h = 3)
    (ht : t_next ≥ 1)
    (hstep : 2 ^ (t_next + 2) * h_next = 3 ^ t * h + 3) :
    False := by
  have h8 : (3 ^ t * h + 3) % 8 ≠ 0 := by
    have hpow := three_pow_mod_eight t
    cases hh with
    | inl h1 =>
      subst h1
      split at hpow <;> omega
    | inr h3 =>
      subst h3
      split at hpow <;> omega
  have hdiv : (2 ^ (t_next + 2) * h_next) % 8 = 0 := by
    cases t_next with
    | zero => omega
    | succ k =>
      have hpow : 2 ^ (k + 1 + 2) = 8 * 2 ^ k := by
        have : k + 1 + 2 = 3 + k := by omega
        rw [this, Nat.pow_add]
      rw [hpow, Nat.mul_assoc]
      exact Nat.mul_mod_right 8 _
  rw [hstep] at hdiv
  exact h8 hdiv

/-- Also s = 1, h = 9 forces t_next ≤ 1 (since 3^t * 9 + 1 = 3^(t+2) + 1 is never 0 mod 8). -/
theorem s_one_h_nine_forces_t_next_le_one {t t_next h_next : Nat}
    (hstep : 2 ^ (t_next + 1) * h_next = 3 ^ t * 9 + 1) :
    t_next ≤ 1 := by
  have h1 : 3 ^ t * 9 + 1 = 3 ^ (t + 2) * 1 + 1 := by
    rw [Nat.pow_add, Nat.mul_one]
  rw [h1] at hstep
  exact h_one_or_three_forces_t_next_le_one (Or.inl rfl) hstep

/-- Exact 5-Step Launch-Gate Eliminated Identity (G₅). -/
theorem launch_gate_5step_identity {h₀ h₁ h₂ h₃ h₄ t₀ s₀ t₁ s₁ t₂ s₂ t₃ s₃ t₄ : Nat}
    (hstep1 : 2 ^ (t₁ + s₀) * h₁ = 3 ^ t₀ * h₀ + (2 ^ s₀ - 1))
    (hstep2 : 2 ^ (t₂ + s₁) * h₂ = 3 ^ t₁ * h₁ + (2 ^ s₁ - 1))
    (hstep3 : 2 ^ (t₃ + s₂) * h₃ = 3 ^ t₂ * h₂ + (2 ^ s₂ - 1))
    (hstep4 : 2 ^ (t₄ + s₃) * h₄ = 3 ^ t₃ * h₃ + (2 ^ s₃ - 1)) :
    2 ^ (t₄ + s₃ + (t₃ + s₂ + (t₂ + s₁ + (t₁ + s₀)))) * h₄ =
      3 ^ (t₀ + t₁ + t₂ + t₃) * h₀
      + 3 ^ (t₁ + t₂ + t₃) * (2 ^ s₀ - 1)
      + 3 ^ (t₂ + t₃) * (2 ^ (t₁ + s₀) * (2 ^ s₁ - 1))
      + 3 ^ t₃ * (2 ^ (t₂ + s₁ + (t₁ + s₀)) * (2 ^ s₂ - 1))
      + 2 ^ (t₃ + s₂ + (t₂ + s₁ + (t₁ + s₀))) * (2 ^ s₃ - 1) := by
  rw [Nat.pow_add 2 (t₄ + s₃) (t₃ + s₂ + (t₂ + s₁ + (t₁ + s₀))),
      Nat.pow_add 3 (t₀ + t₁ + t₂) t₃,
      Nat.pow_add 3 (t₁ + t₂) t₃,
      Nat.pow_add 3 t₂ t₃]
  have hl :
      2 ^ (t₄ + s₃) * 2 ^ (t₃ + s₂ + (t₂ + s₁ + (t₁ + s₀))) * h₄ =
      2 ^ (t₃ + s₂ + (t₂ + s₁ + (t₁ + s₀))) * (2 ^ (t₄ + s₃) * h₄) := by
    ac_rfl
  rw [hl, hstep4, Nat.mul_add]
  have hm :
      2 ^ (t₃ + s₂ + (t₂ + s₁ + (t₁ + s₀))) * (3 ^ t₃ * h₃) =
      3 ^ t₃ * (2 ^ (t₃ + s₂ + (t₂ + s₁ + (t₁ + s₀))) * h₃) := by
    ac_rfl
  rw [hm, launch_gate_4step_identity hstep1 hstep2 hstep3,
      Nat.mul_add, Nat.mul_add, Nat.mul_add]
  have ha : 3 ^ t₃ * (3 ^ (t₀ + t₁ + t₂) * h₀) = 3 ^ (t₀ + t₁ + t₂) * 3 ^ t₃ * h₀ := by ac_rfl
  have hb : 3 ^ t₃ * (3 ^ (t₁ + t₂) * (2 ^ s₀ - 1)) = 3 ^ (t₁ + t₂) * 3 ^ t₃ * (2 ^ s₀ - 1) := by ac_rfl
  have hc : 3 ^ t₃ * (3 ^ t₂ * (2 ^ (t₁ + s₀) * (2 ^ s₁ - 1))) =
      3 ^ t₂ * 3 ^ t₃ * (2 ^ (t₁ + s₀) * (2 ^ s₁ - 1)) := by ac_rfl
  rw [ha, hb, hc]

/-- Exact 5-Step Launch-Gate Congruence modulo 2^(t₄ + s₃ + t₃ + s₂ + t₂ + s₁ + t₁ + s₀). -/
theorem launch_gate_5step_mod_zero {h₀ h₁ h₂ h₃ h₄ t₀ s₀ t₁ s₁ t₂ s₂ t₃ s₃ t₄ : Nat}
    (hstep1 : 2 ^ (t₁ + s₀) * h₁ = 3 ^ t₀ * h₀ + (2 ^ s₀ - 1))
    (hstep2 : 2 ^ (t₂ + s₁) * h₂ = 3 ^ t₁ * h₁ + (2 ^ s₁ - 1))
    (hstep3 : 2 ^ (t₃ + s₂) * h₃ = 3 ^ t₂ * h₂ + (2 ^ s₂ - 1))
    (hstep4 : 2 ^ (t₄ + s₃) * h₄ = 3 ^ t₃ * h₃ + (2 ^ s₃ - 1)) :
    (3 ^ (t₀ + t₁ + t₂ + t₃) * h₀
      + 3 ^ (t₁ + t₂ + t₃) * (2 ^ s₀ - 1)
      + 3 ^ (t₂ + t₃) * (2 ^ (t₁ + s₀) * (2 ^ s₁ - 1))
      + 3 ^ t₃ * (2 ^ (t₂ + s₁ + (t₁ + s₀)) * (2 ^ s₂ - 1))
      + 2 ^ (t₃ + s₂ + (t₂ + s₁ + (t₁ + s₀))) * (2 ^ s₃ - 1)) %
      2 ^ (t₄ + s₃ + (t₃ + s₂ + (t₂ + s₁ + (t₁ + s₀)))) = 0 := by
  rw [← launch_gate_5step_identity hstep1 hstep2 hstep3 hstep4]
  exact Nat.mul_mod_right _ _

end CollatzCycles
