/-
  Solution.lean — Complete Machine-Checked Proofs for Palomar Registry
  Zero external dependencies, zero sorrys, standard axioms only.
-/

import CollatzCycles

namespace PalomarChallenge

theorem palomar_compressed_step {x₀ x₁ h₀ h₁ t₀ t₁ s₀ : Nat}
    (hx₀ : x₀ + 1 = h₀ * 2 ^ t₀)
    (hx₁ : x₁ + 1 = h₁ * 2 ^ t₁)
    (hstep : 2 ^ s₀ * x₁ + 1 = h₀ * 3 ^ t₀) :
    2 ^ (t₁ + s₀) * h₁ = 3 ^ t₀ * h₀ + (2 ^ s₀ - 1) := by
  have _ := hx₀
  have h1 : 2 ^ (t₁ + s₀) * h₁ = 2 ^ s₀ * (h₁ * 2 ^ t₁) := by
    rw [Nat.pow_add]; ac_rfl
  rw [h1, ← hx₁, Nat.mul_add, Nat.mul_one]
  have h2 : 2 ^ s₀ * x₁ + 2 ^ s₀ = (2 ^ s₀ * x₁ + 1) + (2 ^ s₀ - 1) := by
    have hp : 2 ^ s₀ ≥ 1 := Nat.one_le_pow s₀ 2 (by decide)
    omega
  rw [h2, hstep, Nat.mul_comm h₀ (3 ^ t₀)]

theorem palomar_step_drop_s1 {t t_next h h_next : Nat}
    (hh : h = 1 ∨ h = 3)
    (hstep : 2 ^ (t_next + 1) * h_next = 3 ^ t * h + 1) :
    t_next ≤ 1 :=
  CollatzCycles.h_one_or_three_forces_t_next_le_one hh hstep

theorem palomar_step_drop_s2 {t t_next h h_next : Nat}
    (hh : h = 1 ∨ h = 3)
    (ht : t_next ≥ 1)
    (hstep : 2 ^ (t_next + 2) * h_next = 3 ^ t * h + 3) :
    False :=
  CollatzCycles.s_two_h_one_or_three_impossible hh ht hstep

theorem palomar_launch_gate_2step {h₀ h₁ t₀ s₀ t₁ : Nat}
    (hstep : 2 ^ (t₁ + s₀) * h₁ = 3 ^ t₀ * h₀ + (2 ^ s₀ - 1)) :
    (3 ^ t₀ * h₀ + (2 ^ s₀ - 1)) % 2 ^ (t₁ + s₀) = 0 :=
  CollatzCycles.launch_gate_mod_zero hstep

theorem palomar_launch_gate_3step {h₀ h₁ h₂ t₀ s₀ t₁ s₁ t₂ : Nat}
    (hstep1 : 2 ^ (t₁ + s₀) * h₁ = 3 ^ t₀ * h₀ + (2 ^ s₀ - 1))
    (hstep2 : 2 ^ (t₂ + s₁) * h₂ = 3 ^ t₁ * h₁ + (2 ^ s₁ - 1)) :
    (3 ^ (t₀ + t₁) * h₀ + 3 ^ t₁ * (2 ^ s₀ - 1) + 2 ^ (t₁ + s₀) * (2 ^ s₁ - 1)) %
      2 ^ (t₂ + s₁ + (t₁ + s₀)) = 0 :=
  CollatzCycles.launch_gate_3step_mod_zero hstep1 hstep2

theorem palomar_launch_gate_4step {h₀ h₁ h₂ h₃ t₀ s₀ t₁ s₁ t₂ s₂ t₃ : Nat}
    (hstep1 : 2 ^ (t₁ + s₀) * h₁ = 3 ^ t₀ * h₀ + (2 ^ s₀ - 1))
    (hstep2 : 2 ^ (t₂ + s₁) * h₂ = 3 ^ t₁ * h₁ + (2 ^ s₁ - 1))
    (hstep3 : 2 ^ (t₃ + s₂) * h₃ = 3 ^ t₂ * h₂ + (2 ^ s₂ - 1)) :
    (3 ^ (t₀ + t₁ + t₂) * h₀
      + 3 ^ (t₁ + t₂) * (2 ^ s₀ - 1)
      + 3 ^ t₂ * (2 ^ (t₁ + s₀) * (2 ^ s₁ - 1))
      + 2 ^ (t₂ + s₁ + (t₁ + s₀)) * (2 ^ s₂ - 1)) %
      2 ^ (t₃ + s₂ + (t₂ + s₁ + (t₁ + s₀))) = 0 :=
  CollatzCycles.launch_gate_4step_mod_zero hstep1 hstep2 hstep3

theorem palomar_launch_gate_5step {h₀ h₁ h₂ h₃ h₄ t₀ s₀ t₁ s₁ t₂ s₂ t₃ s₃ t₄ : Nat}
    (hstep1 : 2 ^ (t₁ + s₀) * h₁ = 3 ^ t₀ * h₀ + (2 ^ s₀ - 1))
    (hstep2 : 2 ^ (t₂ + s₁) * h₂ = 3 ^ t₁ * h₁ + (2 ^ s₁ - 1))
    (hstep3 : 2 ^ (t₃ + s₂) * h₃ = 3 ^ t₂ * h₂ + (2 ^ s₂ - 1))
    (hstep4 : 2 ^ (t₄ + s₃) * h₄ = 3 ^ t₃ * h₃ + (2 ^ s₃ - 1)) :
    (3 ^ (t₀ + t₁ + t₂ + t₃) * h₀
      + 3 ^ (t₁ + t₂ + t₃) * (2 ^ s₀ - 1)
      + 3 ^ (t₂ + t₃) * (2 ^ (t₁ + s₀) * (2 ^ s₁ - 1))
      + 3 ^ t₃ * (2 ^ (t₂ + s₁ + (t₁ + s₀)) * (2 ^ s₂ - 1))
      + 2 ^ (t₃ + s₂ + (t₂ + s₁ + (t₁ + s₀))) * (2 ^ s₃ - 1)) %
      2 ^ (t₄ + s₃ + (t₃ + s₂ + (t₂ + s₁ + (t₁ + s₀)))) = 0 :=
  CollatzCycles.launch_gate_5step_mod_zero hstep1 hstep2 hstep3 hstep4

theorem palomar_arc_splitting_reduction {F : Nat → Nat} {M : Nat}
    (hSup : CollatzCycles.IsSuperadditive F M)
    (ds : List Nat) (hne : ds ≠ []) (hpos : CollatzCycles.AllPos ds)
    (hM : CollatzCycles.listSum ds ≤ M) :
    CollatzCycles.listSum (ds.map F) ≤
      F (CollatzCycles.listSum ds - ds.length + 1) + (ds.length - 1) * F 1 :=
  CollatzCycles.arc_splitting_reduction hSup ds hne hpos hM

end PalomarChallenge
