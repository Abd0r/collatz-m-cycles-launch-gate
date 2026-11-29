/-
  ArcSplitting.lean — Exact Discrete Arc-Splitting Superadditivity Theorem.

  Proves (zero external dependencies, standard axioms only) that for ANY
  superadditive arc upper-bound function F : Nat → Nat satisfying
      F d₁ + F d₂ ≤ F (d₁ + d₂ - 1) + F 1   (for all d₁, d₂ ≥ 1)
  and ANY list of r ≥ 1 positive arc lengths ds with ds.sum = m:
      (ds.map F).sum ≤ F (m - r + 1) + (r - 1) * F 1.

  This formalizes the exact combinatorial reduction of Theorem 4.1
  (Arc-Splitting Theorem) for both r = 1 and r ≥ 2.
-/

namespace CollatzCycles

/-- Sum of a list of natural numbers. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Every element of a list is at least 1. -/
def AllPos : List Nat → Prop
  | [] => True
  | x :: xs => x ≥ 1 ∧ AllPos xs

/-- If all elements of a list are ≥ 1, then its sum is at least its length. -/
theorem listSum_ge_length : ∀ (ds : List Nat), AllPos ds → listSum ds ≥ ds.length
  | [], _ => Nat.le_refl 0
  | d :: ds, ⟨hd, hrest⟩ => by
    have ih := listSum_ge_length ds hrest
    simp [listSum, List.length]
    omega

/-- Discrete superadditivity predicate on a bounding function F : Nat → Nat. -/
def IsSuperadditive (F : Nat → Nat) (M : Nat) : Prop :=
  ∀ d₁ d₂, d₁ ≥ 1 → d₂ ≥ 1 → d₁ + d₂ - 1 ≤ M →
    F d₁ + F d₂ ≤ F (d₁ + d₂ - 1) + F 1

/-- Exact Arc-Splitting Superadditivity Reduction:
    For any list of r ≥ 1 positive arc lengths ds summing to m ≤ M,
    the sum of F over ds is bounded by F (m - r + 1) + (r - 1) * F 1. -/
theorem arc_splitting_reduction {F : Nat → Nat} {M : Nat}
    (hSup : IsSuperadditive F M) :
    ∀ (ds : List Nat), ds ≠ [] → AllPos ds → listSum ds ≤ M →
      listSum (ds.map F) ≤ F (listSum ds - ds.length + 1) + (ds.length - 1) * F 1
  | [], hne, _, _ => absurd rfl hne
  | [d], _, ⟨hd, _⟩, _ => by
    simp [listSum]
    have h1 : d - 1 + 1 = d := by omega
    rw [h1]
    exact Nat.le_refl _
  | d :: e :: rest, _, ⟨hd, he, hrest⟩, hM => by
    have hne' : e :: rest ≠ [] := List.cons_ne_nil e rest
    have hpos' : AllPos (e :: rest) := ⟨he, hrest⟩
    have hsum' : listSum (e :: rest) ≤ M := by
      simp [listSum] at hM ⊢
      omega
    have ih := arc_splitting_reduction hSup (e :: rest) hne' hpos' hsum'
    have hge' := listSum_ge_length (e :: rest) hpos'
    let S' := listSum (e :: rest)
    let r' := (e :: rest).length
    have hr'_pos : r' ≥ 1 := by simp [r']
    have harg_pos : S' - r' + 1 ≥ 1 := by omega
    have hcomb_le : d + (S' - r' + 1) - 1 ≤ M := by
      simp [listSum, S'] at hM ⊢
      omega
    have hstep := hSup d (S' - r' + 1) hd harg_pos hcomb_le
    have hlen_eq : (d :: e :: rest).length = r' + 1 := by simp [r']
    have hsum_eq : listSum (d :: e :: rest) = d + S' := by simp [listSum, S']
    have harg_eq : d + S' - (r' + 1) + 1 = d + (S' - r' + 1) - 1 := by omega
    have hmul_eq : r' * F 1 = F 1 + (r' - 1) * F 1 := by
      have : r' = 1 + (r' - 1) := by omega
      conv => lhs; rw [this, Nat.add_mul, Nat.one_mul]
    have hlhs : listSum ((d :: e :: rest).map F) = F d + listSum ((e :: rest).map F) := rfl
    rw [hlhs, hlen_eq, hsum_eq, Nat.add_sub_cancel, harg_eq, hmul_eq]
    dsimp only [S', r'] at hstep ⊢
    omega

/-- Specialization to r = 1 (single arc of length m, no +Δ penalty). -/
theorem arc_splitting_r_eq_one {F : Nat → Nat} {m : Nat} :
    listSum ([m].map F) = F m := by
  simp [listSum]

/-- Exact discrete arc-splitting bound for the cycle odd-step count k:
    if k ≤ listSum (ds.map F) for a positive partition ds of length r summing to m,
    then k ≤ F (m - r + 1) + (r - 1) * F 1. -/
theorem mcycle_k_arc_splitting_bound {F : Nat → Nat} {M k : Nat}
    (hSup : IsSuperadditive F M)
    {ds : List Nat} (hne : ds ≠ []) (hpos : AllPos ds) (hM : listSum ds ≤ M)
    (hk : k ≤ listSum (ds.map F)) :
    k ≤ F (listSum ds - ds.length + 1) + (ds.length - 1) * F 1 :=
  Nat.le_trans hk (arc_splitting_reduction hSup ds hne hpos hM)

end CollatzCycles
