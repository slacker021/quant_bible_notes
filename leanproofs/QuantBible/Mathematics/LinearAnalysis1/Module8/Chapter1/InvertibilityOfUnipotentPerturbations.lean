-- Zone 1: Targeted Imports
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Linear Analysis 1 - Module 8: Operators on Complex Vector Spaces
# Chapter: Chapter 1 - Generalized Eigenvectors and Nilpotent Operators
# Target: Propositions 1 and 2: Invertibility of Unipotent Perturbations of Nilpotent Operators
# Markdown Proof: [[Proof of Invertibility of Unipotent Perturbations of Nilpotent Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 8A
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from ℝ and ℂ to an arbitrary field `𝕜` with `[Field 𝕜]`.
  Linear operators on an arbitrary (not necessarily finite-dimensional) vector space `V`
  are represented canonically as `Module.End 𝕜 V`.
  Additional Lean-only technical typeclasses: `[Field 𝕜]`, `[AddCommGroup V]`, `[Module 𝕜 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module8.Chapter1

open BigOperators

variable {𝕜 : Type*} [Field 𝕜]
variable {V : Type*} [AddCommGroup V] [Module 𝕜 V]

-- Zone 4: Private Algebraic Helper Lemmas
/--
Telescoping identity for the geometric sum of a linear operator: multiplying on the left
by `1 - T` yields `1 - T ^ m`.
-/
private lemma left_telescope (T : Module.End 𝕜 V) (m : ℕ) :
    (1 - T) * (∑ k ∈ Finset.range m, T ^ k) = 1 - T ^ m := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
    abel

/--
Telescoping identity for the geometric sum of a linear operator: multiplying on the right
by `1 - T` yields `1 - T ^ m`.
-/
private lemma right_telescope (T : Module.End 𝕜 V) (m : ℕ) :
    (∑ k ∈ Finset.range m, T ^ k) * (1 - T) = 1 - T ^ m := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
    abel

/--
Power scaling law for a scalar multiple of a linear operator: `(c • N) ^ k = c ^ k • N ^ k`.
-/
private lemma smul_end_pow (c : 𝕜) (N : Module.End 𝕜 V) (k : ℕ) :
    (c • N) ^ k = c ^ k • N ^ k := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ, pow_succ, smul_mul_smul_comm]

-- Zone 5: Primary Target Theorems
section Proposition1

/--
Proposition 1: For any nilpotent operator `N` on `V` satisfying `N ^ m = 0` with `1 ≤ m`,
the finite geometric sum `S = ∑ k ∈ Finset.range m, N ^ k` is a two-sided inverse of `1 - N`
in `Module.End 𝕜 V`.
-/
theorem unipotent_perturbation_inv_eq
    (N : Module.End 𝕜 V)
    (m : ℕ)
    (h_m : 1 ≤ m)
    (h_nil : N ^ m = 0) :
    let S : Module.End 𝕜 V := ∑ k ∈ Finset.range m, N ^ k
    (1 - N) * S = 1 ∧ S * (1 - N) = 1 := by
  have _ : 1 ≤ m := h_m
  intro S
  constructor
  · calc
      (1 - N) * S = 1 - N ^ m := left_telescope N m
      _ = 1 - 0 := by rw [h_nil]
      _ = 1 := sub_zero 1
  · calc
      S * (1 - N) = 1 - N ^ m := right_telescope N m
      _ = 1 - 0 := by rw [h_nil]
      _ = 1 := sub_zero 1

/--
Corollary of Proposition 1: `1 - N` is a unit (invertible) in `Module.End 𝕜 V`.
-/
theorem unipotent_perturbation_isUnit
    (N : Module.End 𝕜 V)
    (m : ℕ)
    (h_m : 1 ≤ m)
    (h_nil : N ^ m = 0) :
    IsUnit (1 - N) := by
  let S : Module.End 𝕜 V := ∑ k ∈ Finset.range m, N ^ k
  have h_inv : (1 - N) * S = 1 ∧ S * (1 - N) = 1 :=
    unipotent_perturbation_inv_eq N m h_m h_nil
  exact ⟨⟨1 - N, S, h_inv.1, h_inv.2⟩, rfl⟩

/--
Non-vacuity and non-degeneracy witness for Proposition 1 over any field `𝕜`:
on `Fin 2 → 𝕜`, the strict upper-shift operator `N(x₁, x₂) = (x₂, 0)` satisfies
`1 ≤ 2`, `N ^ 2 = 0`, and `N ≠ 0`.
-/
lemma unipotent_perturbation_witness :
    ∃ (N : Module.End 𝕜 (Fin 2 → 𝕜)) (m : ℕ),
      1 ≤ m ∧ N ^ m = 0 ∧ N ≠ 0 := by
  let N : Module.End 𝕜 (Fin 2 → 𝕜) :=
    { toFun := fun x i => if i = 0 then x 1 else 0
      map_add' := fun x y => by
        funext i
        by_cases h : i = 0 <;> simp [h]
      map_smul' := fun c x => by
        funext i
        by_cases h : i = 0 <;> simp [h] }
  refine ⟨N, 2, by norm_num, ?_, ?_⟩
  · ext x i
    change N (N x) i = 0
    by_cases h : i = 0 <;> simp [N, h]
  · intro h_zero
    have h_eval : N (fun i => if i = 1 then (1 : 𝕜) else 0) 0 = 0 := by
      have h_eq := LinearMap.congr_fun h_zero (fun i => if i = 1 then (1 : 𝕜) else 0)
      exact congrFun h_eq 0
    simp [N] at h_eval

end Proposition1

section Proposition2

/--
Proposition 2: For any nilpotent operator `N` on `V` satisfying `N ^ m = 0` with `1 ≤ m`
and any nonzero scalar `lam : 𝕜`, the operator
`R = ∑ k ∈ Finset.range m, ((-1 : 𝕜) ^ k * (lam⁻¹) ^ (k + 1)) • N ^ k`
is a two-sided inverse of `lam • 1 + N` in `Module.End 𝕜 V`.
-/
theorem shifted_nilpotent_inv_eq
    (N : Module.End 𝕜 V)
    (m : ℕ)
    (lam : 𝕜)
    (h_m : 1 ≤ m)
    (h_nil : N ^ m = 0)
    (h_lam : lam ≠ 0) :
    let R : Module.End 𝕜 V :=
      ∑ k ∈ Finset.range m, ((-1 : 𝕜) ^ k * (lam⁻¹) ^ (k + 1)) • N ^ k
    (lam • (1 : Module.End 𝕜 V) + N) * R = 1 ∧
      R * (lam • (1 : Module.End 𝕜 V) + N) = 1 := by
  intro R
  let c : 𝕜 := -lam⁻¹
  let M : Module.End 𝕜 V := c • N
  -- Milestone 1: Verify that M = -lam⁻¹ • N is nilpotent of exponent m.
  have h_M_nil : M ^ m = 0 := by
    calc
      M ^ m = c ^ m • N ^ m := smul_end_pow c N m
      _ = c ^ m • (0 : Module.End 𝕜 V) := by rw [h_nil]
      _ = 0 := smul_zero (c ^ m)
  -- Milestone 2: Apply Proposition 1 to M to obtain the inverse S of 1 - M.
  let S : Module.End 𝕜 V := ∑ k ∈ Finset.range m, M ^ k
  have h_S_inv : (1 - M) * S = 1 ∧ S * (1 - M) = 1 :=
    unipotent_perturbation_inv_eq M m h_m h_M_nil
  -- Milestone 3: Identify R with lam⁻¹ • S.
  have h_R_eq : R = lam⁻¹ • S := by
    have h_smul_sum : ∀ n : ℕ,
        lam⁻¹ • (∑ k ∈ Finset.range n, M ^ k) =
          ∑ k ∈ Finset.range n, lam⁻¹ • M ^ k := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, smul_add, ih, Finset.sum_range_succ]
    change ∑ k ∈ Finset.range m, ((-1 : 𝕜) ^ k * (lam⁻¹) ^ (k + 1)) • N ^ k =
      lam⁻¹ • ∑ k ∈ Finset.range m, M ^ k
    rw [h_smul_sum m]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_end_pow c N k, smul_smul]
    congr 1
    change (-1 : 𝕜) ^ k * (lam⁻¹) ^ (k + 1) = lam⁻¹ * (-lam⁻¹) ^ k
    rw [show (-lam⁻¹) = (-1 : 𝕜) * lam⁻¹ by ring, mul_pow, pow_succ]
    ring
  -- Milestone 4: Factor lam • 1 + N as lam • (1 - M).
  have h_factor : lam • (1 : Module.End 𝕜 V) + N = lam • (1 - M) := by
    change lam • (1 : Module.End 𝕜 V) + N = lam • (1 - (-lam⁻¹) • N)
    rw [sub_eq_add_neg, neg_smul, neg_neg, smul_add, smul_smul, mul_inv_cancel₀ h_lam, one_smul]
  -- Milestone 5: Verify both inverse identities via scalar homogeneity.
  constructor
  · calc
      (lam • (1 : Module.End 𝕜 V) + N) * R
          = (lam • (1 - M)) * (lam⁻¹ • S) := by rw [h_factor, h_R_eq]
      _ = (lam * lam⁻¹) • ((1 - M) * S) := smul_mul_smul_comm lam (1 - M) lam⁻¹ S
      _ = (1 : 𝕜) • (1 : Module.End 𝕜 V) := by rw [mul_inv_cancel₀ h_lam, h_S_inv.1]
      _ = 1 := one_smul 𝕜 1
  · calc
      R * (lam • (1 : Module.End 𝕜 V) + N)
          = (lam⁻¹ • S) * (lam • (1 - M)) := by rw [h_factor, h_R_eq]
      _ = (lam⁻¹ * lam) • (S * (1 - M)) := smul_mul_smul_comm lam⁻¹ S lam (1 - M)
      _ = (1 : 𝕜) • (1 : Module.End 𝕜 V) := by rw [inv_mul_cancel₀ h_lam, h_S_inv.2]
      _ = 1 := one_smul 𝕜 1

/--
Corollary of Proposition 2: `lam • 1 + N` is a unit (invertible) in `Module.End 𝕜 V`.
-/
theorem shifted_nilpotent_isUnit
    (N : Module.End 𝕜 V)
    (m : ℕ)
    (lam : 𝕜)
    (h_m : 1 ≤ m)
    (h_nil : N ^ m = 0)
    (h_lam : lam ≠ 0) :
    IsUnit (lam • (1 : Module.End 𝕜 V) + N) := by
  let R : Module.End 𝕜 V :=
    ∑ k ∈ Finset.range m, ((-1 : 𝕜) ^ k * (lam⁻¹) ^ (k + 1)) • N ^ k
  have h_inv : (lam • (1 : Module.End 𝕜 V) + N) * R = 1 ∧
      R * (lam • (1 : Module.End 𝕜 V) + N) = 1 :=
    shifted_nilpotent_inv_eq N m lam h_m h_nil h_lam
  exact ⟨⟨lam • (1 : Module.End 𝕜 V) + N, R, h_inv.1, h_inv.2⟩, rfl⟩

/--
Non-vacuity and non-degeneracy witness for Proposition 2 over any characteristic-zero field `𝕜`:
on `Fin 2 → 𝕜`, `N(x₁, x₂) = (x₂, 0)` with `m = 2` and `lam = 2` satisfies all hypotheses
simultaneously with `N ≠ 0`.
-/
lemma shifted_nilpotent_witness [CharZero 𝕜] :
    ∃ (N : Module.End 𝕜 (Fin 2 → 𝕜)) (m : ℕ) (lam : 𝕜),
      1 ≤ m ∧ N ^ m = 0 ∧ lam ≠ 0 ∧ N ≠ 0 := by
  obtain ⟨N, m, h_m, h_nil, h_ne⟩ := unipotent_perturbation_witness (𝕜 := 𝕜)
  exact ⟨N, m, (2 : 𝕜), h_m, h_nil, by norm_num, h_ne⟩

end Proposition2

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter1.unipotent_perturbation_inv_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unipotent_perturbation_inv_eq

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter1.unipotent_perturbation_isUnit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unipotent_perturbation_isUnit

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter1.unipotent_perturbation_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unipotent_perturbation_witness

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter1.shifted_nilpotent_inv_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shifted_nilpotent_inv_eq

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter1.shifted_nilpotent_isUnit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shifted_nilpotent_isUnit

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter1.shifted_nilpotent_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shifted_nilpotent_witness

end QuantBible.LinearAnalysis1.Module8.Chapter1
