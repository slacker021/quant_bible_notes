-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Volume: Linear Analysis 1
# Chapter: Module 6 - Chapter 2 - Orthonormal Bases
# Target: Theorem: Linear Independence of Orthonormal Lists
# Markdown Proof: [[Proof of Linear Independence of Orthonormal Lists]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 6B
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]` models `𝔽 ∈ {ℝ, ℂ}`, and
  `[NormedAddCommGroup V]` provides the induced norm topology required by `InnerProductSpace 𝕜 V`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module6.Chapter2

open scoped BigOperators InnerProductSpace

-- Zone 5: Primary Target Theorem
/--
Every empty orthonormal list in an inner product space is linearly independent.
-/
theorem linear_independence_of_orthonormal_empty
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (e : Fin 0 → V) :
    LinearIndependent 𝕜 e := by
  exact linearIndependent_empty_type

/--
Every finite orthonormal list in an arbitrary (not necessarily finite-dimensional)
inner product space over `ℝ` or `ℂ` is linearly independent.
-/
theorem linear_independence_of_orthonormal_list
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {m : ℕ}
    (e : Fin m → V)
    (h_on : Orthonormal 𝕜 e) :
    LinearIndependent 𝕜 e := by
  rw [Fintype.linearIndependent_iff]
  intro a h_sum k
  -- Milestone 1: Compute the squared norm of the linear combination via orthonormality.
  have h_pyth : ‖∑ j : Fin m, a j • e j‖ ^ 2 = ∑ j : Fin m, ‖a j‖ ^ 2 := by
    have h_inner :
        (∑ j : Fin m, ‖a j‖ ^ 2 : ℝ) = RCLike.re ⟪∑ j : Fin m, a j • e j, ∑ i : Fin m, a i • e i⟫_𝕜 := by
      rw [sum_inner]
      have h_term : ∀ j : Fin m,
          ⟪a j • e j, ∑ i : Fin m, a i • e i⟫_𝕜 = (‖a j‖ ^ 2 : ℝ) := by
        intro j
        rw [inner_sum]
        rw [Finset.sum_eq_single j]
        · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, h_on.1 j]
          simp [RCLike.conj_mul]
        · intro i _ h_ij
          rw [inner_smul_left, inner_smul_right, h_on.2 h_ij.symm]
          simp
        · intro h_not
          exact False.elim (h_not (Finset.mem_univ j))
      simp [h_term]
    rw [inner_self_eq_norm_sq] at h_inner
    exact h_inner.symm
  have h_norm_sq : ∑ j : Fin m, ‖a j‖ ^ 2 = 0 := by
    calc
      ∑ j : Fin m, ‖a j‖ ^ 2
          = ‖∑ j : Fin m, a j • e j‖ ^ 2 := h_pyth.symm
      _ = ‖(0 : V)‖ ^ 2 := by
            rw [h_sum]
      _ = 0 := by
            simp
  -- Milestone 2: Bound the k-th nonnegative term between 0 and the total sum 0.
  have h_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ ‖a j‖ ^ 2 := by
    intro j _
    positivity
  have h_le : ‖a k‖ ^ 2 ≤ ∑ j : Fin m, ‖a j‖ ^ 2 :=
    Finset.single_le_sum h_nonneg (Finset.mem_univ k)
  have h_term_nonneg : 0 ≤ ‖a k‖ ^ 2 := by positivity
  have h_term_zero : ‖a k‖ ^ 2 = 0 := by linarith
  -- Milestone 3: Deduce that the k-th scalar coefficient vanishes.
  have h_norm_zero : ‖a k‖ = 0 := by
    nlinarith
  exact norm_eq_zero.mp h_norm_zero

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the standard orthonormal basis of `EuclideanSpace ℝ (Fin 2)` satisfies
all hypotheses of `linear_independence_of_orthonormal_list` with a non-empty,
non-degenerate orthonormal list.
-/
lemma linear_independence_of_orthonormal_list_witness :
    ∃ (e : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      Orthonormal ℝ e ∧
      (0 < (2 : ℕ)) ∧
      e 0 ≠ e 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  refine ⟨b, b.orthonormal, by norm_num, ?_⟩
  intro h_eq
  have h_coord : (b 0).ofLp 0 = (b 1).ofLp 0 := by
    exact congrArg (fun v => v.ofLp 0) h_eq
  norm_num [b, EuclideanSpace.basisFun_apply] at h_coord

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module6.Chapter2.linear_independence_of_orthonormal_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linear_independence_of_orthonormal_empty

/--
info: 'QuantBible.LinearAnalysis1.Module6.Chapter2.linear_independence_of_orthonormal_list' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linear_independence_of_orthonormal_list

/--
info: 'QuantBible.LinearAnalysis1.Module6.Chapter2.linear_independence_of_orthonormal_list_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linear_independence_of_orthonormal_list_witness

end QuantBible.LinearAnalysis1.Module6.Chapter2
