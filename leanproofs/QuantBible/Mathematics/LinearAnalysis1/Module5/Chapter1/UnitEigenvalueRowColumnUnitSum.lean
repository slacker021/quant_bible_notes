-- Zone 1: Targeted Imports
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Volume: Linear Analysis 1 (Module 5 - Eigenvalues and Eigenvectors)
# Chapter: Chapter 1 - Invariant Subspaces
# Target: Proposition: Unit Eigenvalue for Row-Unit-Sum and Column-Unit-Sum Operators
# Markdown Proof: [[Proof of Unit Eigenvalue for Row-Unit-Sum and Column-Unit-Sum Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., Chapter 5
# Signature Fidelity Note: The scalar field `𝔽 ∈ {ℝ, ℂ}` is generalized to any field
  `[Field 𝔽]`, and column vectors `𝔽^{n, 1}` are represented canonically by `Fin n → 𝔽`.
  The operator `T(x) = Ax` is `Matrix.mulVecLin A`. An eigenvalue `λ` of `T` is stated
  directly via its defining property `∃ v : Fin n → 𝔽, v ≠ 0 ∧ Matrix.mulVecLin A v = 1 • v`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1

open scoped BigOperators

section UnitEigenvalue

variable {𝔽 : Type*} [Field 𝔽]

-- Zone 4: Private Algebraic Helper Lemmas
/--
Constructs the coordinate-sum linear functional `ψ(x) = ∑ j, x j` on `Fin n → 𝔽`.
-/
private def coordSumFunctional (n : ℕ) : (Fin n → 𝔽) →ₗ[𝔽] 𝔽 where
  toFun x := ∑ j : Fin n, x j
  map_add' x y := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

-- Zone 5: Primary Target Theorems
/--
Establishes that if every row of an `n × n` matrix `A` (with `n ≥ 1`) over a field `𝔽`
sums to `1`, then `1` is an eigenvalue of the matrix-multiplication operator
`T(x) = Ax` with eigenvector `(1, …, 1)`.
-/
theorem row_unit_sum_has_unit_eigenvalue
    (n : ℕ)
    (h_pos : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) 𝔽)
    (h_row : ∀ j : Fin n, ∑ k : Fin n, A j k = 1) :
    ∃ v : Fin n → 𝔽, v ≠ 0 ∧ Matrix.mulVecLin A v = (1 : 𝔽) • v := by
  let v : Fin n → 𝔽 := fun _ => 1
  -- Milestone 1: Verify that the all-ones vector is nonzero since `n ≥ 1`.
  have h_v_ne : v ≠ 0 := by
    intro h_eq
    have h_entry : v ⟨0, h_pos⟩ = 0 := congrFun h_eq ⟨0, h_pos⟩
    exact one_ne_zero h_entry
  -- Milestone 2: Verify `A v = 1 • v` coordinatewise.
  have h_eig : Matrix.mulVecLin A v = (1 : 𝔽) • v := by
    funext j
    calc
      Matrix.mulVecLin A v j = ∑ k : Fin n, A j k * v k := by
        simp [Matrix.mulVec, dotProduct]
      _ = ∑ k : Fin n, A j k * 1 := rfl
      _ = ∑ k : Fin n, A j k := by simp
      _ = 1 := h_row j
      _ = ((1 : 𝔽) • v) j := by simp [v]
  exact ⟨v, h_v_ne, h_eig⟩

/--
Establishes that if every column of an `n × n` matrix `A` (with `n ≥ 1`) over a field `𝔽`
sums to `1`, then `1` is an eigenvalue of the matrix-multiplication operator
`T(x) = Ax`. The proof constructs the nonzero coordinate-sum functional `ψ`, shows
`ψ(Ax) = ψ(x)` for every `x`, deduces that `T - I` is not surjective, and applies
finite-dimensionality to obtain a nonzero vector in `ker(T - I)`.
-/
theorem col_unit_sum_has_unit_eigenvalue
    (n : ℕ)
    (h_pos : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) 𝔽)
    (h_col : ∀ k : Fin n, ∑ j : Fin n, A j k = 1) :
    ∃ v : Fin n → 𝔽, v ≠ 0 ∧ Matrix.mulVecLin A v = (1 : 𝔽) • v := by
  let ψ : (Fin n → 𝔽) →ₗ[𝔽] 𝔽 := coordSumFunctional n
  let T : (Fin n → 𝔽) →ₗ[𝔽] (Fin n → 𝔽) := Matrix.mulVecLin A
  -- Milestone 1: Verify `ψ(T x) = ψ(x)` for every `x` via finite sum interchange.
  have h_dual : ∀ x : Fin n → 𝔽, ψ (T x) = ψ x := by
    intro x
    calc
      ψ (T x) = ∑ j : Fin n, ∑ k : Fin n, A j k * x k := by
        simp [ψ, coordSumFunctional, T, Matrix.mulVec, dotProduct]
      _ = ∑ k : Fin n, ∑ j : Fin n, A j k * x k := Finset.sum_comm
      _ = ∑ k : Fin n, (∑ j : Fin n, A j k) * x k := by
        congr 1; funext k; rw [Finset.sum_mul]
      _ = ∑ k : Fin n, (1 : 𝔽) * x k := by
        congr 1; funext k; rw [h_col k]
      _ = ∑ k : Fin n, x k := by simp
      _ = ψ x := rfl
  -- Milestone 2: Evaluate `ψ` at the first standard basis vector to prove `ψ ≠ 0`.
  let e₀ : Fin n → 𝔽 := Pi.single ⟨0, h_pos⟩ (1 : 𝔽)
  have h_psi_e0 : ψ e₀ = 1 := by
    simp [ψ, coordSumFunctional, e₀]
  -- Milestone 3: Deduce that `T - id` is not surjective because its image lies in `ker ψ`.
  let S : (Fin n → 𝔽) →ₗ[𝔽] (Fin n → 𝔽) := T - LinearMap.id
  have h_not_surj : ¬ Function.Surjective S := by
    intro h_surj
    obtain ⟨x, hx⟩ := h_surj e₀
    have h_zero : ψ (S x) = 0 := by
      simp [S, map_sub, h_dual x]
    rw [hx, h_psi_e0] at h_zero
    exact one_ne_zero h_zero
  -- Milestone 4: On the finite-dimensional space `Fin n → 𝔽`, non-surjectivity implies
  -- non-injectivity, yielding a nonzero eigenvector for eigenvalue `1`.
  have h_not_inj : ¬ Function.Injective S := by
    intro h_inj
    exact h_not_surj (LinearMap.injective_iff_surjective.mp h_inj)
  have h_ne_bot : LinearMap.ker S ≠ ⊥ := by
    intro h_bot
    exact h_not_inj (LinearMap.ker_eq_bot.mp h_bot)
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h_ne_bot
  refine ⟨v, hv_ne, ?_⟩
  have h_Sv : T v - v = 0 := by
    simpa [S, LinearMap.mem_ker] using hv_mem
  have h_Tv : T v = v := sub_eq_zero.mp h_Sv
  simpa [T] using h_Tv

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of both `row_unit_sum_has_unit_eigenvalue` and
`col_unit_sum_has_unit_eigenvalue` are jointly satisfiable on a non-degenerate
space (`n = 2`) by the `2 × 2` identity matrix over `ℝ`.
-/
lemma unit_eigenvalue_witness :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      1 ≤ n ∧
      (∀ j : Fin n, ∑ k : Fin n, A j k = 1) ∧
      (∀ k : Fin n, ∑ j : Fin n, A j k = 1) ∧
      (∃ v : Fin n → ℝ, v ≠ 0 ∧ Matrix.mulVecLin A v = (1 : ℝ) • v) := by
  refine ⟨2, (1 : Matrix (Fin 2) (Fin 2) ℝ), by decide, ?_, ?_, ?_⟩
  · intro j
    simp [Matrix.one_apply]
  · intro k
    simp [Matrix.one_apply]
  · exact row_unit_sum_has_unit_eigenvalue 2 (by decide) 1 (by intro j; simp [Matrix.one_apply])

end UnitEigenvalue

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.row_unit_sum_has_unit_eigenvalue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms row_unit_sum_has_unit_eigenvalue

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.col_unit_sum_has_unit_eigenvalue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms col_unit_sum_has_unit_eigenvalue

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.unit_eigenvalue_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unit_eigenvalue_witness

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1
