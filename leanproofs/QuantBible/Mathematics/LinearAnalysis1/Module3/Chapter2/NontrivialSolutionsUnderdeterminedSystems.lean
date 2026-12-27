-- Zone 1: Targeted Imports
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Volume: Linear Analysis 1 (Module 3 - Finite-Dimensional Linear Mappings)
# Chapter: Chapter 2 - Null Spaces and Ranges
# Target: Theorem: Nontrivial Solutions to Underdetermined Homogeneous Linear Systems
# Markdown Proof: [[Proof of Nontrivial Solutions to Underdetermined Homogeneous Linear Systems]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Chapter 3B, Homogeneous Systems of Linear Equations (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: The Markdown statement assumes a scalar field `F ∈ {ℝ, ℂ}`.
  The formalization generalizes this to an arbitrary `[Field F]`, covering both `ℝ` and `ℂ`.
  Additional Lean-only technical typeclasses: `[Field F]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2

open scoped BigOperators

-- Zone 4: Private Algebraic Helper Lemmas
/--
Constructs the linear map `T : (Fin n → F) →ₗ[F] (Fin m → F)` associated with
the coefficient array `A : Fin m → Fin n → F`.
-/
private def underdetSystemLinearMap
    {F : Type*} [Field F]
    {m n : ℕ}
    (A : Fin m → Fin n → F) :
    (Fin n → F) →ₗ[F] (Fin m → F) where
  toFun x j := ∑ k : Fin n, A j k * x k
  map_add' x y := by
    funext j
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    ring

-- Zone 5: Primary Target Theorem
/--
Establishes that for any coefficient matrix `A` defining `m` homogeneous linear
equations in `n` unknowns over a field `F` with `0 < m`, `0 < n`, and `m < n`,
there exists a nonzero solution `x : Fin n → F` satisfying
`∑ k : Fin n, A j k * x k = 0` for every `j : Fin m`.
-/
theorem nontrivial_solutions_underdetermined_systems
    {F : Type*} [Field F]
    (m n : ℕ)
    (h_m_pos : 0 < m)
    (h_n_pos : 0 < n)
    (h_underdet : m < n)
    (A : Fin m → Fin n → F) :
    ∃ x : Fin n → F,
      x ≠ 0 ∧
      ∀ j : Fin m, ∑ k : Fin n, A j k * x k = 0 := by
  have _ := h_m_pos
  have _ := h_n_pos
  -- Milestone 1: Formulate the homogeneous system via its linear map `T : F^n → F^m`.
  let T : (Fin n → F) →ₗ[F] (Fin m → F) := underdetSystemLinearMap A
  -- Milestone 2: Compare the dimensions of the domain and codomain.
  have h_finrank_dom : Module.finrank F (Fin n → F) = n := by
    exact Module.finrank_fin_fun F
  have h_finrank_cod : Module.finrank F (Fin m → F) = m := by
    exact Module.finrank_fin_fun F
  have h_finrank_gt : Module.finrank F (Fin m → F) < Module.finrank F (Fin n → F) := by
    rw [h_finrank_dom, h_finrank_cod]
    exact h_underdet
  -- Milestone 3: Deduce that `T` is not injective from the dimension inequality.
  have h_not_inj : ¬ Function.Injective T := by
    intro h_inj
    have h_le : Module.finrank F (Fin n → F) ≤ Module.finrank F (Fin m → F) :=
      LinearMap.finrank_le_finrank_of_injective h_inj
    exact not_le_of_gt h_finrank_gt h_le
  -- Milestone 4: By the null-space criterion for injectivity, `ker T ≠ ⊥`.
  have h_ker_ne_bot : LinearMap.ker T ≠ ⊥ := by
    intro h_bot
    exact h_not_inj ((LinearMap.ker_eq_bot).mp h_bot)
  -- Milestone 5: Extract a nonzero vector `x ∈ ker T`, which solves the system.
  have h_exists_x : ∃ x : Fin n → F, x ∈ LinearMap.ker T ∧ x ≠ 0 := by
    by_contra h_none
    push Not at h_none
    apply h_ker_ne_bot
    ext x
    simp only [Submodule.mem_bot]
    constructor
    · exact h_none x
    · intro hx
      rw [hx]
      exact Submodule.zero_mem _
  rcases h_exists_x with ⟨x, hx_ker, hx_ne⟩
  refine ⟨x, hx_ne, ?_⟩
  intro j
  have h_Tx : T x = 0 := LinearMap.mem_ker.mp hx_ker
  exact congrFun h_Tx j

/--
Establishes the boundary case where all coefficients vanish: setting `x₀ = 1`
and `xₖ = 0` for `k ≠ 0` yields an explicit nonzero solution.
-/
theorem nontrivial_solutions_underdetermined_zero_matrix
    {F : Type*} [Field F]
    (m n : ℕ)
    (h_m_pos : 0 < m)
    (h_n_pos : 0 < n)
    (h_underdet : m < n)
    (A : Fin m → Fin n → F)
    (h_zero : ∀ j : Fin m, ∀ k : Fin n, A j k = 0) :
    ∃ x : Fin n → F,
      x ≠ 0 ∧
      ∀ j : Fin m, ∑ k : Fin n, A j k * x k = 0 := by
  have _ := h_m_pos
  have _ := h_underdet
  let k0 : Fin n := ⟨0, h_n_pos⟩
  let x : Fin n → F := fun k => if k = k0 then 1 else 0
  refine ⟨x, ?_, ?_⟩
  · intro hx_zero
    have h_eval : x k0 = 0 := congrFun hx_zero k0
    simp only [x, ↓reduceIte] at h_eval
    exact one_ne_zero h_eval
  · intro j
    simp only [h_zero, zero_mul, Finset.sum_const_zero]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `nontrivial_solutions_underdetermined_systems` are
jointly satisfiable by the explicit non-degenerate witness `m = 1`, `n = 2`,
`A₀₀ = A₀₁ = 1` over `ℝ`, together with the nonzero solution `x = (1, -1)`.
-/
lemma nontrivial_solutions_underdetermined_systems_witness :
    ∃ (m n : ℕ) (h_m_pos : 0 < m) (h_n_pos : 0 < n)
      (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ),
      m < n ∧
      A ⟨0, h_m_pos⟩ ⟨0, h_n_pos⟩ ≠ 0 ∧
      x ≠ 0 ∧
      ∀ j : Fin m, ∑ k : Fin n, A j k * x k = 0 := by
  let A : Fin 1 → Fin 2 → ℝ := fun _ _ => 1
  let x : Fin 2 → ℝ := fun k => if k.val = 0 then 1 else -1
  refine ⟨1, 2, by norm_num, by norm_num, A, x, by norm_num, ?_, ?_, ?_⟩
  · norm_num [A]
  · intro hx_zero
    have h0 : x ⟨0, by norm_num⟩ = 0 := congrFun hx_zero ⟨0, by norm_num⟩
    norm_num [x] at h0
  · intro j
    norm_num [A, x, Fin.sum_univ_two]

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.nontrivial_solutions_underdetermined_systems' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nontrivial_solutions_underdetermined_systems

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.nontrivial_solutions_underdetermined_zero_matrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nontrivial_solutions_underdetermined_zero_matrix

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.nontrivial_solutions_underdetermined_systems_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nontrivial_solutions_underdetermined_systems_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2
