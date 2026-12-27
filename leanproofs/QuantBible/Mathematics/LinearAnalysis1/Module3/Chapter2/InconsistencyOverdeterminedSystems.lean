-- Zone 1: Targeted Imports
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Volume: Linear Analysis 1 (Module 3 - Finite-Dimensional Linear Mappings)
# Chapter: Chapter 2 - Null Spaces and Ranges
# Target: Theorem: Inconsistency of Overdetermined Inhomogeneous Linear Systems
# Markdown Proof: [[Proof of Inconsistency of Overdetermined Inhomogeneous Linear Systems]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Chapter 3B, Overdetermined Linear Systems (ISBN 978-3-031-41025-3)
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
private def systemLinearMap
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
Establishes that for any coefficient matrix `A` defining `m` linear equations in
`n` unknowns over a field `F` with `0 < m`, `0 < n`, and `n < m`, there exists a
nonzero right-hand side `c : Fin m → F` for which the linear system has no solution.
-/
theorem inconsistency_overdetermined_systems
    {F : Type*} [Field F]
    (m n : ℕ)
    (h_m_pos : 0 < m)
    (h_n_pos : 0 < n)
    (h_overdet : n < m)
    (A : Fin m → Fin n → F) :
    ∃ c : Fin m → F,
      c ≠ 0 ∧
      ¬ ∃ x : Fin n → F, ∀ j : Fin m, ∑ k : Fin n, A j k * x k = c j := by
  have _ := h_m_pos
  have _ := h_n_pos
  -- Milestone 1: Formulate the linear system via its linear map `T : F^n → F^m`.
  let T : (Fin n → F) →ₗ[F] (Fin m → F) := systemLinearMap A
  -- Milestone 2: Compare the dimensions of the domain and codomain.
  have h_finrank_dom : Module.finrank F (Fin n → F) = n := by
    exact Module.finrank_fin_fun F
  have h_finrank_cod : Module.finrank F (Fin m → F) = m := by
    exact Module.finrank_fin_fun F
  have h_finrank_lt : Module.finrank F (Fin n → F) < Module.finrank F (Fin m → F) := by
    rw [h_finrank_dom, h_finrank_cod]
    exact h_overdet
  -- Milestone 3: Deduce that `T` is not surjective from the dimension inequality.
  have h_not_surj : ¬ Function.Surjective T := by
    intro h_surj
    have h_le : Module.finrank F (Fin m → F) ≤ Module.finrank F (Fin n → F) :=
      LinearMap.finrank_le_finrank_of_surjective h_surj
    exact not_le_of_gt h_finrank_lt h_le
  -- Milestone 4: Extract a vector `c` outside `range T`.
  have h_exists_c : ∃ c : Fin m → F, c ∉ LinearMap.range T := by
    by_contra h_all
    push Not at h_all
    exact h_not_surj fun c => h_all c
  rcases h_exists_c with ⟨c, hc_not_range⟩
  -- Milestone 5: Show `c ≠ 0` since `0 = T 0 ∈ range T`, and conclude inconsistency.
  refine ⟨c, ?_, ?_⟩
  · intro hc_zero
    apply hc_not_range
    rw [hc_zero]
    exact ⟨0, map_zero T⟩
  · rintro ⟨x, hx⟩
    apply hc_not_range
    refine ⟨x, ?_⟩
    funext j
    exact hx j

/--
Establishes the boundary case where all coefficients vanish: setting `c₀ = 1`
and `cⱼ = 0` for `j ≠ 0` yields an explicit inhomogeneous inconsistent system.
-/
theorem inconsistency_overdetermined_zero_matrix
    {F : Type*} [Field F]
    (m n : ℕ)
    (h_m_pos : 0 < m)
    (h_n_pos : 0 < n)
    (h_overdet : n < m)
    (A : Fin m → Fin n → F)
    (h_zero : ∀ j : Fin m, ∀ k : Fin n, A j k = 0) :
    ∃ c : Fin m → F,
      c ≠ 0 ∧
      ¬ ∃ x : Fin n → F, ∀ j : Fin m, ∑ k : Fin n, A j k * x k = c j := by
  have _ := h_n_pos
  have _ := h_overdet
  let j0 : Fin m := ⟨0, h_m_pos⟩
  let c : Fin m → F := fun j => if j = j0 then 1 else 0
  refine ⟨c, ?_, ?_⟩
  · intro hc_zero
    have h_eval : c j0 = 0 := congrFun hc_zero j0
    simp only [c, ↓reduceIte] at h_eval
    exact one_ne_zero h_eval
  · rintro ⟨x, hx⟩
    have h_eq := hx j0
    simp only [h_zero, zero_mul, Finset.sum_const_zero, c, ↓reduceIte] at h_eq
    exact zero_ne_one h_eq

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `inconsistency_overdetermined_systems` are jointly
satisfiable by the explicit non-degenerate witness `m = 2`, `n = 1`, `A₀₀ = 1`, `A₁₀ = 0`
over `ℝ`, together with the inconsistent right-hand side `c = (0, 1)`.
-/
lemma inconsistency_overdetermined_systems_witness :
    ∃ (m n : ℕ) (h_m_pos : 0 < m) (h_n_pos : 0 < n)
      (A : Fin m → Fin n → ℝ) (c : Fin m → ℝ),
      n < m ∧
      A ⟨0, h_m_pos⟩ ⟨0, h_n_pos⟩ ≠ 0 ∧
      c ≠ 0 ∧
      ¬ ∃ x : Fin n → ℝ, ∀ j : Fin m, ∑ k : Fin n, A j k * x k = c j := by
  let A : Fin 2 → Fin 1 → ℝ := fun j _ => if j.val = 0 then 1 else 0
  let c : Fin 2 → ℝ := fun j => if j.val = 0 then 0 else 1
  refine ⟨2, 1, by norm_num, by norm_num, A, c, by norm_num, ?_, ?_, ?_⟩
  · norm_num [A]
  · intro hc_zero
    have h1 : c ⟨1, by norm_num⟩ = 0 := congrFun hc_zero ⟨1, by norm_num⟩
    norm_num [c] at h1
  · rintro ⟨x, hx⟩
    have h1 := hx ⟨1, by norm_num⟩
    norm_num [A, c] at h1

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.inconsistency_overdetermined_systems' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inconsistency_overdetermined_systems

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.inconsistency_overdetermined_zero_matrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inconsistency_overdetermined_zero_matrix

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.inconsistency_overdetermined_systems_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inconsistency_overdetermined_systems_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2
