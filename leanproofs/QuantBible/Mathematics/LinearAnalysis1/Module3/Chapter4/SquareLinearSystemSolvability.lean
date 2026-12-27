-- Zone 1: Targeted Imports
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.EquivalenceInvertInjSurjEquidim

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 4 - Invertibility and Isomorphisms
# Target: Theorem: Square Linear System Solvability Equivalence
# Markdown Proof: [[Proof of Square Linear System Solvability Equivalence]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Exercise 3D.16 / 3.69
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `F ∈ {ℝ, ℂ}` to an arbitrary `Field F`.
  Additional Lean-only technical typeclasses: `[Field F]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4

open scoped BigOperators

-- Zone 4: Private Algebraic Helper Lemmas
/--
Constructs the linear operator on `Fin n → F` associated with an `n × n` scalar array `A`.
-/
private def associatedLinearOperator
    {F : Type*} [Field F]
    {n : ℕ}
    (A : Fin n → Fin n → F) :
    (Fin n → F) →ₗ[F] (Fin n → F) where
  toFun x j := ∑ k : Fin n, A j k * x k
  map_add' x y := by
    ext j
    change (∑ k : Fin n, A j k * (x k + y k)) =
      (∑ k : Fin n, A j k * x k) + (∑ k : Fin n, A j k * y k)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  map_smul' c x := by
    ext j
    change (∑ k : Fin n, A j k * (c * x k)) = c * (∑ k : Fin n, A j k * x k)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

-- Zone 5: Primary Target Theorem
/--
Establishes that for a square linear system `∑ k, A j k * x k = c j` of size `n ≥ 1` over a
field `F`, the homogeneous system has only the zero solution if and only if the inhomogeneous
system has a solution for every right-hand side `c`. Moreover, whenever a solution exists for
every `c`, it is necessarily unique.
-/
theorem square_linear_system_solvability
    {F : Type*} [Field F]
    (n : ℕ)
    (h_pos : 1 ≤ n)
    (A : Fin n → Fin n → F) :
    ((∀ x : Fin n → F, (∀ j : Fin n, ∑ k : Fin n, A j k * x k = 0) → x = 0) ↔
      (∀ c : Fin n → F, ∃ x : Fin n → F, ∀ j : Fin n, ∑ k : Fin n, A j k * x k = c j)) ∧
    ((∀ c : Fin n → F, ∃ x : Fin n → F, ∀ j : Fin n, ∑ k : Fin n, A j k * x k = c j) →
      ∀ c : Fin n → F, ∃! x : Fin n → F, ∀ j : Fin n, ∑ k : Fin n, A j k * x k = c j) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, h_pos⟩⟩
  -- Step 1: Construct the associated linear operator `T : (Fin n → F) →ₗ[F] (Fin n → F)`.
  let T : (Fin n → F) →ₗ[F] (Fin n → F) := associatedLinearOperator A
  -- Step 2: Uniqueness of the zero homogeneous solution is equivalent to injectivity of `T`.
  have h_hom_iff_inj :
      (∀ x : Fin n → F, (∀ j : Fin n, ∑ k : Fin n, A j k * x k = 0) → x = 0) ↔
        Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    constructor
    · intro h x hx
      apply h x
      intro j
      exact congr_fun hx j
    · intro h x hx
      apply h x
      funext j
      exact hx j
  -- Step 3: Universal inhomogeneous solvability is equivalent to surjectivity of `T`.
  have h_inhom_iff_surj :
      (∀ c : Fin n → F, ∃ x : Fin n → F, ∀ j : Fin n, ∑ k : Fin n, A j k * x k = c j) ↔
        Function.Surjective T := by
    constructor
    · intro h c
      rcases h c with ⟨x, hx⟩
      exact ⟨x, funext hx⟩
    · intro h c
      rcases h c with ⟨x, hx⟩
      exact ⟨x, fun j => congr_fun hx j⟩
  -- Step 4: Equidimensionality yields injectivity iff surjectivity for `T`.
  have h_inj_iff_surj : Function.Injective T ↔ Function.Surjective T :=
    (equivalence_invert_inj_surj_equidim rfl T).2
  -- Step 5: Combine the equivalences and deduce uniqueness when solvable.
  have h_equiv :
      (∀ x : Fin n → F, (∀ j : Fin n, ∑ k : Fin n, A j k * x k = 0) → x = 0) ↔
        (∀ c : Fin n → F, ∃ x : Fin n → F, ∀ j : Fin n, ∑ k : Fin n, A j k * x k = c j) :=
    h_hom_iff_inj.trans (h_inj_iff_surj.trans h_inhom_iff_surj.symm)
  refine ⟨h_equiv, ?_⟩
  intro h_solv c
  have h_inj : Function.Injective T := h_inj_iff_surj.mpr (h_inhom_iff_surj.mp h_solv)
  rcases h_solv c with ⟨x, hx⟩
  refine ⟨x, hx, ?_⟩
  intro y hy
  exact h_inj (by funext j; rw [show T y j = ∑ k : Fin n, A j k * y k from rfl, hy j,
    show T x j = ∑ k : Fin n, A j k * x k from rfl, hx j])

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the `2 × 2` upper-triangular matrix over `ℝ` with `A 0 0 = A 0 1 = A 1 1 = 1` and
`A 1 0 = 0` provides an explicit non-degenerate witness satisfying all hypotheses and both
equivalent solvability conditions simultaneously.
-/
lemma square_linear_system_solvability_witness :
    ∃ (A : Fin 2 → Fin 2 → ℝ),
      A 0 0 = 1 ∧ A 0 1 = 1 ∧ A 1 0 = 0 ∧ A 1 1 = 1 ∧
      (∀ x : Fin 2 → ℝ, (∀ j : Fin 2, ∑ k : Fin 2, A j k * x k = 0) → x = 0) ∧
      (∀ c : Fin 2 → ℝ, ∃ x : Fin 2 → ℝ, ∀ j : Fin 2, ∑ k : Fin 2, A j k * x k = c j) := by
  let A : Fin 2 → Fin 2 → ℝ := fun j k =>
    if j = 0 then 1 else if k = 1 then 1 else 0
  refine ⟨A, by simp [A], by simp [A], by simp [A], by simp [A], ?_, ?_⟩
  · intro x hx
    have h0 := hx 0
    have h1 := hx 1
    simp [A, Fin.sum_univ_two] at h0 h1
    funext k
    fin_cases k
    · change x 0 = 0; linarith
    · change x 1 = 0; linarith
  · intro c
    refine ⟨fun k => if k = 0 then c 0 - c 1 else c 1, ?_⟩
    intro j
    fin_cases j
    · simp [A, Fin.sum_univ_two]
    · simp [A, Fin.sum_univ_two]

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.square_linear_system_solvability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms square_linear_system_solvability

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.square_linear_system_solvability_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms square_linear_system_solvability_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4
