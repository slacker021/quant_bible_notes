-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 1 - Vector Space of Linear Maps
# Target: Theorem: Scalar-Multiple Classification of Operators on One-Dimensional Spaces
# Markdown Proof: [[Proof of Scalar-Multiple Classification of Operators on One-Dimensional Spaces]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 3A (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Generalizes the scalar field from ℝ or ℂ to an arbitrary field K.
  Additional Lean-only technical typeclasses: `[Field K]`, `[AddCommGroup V]`, `[Module K V]`.
  The conclusion states `∃! lam : K, T = lam • LinearMap.id`, capturing both existence and
  uniqueness of the scalar `lam` such that `T v = lam • v` for all `v : V`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Classifies every linear operator on a one-dimensional vector space over a field `K`
as a unique scalar multiple of the identity operator.
-/
theorem scalar_multiple_classification_on_one_dim_spaces
    {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (h_dim : Module.finrank K V = 1)
    (T : V →ₗ[K] V) :
    ∃! lam : K, T = lam • LinearMap.id := by
  -- Milestone 1: Extract a nonzero spanning vector `v₁` from `Module.finrank K V = 1`.
  obtain ⟨v₁, h_v₁_ne, h_span⟩ := (finrank_eq_one_iff' (K := K) (V := V)).mp h_dim
  -- Milestone 2: Express `T v₁` as a scalar multiple `lam • v₁`.
  obtain ⟨lam, h_Tv₁⟩ := h_span (T v₁)
  refine ⟨lam, ?_, ?_⟩
  · -- Milestone 3: Verify `T v = lam • v` for every vector `v : V`.
    ext v
    obtain ⟨c, h_v⟩ := h_span v
    calc
      T v = T (c • v₁) := by rw [h_v]
      _ = c • T v₁ := by rw [map_smul]
      _ = c • (lam • v₁) := by rw [← h_Tv₁]
      _ = (c * lam) • v₁ := by rw [smul_smul]
      _ = (lam * c) • v₁ := by rw [mul_comm]
      _ = lam • (c • v₁) := by rw [← smul_smul]
      _ = lam • v := by rw [h_v]
      _ = (lam • LinearMap.id) v := rfl
  · -- Milestone 4: Establish uniqueness of the scalar `lam` using `v₁ ≠ 0`.
    intro μ h_μ
    have h_eq : μ • v₁ = lam • v₁ := by
      have h_app : (μ • (LinearMap.id : V →ₗ[K] V)) v₁ = T v₁ :=
        congrArg (fun f : V →ₗ[K] V => f v₁) h_μ.symm
      rw [← h_Tv₁] at h_app
      simpa [LinearMap.smul_apply, LinearMap.id_apply] using h_app
    exact smul_left_injective K h_v₁_ne h_eq

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `scalar_multiple_classification_on_one_dim_spaces`
are jointly satisfiable by a non-zero, non-identity linear operator on `ℝ` over `ℝ`.
-/
lemma scalar_multiple_classification_on_one_dim_spaces_witness :
    ∃ (T : ℝ →ₗ[ℝ] ℝ),
      Module.finrank ℝ ℝ = 1 ∧
      T ≠ 0 ∧
      T ≠ LinearMap.id ∧
      (∃! lam : ℝ, T = lam • LinearMap.id) := by
  let T : ℝ →ₗ[ℝ] ℝ := (2 : ℝ) • LinearMap.id
  have h_dim : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  refine ⟨T, h_dim, ?_, ?_, ?_⟩
  · intro h_zero
    have h_eval : T 1 = (0 : ℝ →ₗ[ℝ] ℝ) 1 := congrArg (fun f => f 1) h_zero
    norm_num [T] at h_eval
  · intro h_id
    have h_eval : T 1 = (LinearMap.id : ℝ →ₗ[ℝ] ℝ) 1 := congrArg (fun f => f 1) h_id
    norm_num [T] at h_eval
  · exact scalar_multiple_classification_on_one_dim_spaces h_dim T

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.scalar_multiple_classification_on_one_dim_spaces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scalar_multiple_classification_on_one_dim_spaces

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.scalar_multiple_classification_on_one_dim_spaces_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scalar_multiple_classification_on_one_dim_spaces_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1
