-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Data.Set.Finite.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7, Chapter 6 - Consequences of Singular Value Decomposition
# Target: Openness and Density of Invertible Operators
# Markdown Proof: [[Proof of Openness and Density of Invertible Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 7
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1
  using `RCLike 𝕜` to cover both `ℝ` and `ℂ`. Additional Lean-only technical
  typeclasses: `[NormedAddCommGroup V]`, `[InnerProductSpace 𝕜 V]`, and
  `[FiniteDimensional 𝕜 V]`. In Part 2, the Lean proof uses the equivalent
  finite-spectrum perturbation `S = T - c • I` for a small positive real `c < ε`
  outside the finite set of eigenvalues of `T`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6

open ContinuousLinearMap

-- Zone 3: Private Algebraic Helper Lemmas
/--
Shows that a bijective continuous linear operator on a finite-dimensional normed
space is a unit in the algebra of continuous linear operators.
-/
private lemma isUnit_of_bijective_finDim
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →L[𝕜] V)
    (h_bij : Function.Bijective T) :
    IsUnit T := by
  let e : V ≃ₗ[𝕜] V := LinearEquiv.ofBijective T.toLinearMap h_bij
  let S : V →L[𝕜] V := e.symm.toLinearMap.toContinuousLinearMap
  have h_left : S.comp T = ContinuousLinearMap.id 𝕜 V := by
    ext v
    exact e.symm_apply_apply v
  have h_right : T.comp S = ContinuousLinearMap.id 𝕜 V := by
    ext v
    exact e.apply_symm_apply v
  exact ⟨⟨T, S, h_right, h_left⟩, rfl⟩

/--
Shows that on a nontrivial finite-dimensional inner product space, the inverse
of any invertible operator has strictly positive operator norm.
-/
private lemma norm_inv_pos
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [Nontrivial V]
    (S : (V →L[𝕜] V)ˣ) :
    0 < ‖(↑S⁻¹ : V →L[𝕜] V)‖ := by
  by_contra h_not_pos
  have h_le : ‖(↑S⁻¹ : V →L[𝕜] V)‖ ≤ 0 := le_of_not_gt h_not_pos
  have h_zero : (↑S⁻¹ : V →L[𝕜] V) = 0 :=
    norm_eq_zero.mp (le_antisymm h_le (norm_nonneg _))
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h_eq : (ContinuousLinearMap.id 𝕜 V) v = 0 := by
    calc
      (ContinuousLinearMap.id 𝕜 V) v = ((S : V →L[𝕜] V).comp (↑S⁻¹ : V →L[𝕜] V)) v := by
        have h_mul : (S : V →L[𝕜] V) * (↑S⁻¹ : V →L[𝕜] V) = 1 := S.mul_inv
        exact congrArg (fun f : V →L[𝕜] V => f v) h_mul.symm
      _ = (S : V →L[𝕜] V) ((↑S⁻¹ : V →L[𝕜] V) v) := rfl
      _ = (S : V →L[𝕜] V) 0 := by rw [h_zero]; rfl
      _ = 0 := map_zero _
  exact hv h_eq

-- Zone 4: Primary Target Theorems

section Part1a
/--
Part 1(a): Any operator `T` on a finite-dimensional inner product space satisfying
`‖I - T‖ < 1` is bijective and hence invertible (`IsUnit T`).
-/
theorem invertible_of_norm_id_sub_lt_one
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →L[𝕜] V)
    (h_dist : ‖ContinuousLinearMap.id 𝕜 V - T‖ < 1) :
    IsUnit T := by
  -- Milestone 1: Prove injectivity from the operator norm bound.
  have h_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv_ne
    have h_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have h_sub_eq : (ContinuousLinearMap.id 𝕜 V - T) v = v := by
      simp [hv]
    have h_bound : ‖v‖ ≤ ‖ContinuousLinearMap.id 𝕜 V - T‖ * ‖v‖ := by
      calc
        ‖v‖ = ‖(ContinuousLinearMap.id 𝕜 V - T) v‖ := by rw [h_sub_eq]
        _ ≤ ‖ContinuousLinearMap.id 𝕜 V - T‖ * ‖v‖ := (ContinuousLinearMap.id 𝕜 V - T).le_opNorm v
    have h_one_le : (1 : ℝ) ≤ ‖ContinuousLinearMap.id 𝕜 V - T‖ := by
      nlinarith
    linarith
  -- Milestone 2: In finite dimensions, injectivity implies bijectivity and invertibility.
  have h_surj : Function.Surjective T := LinearMap.injective_iff_surjective.mp h_inj
  exact isUnit_of_bijective_finDim T ⟨h_inj, h_surj⟩
end Part1a

section Part1b
/--
Part 1(b): Around any invertible operator `S` on a nontrivial finite-dimensional
inner product space, every operator `T` with `‖S - T‖ < 1 / ‖S⁻¹‖` is invertible.
-/
theorem invertible_of_norm_sub_lt_inv_norm
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [Nontrivial V]
    (S : (V →L[𝕜] V)ˣ)
    (T : V →L[𝕜] V)
    (h_dist : ‖(S : V →L[𝕜] V) - T‖ < 1 / ‖(↑S⁻¹ : V →L[𝕜] V)‖) :
    IsUnit T := by
  have h_inv_pos : 0 < ‖(↑S⁻¹ : V →L[𝕜] V)‖ := norm_inv_pos S
  -- Milestone 1: Rewrite `I - S⁻¹ T = S⁻¹ (S - T)` and bound its norm below `1`.
  have h_factor : ContinuousLinearMap.id 𝕜 V - (↑S⁻¹ : V →L[𝕜] V).comp T =
      (↑S⁻¹ : V →L[𝕜] V).comp ((S : V →L[𝕜] V) - T) := by
    ext v
    have h_mul : ((↑S⁻¹ : V →L[𝕜] V).comp (S : V →L[𝕜] V)) v = v := by
      have h_eq : (↑S⁻¹ : V →L[𝕜] V) * (S : V →L[𝕜] V) = 1 := S.inv_mul
      exact congrArg (fun f : V →L[𝕜] V => f v) h_eq
    simp [h_mul]
  have h_norm_lt_one : ‖ContinuousLinearMap.id 𝕜 V - (↑S⁻¹ : V →L[𝕜] V).comp T‖ < 1 := by
    calc
      ‖ContinuousLinearMap.id 𝕜 V - (↑S⁻¹ : V →L[𝕜] V).comp T‖
          = ‖(↑S⁻¹ : V →L[𝕜] V).comp ((S : V →L[𝕜] V) - T)‖ := by rw [h_factor]
      _ ≤ ‖(↑S⁻¹ : V →L[𝕜] V)‖ * ‖(S : V →L[𝕜] V) - T‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ < ‖(↑S⁻¹ : V →L[𝕜] V)‖ * (1 / ‖(↑S⁻¹ : V →L[𝕜] V)‖) := by
          exact mul_lt_mul_of_pos_left h_dist h_inv_pos
      _ = 1 := by
          have h_ne : ‖(↑S⁻¹ : V →L[𝕜] V)‖ ≠ 0 := ne_of_gt h_inv_pos
          field_simp [h_ne]
  -- Milestone 2: Apply Part 1(a) to `S⁻¹ T` and compose with `S`.
  have h_comp_unit : IsUnit ((↑S⁻¹ : V →L[𝕜] V).comp T) :=
    invertible_of_norm_id_sub_lt_one ((↑S⁻¹ : V →L[𝕜] V).comp T) h_norm_lt_one
  have h_T_eq : T = (S : V →L[𝕜] V).comp ((↑S⁻¹ : V →L[𝕜] V).comp T) := by
    ext v
    have h_mul : ((S : V →L[𝕜] V).comp (↑S⁻¹ : V →L[𝕜] V)) (T v) = T v := by
      have h_eq : (S : V →L[𝕜] V) * (↑S⁻¹ : V →L[𝕜] V) = 1 := S.mul_inv
      exact congrArg (fun f : V →L[𝕜] V => f (T v)) h_eq
    simpa using h_mul.symm
  rw [h_T_eq]
  exact S.isUnit.mul h_comp_unit

/--
Part 1 (Openness): The set of invertible operators on a finite-dimensional inner
product space is open in the operator norm topology.
-/
theorem isOpen_invertible_operators
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [Nontrivial V] :
    IsOpen {T : V →L[𝕜] V | IsUnit T} := by
  rw [Metric.isOpen_iff]
  intro T hT
  obtain ⟨S, rfl⟩ := hT
  refine ⟨1 / ‖(↑S⁻¹ : V →L[𝕜] V)‖, ?_, ?_⟩
  · exact div_pos one_pos (norm_inv_pos S)
  · intro U hU
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hU
    exact invertible_of_norm_sub_lt_inv_norm S U hU
end Part1b

section Part2
/--
Part 2 (Density): For any operator `T` on a nontrivial finite-dimensional inner
product space and any `ε > 0`, there exists an invertible operator `S` satisfying
`0 < ‖T - S‖ < ε`.
-/
theorem exists_invertible_operator_close
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [Nontrivial V]
    (T : V →L[𝕜] V)
    (ε : ℝ)
    (h_eps : 0 < ε) :
    ∃ S : V →L[𝕜] V, IsUnit S ∧ 0 < ‖T - S‖ ∧ ‖T - S‖ < ε := by
  -- Milestone 1: Choose a small positive real scalar `c ∈ (0, ε)` that is not an eigenvalue of `T`.
  let bad : Set ℝ := {c : ℝ | Module.End.HasEigenvalue T.toLinearMap (c : 𝕜)}
  have h_bad_finite : bad.Finite := by
    have h_eig_finite : {μ : 𝕜 | Module.End.HasEigenvalue T.toLinearMap μ}.Finite :=
      Module.End.finite_hasEigenvalue T.toLinearMap
    refine h_eig_finite.preimage ?_
    intro x _ y _ hxy
    exact RCLike.ofReal_injective hxy
  have h_inf : (Set.Ioo (0 : ℝ) ε).Infinite := Set.Ioo_infinite h_eps
  obtain ⟨c, hc_mem, hc_not_bad⟩ := (h_inf.sdiff h_bad_finite).nonempty
  -- Milestone 2: Show `S = T - (c : 𝕜) • I` is injective and hence invertible.
  let S : V →L[𝕜] V := T - (c : 𝕜) • ContinuousLinearMap.id 𝕜 V
  have h_inj : Function.Injective S := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv_ne
    have h_eq : T.toLinearMap v = (c : 𝕜) • v := by
      have h_sub : T v - (c : 𝕜) • v = 0 := hv
      exact sub_eq_zero.mp h_sub
    have h_mem : v ∈ Module.End.eigenspace T.toLinearMap (c : 𝕜) := by
      rw [Module.End.mem_eigenspace_iff]
      exact h_eq
    have h_eig : Module.End.HasEigenvalue T.toLinearMap (c : 𝕜) :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨h_mem, hv_ne⟩
    exact hc_not_bad h_eig
  have h_unit : IsUnit S :=
    isUnit_of_bijective_finDim S ⟨h_inj, LinearMap.injective_iff_surjective.mp h_inj⟩
  -- Milestone 3: Compute `‖T - S‖ = c ∈ (0, ε)`.
  have h_diff_eq : T - S = (c : 𝕜) • ContinuousLinearMap.id 𝕜 V := by
    ext v
    simp [S]
  have h_norm_eq : ‖T - S‖ = c := by
    rw [h_diff_eq, norm_smul, RCLike.norm_ofReal, abs_of_pos hc_mem.1,
      ContinuousLinearMap.norm_id, mul_one]
  refine ⟨S, h_unit, ?_, ?_⟩
  · rw [h_norm_eq]
    exact hc_mem.1
  · rw [h_norm_eq]
    exact hc_mem.2
end Part2

-- Zone 5: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `invertible_of_norm_sub_lt_inv_norm` and
`exists_invertible_operator_close` are jointly satisfiable on a nontrivial
finite-dimensional real inner product space.
-/
lemma openness_and_density_witness :
    ∃ (S : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ)
      (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      IsUnit (S : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ∧
      ‖(S : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) - T‖ <
        1 / ‖(↑S⁻¹ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ∧
      IsUnit T := by
  refine ⟨1, ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)), (1 : _ˣ).isUnit, ?_, isUnit_one⟩
  have h_sub : ((1 : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) = 0 := sub_self _
  rw [h_sub, norm_zero]
  exact div_pos one_pos (norm_inv_pos 1)

-- Zone 6: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.invertible_of_norm_id_sub_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invertible_of_norm_id_sub_lt_one

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.invertible_of_norm_sub_lt_inv_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invertible_of_norm_sub_lt_inv_norm

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.isOpen_invertible_operators' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isOpen_invertible_operators

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.exists_invertible_operator_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_invertible_operator_close

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.openness_and_density_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms openness_and_density_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6
