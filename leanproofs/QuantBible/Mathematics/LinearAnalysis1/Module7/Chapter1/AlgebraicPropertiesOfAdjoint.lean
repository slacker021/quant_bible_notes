import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 1
# Target: Proposition: Algebraic Properties of the Adjoint
# Markdown Proof: [[Proof of Algebraic Properties of the Adjoint]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Prop. 7.6
  (ISBN: 978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup]`,
  `[InnerProductSpace 𝕜]`, and `[FiniteDimensional 𝕜]` over `V`, `W`, and `U`.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1

open LinearMap
open scoped InnerProductSpace

section AlgebraicProperties

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V W U : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
variable [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
variable [NormedAddCommGroup U] [InnerProductSpace 𝕜 U] [FiniteDimensional 𝕜 U]

/--
Establishes additivity of the adjoint map: `(S + T)* = S* + T*`.
-/
theorem adjoint_add_eq
    (S T : V →ₗ[𝕜] W) :
    adjoint (S + T) = adjoint S + adjoint T := by
  exact map_add adjoint S T

/--
Establishes conjugate homogeneity of the adjoint map: `(c • T)* = conj(c) • T*`.
-/
theorem adjoint_smul_eq
    (c : 𝕜)
    (T : V →ₗ[𝕜] W) :
    adjoint (c • T) = starRingEnd 𝕜 c • adjoint T := by
  exact map_smulₛₗ adjoint c T

/--
Establishes the involution property of the adjoint map: `(T*)* = T`.
-/
theorem adjoint_adjoint_eq
    (T : V →ₗ[𝕜] W) :
    adjoint (adjoint T) = T := by
  exact adjoint_adjoint T

/--
Establishes contravariance of the adjoint under composition: `(S ∘ T)* = T* ∘ S*`.
-/
theorem adjoint_comp_eq
    (S : W →ₗ[𝕜] U)
    (T : V →ₗ[𝕜] W) :
    adjoint (S.comp T) = (adjoint T).comp (adjoint S) := by
  exact adjoint_comp S T

/--
Establishes that the adjoint of the identity operator is the identity operator: `I* = I`.
-/
theorem adjoint_id_eq :
    adjoint (LinearMap.id (R := 𝕜) (M := V)) = LinearMap.id := by
  exact adjoint_id

/--
Establishes that the adjoint of an invertible linear map is invertible with
inverse equal to the adjoint of the inverse: `(T*)*⁻¹ = (T⁻¹)*`.
-/
theorem adjoint_inverse_eq
    (T : V ≃ₗ[𝕜] W) :
    (adjoint T.toLinearMap).comp (adjoint T.symm.toLinearMap) = LinearMap.id ∧
    (adjoint T.symm.toLinearMap).comp (adjoint T.toLinearMap) = LinearMap.id := by
  constructor
  · calc
      (adjoint T.toLinearMap).comp (adjoint T.symm.toLinearMap)
          = adjoint (T.symm.toLinearMap.comp T.toLinearMap) := (adjoint_comp _ _).symm
      _ = adjoint (LinearMap.id (R := 𝕜) (M := V)) := by
            congr 1
            ext v
            exact T.symm_apply_apply v
      _ = LinearMap.id := adjoint_id
  · calc
      (adjoint T.symm.toLinearMap).comp (adjoint T.toLinearMap)
          = adjoint (T.toLinearMap.comp T.symm.toLinearMap) := (adjoint_comp _ _).symm
      _ = adjoint (LinearMap.id (R := 𝕜) (M := W)) := by
            congr 1
            ext w
            exact T.apply_symm_apply w
      _ = LinearMap.id := adjoint_id

end AlgebraicProperties

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.adjoint_add_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms adjoint_add_eq

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.adjoint_smul_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms adjoint_smul_eq

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.adjoint_adjoint_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms adjoint_adjoint_eq

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.adjoint_comp_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms adjoint_comp_eq

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.adjoint_id_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms adjoint_id_eq

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.adjoint_inverse_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms adjoint_inverse_eq

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1
