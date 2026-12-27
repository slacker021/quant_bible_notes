import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.NormNum

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings / Chapter 1 - Vector Space of Linear Maps
# Target: Propositions 1–5: Algebraic Properties of Products of Linear Maps
# Markdown Proof: [[Proof of Algebraic Properties of Products of Linear Maps]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Definition 3.8 & Theorem 3.9 (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 over an
  arbitrary scalar field `𝔽` and vector spaces `U`, `V`, `W`, `Z`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup _]`, `[Module 𝔽 _]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1

-- Shared ambient scalar field and vector spaces (canonical typeclasses only).
variable {𝔽 : Type*} [Field 𝔽]
variable {U V W Z : Type*}
variable [AddCommGroup U] [Module 𝔽 U]
variable [AddCommGroup V] [Module 𝔽 V]
variable [AddCommGroup W] [Module 𝔽 W]
variable [AddCommGroup Z] [Module 𝔽 Z]

section Proposition1

/--
Verifies that the composite of two linear maps `T : U →ₗ[𝔽] V` and `S : V →ₗ[𝔽] W`
is additive and homogeneous, hence defines a linear map `S.comp T : U →ₗ[𝔽] W`.
-/
theorem product_of_linear_maps_is_linear
    (T : U →ₗ[𝔽] V)
    (S : V →ₗ[𝔽] W) :
    (∀ u₁ u₂ : U, (S.comp T) (u₁ + u₂) = (S.comp T) u₁ + (S.comp T) u₂) ∧
    (∀ (c : 𝔽) (u : U), (S.comp T) (c • u) = c • (S.comp T) u) := by
  constructor
  · -- Step 1: Additivity of `S ∘ T`.
    intro u₁ u₂
    calc
      (S.comp T) (u₁ + u₂) = S (T (u₁ + u₂)) := rfl
      _ = S (T u₁ + T u₂) := by rw [T.map_add]
      _ = S (T u₁) + S (T u₂) := by rw [S.map_add]
      _ = (S.comp T) u₁ + (S.comp T) u₂ := rfl
  · -- Step 2: Homogeneity of `S ∘ T`.
    intro c u
    calc
      (S.comp T) (c • u) = S (T (c • u)) := rfl
      _ = S (c • T u) := by rw [T.map_smul]
      _ = c • S (T u) := by rw [S.map_smul]
      _ = c • (S.comp T) u := rfl

end Proposition1

section Proposition2

/--
Establishes associativity of the product (composition) of three linear maps.
-/
theorem product_of_linear_maps_assoc
    (T₃ : U →ₗ[𝔽] V)
    (T₂ : V →ₗ[𝔽] W)
    (T₁ : W →ₗ[𝔽] Z) :
    (T₁.comp T₂).comp T₃ = T₁.comp (T₂.comp T₃) := by
  ext u
  calc
    ((T₁.comp T₂).comp T₃) u = (T₁.comp T₂) (T₃ u) := rfl
    _ = T₁ (T₂ (T₃ u)) := rfl
    _ = T₁ ((T₂.comp T₃) u) := rfl
    _ = (T₁.comp (T₂.comp T₃)) u := rfl

end Proposition2

section Proposition3

/--
Establishes that the identity linear map acts as both right and left multiplicative
identity for composition of linear maps.
-/
theorem product_of_linear_maps_id
    (T : V →ₗ[𝔽] W) :
    T.comp (LinearMap.id (R := 𝔽) (M := V)) = T ∧
    (LinearMap.id (R := 𝔽) (M := W)).comp T = T := by
  constructor
  · ext v
    calc
      (T.comp (LinearMap.id (R := 𝔽) (M := V))) v = T ((LinearMap.id (R := 𝔽) (M := V)) v) := rfl
      _ = T v := rfl
  · ext v
    calc
      ((LinearMap.id (R := 𝔽) (M := W)).comp T) v = (LinearMap.id (R := 𝔽) (M := W)) (T v) := rfl
      _ = T v := rfl

end Proposition3

section Proposition4

/--
Establishes right and left distributivity of the product of linear maps over addition.
-/
theorem product_of_linear_maps_distrib
    (T T₁ T₂ : U →ₗ[𝔽] V)
    (S S₁ S₂ : V →ₗ[𝔽] W) :
    (S₁ + S₂).comp T = S₁.comp T + S₂.comp T ∧
    S.comp (T₁ + T₂) = S.comp T₁ + S.comp T₂ := by
  constructor
  · -- Step 1: Right distributivity.
    ext u
    calc
      ((S₁ + S₂).comp T) u = (S₁ + S₂) (T u) := rfl
      _ = S₁ (T u) + S₂ (T u) := by rfl
      _ = (S₁.comp T) u + (S₂.comp T) u := rfl
      _ = (S₁.comp T + S₂.comp T) u := by rfl
  · -- Step 2: Left distributivity.
    ext u
    calc
      (S.comp (T₁ + T₂)) u = S ((T₁ + T₂) u) := rfl
      _ = S (T₁ u + T₂ u) := by rfl
      _ = S (T₁ u) + S (T₂ u) := by rw [S.map_add]
      _ = (S.comp T₁) u + (S.comp T₂) u := rfl
      _ = (S.comp T₁ + S.comp T₂) u := by rfl

end Proposition4

section Proposition5

/--
Establishes compatibility of scalar multiplication with the product of linear maps.
-/
theorem product_of_linear_maps_smul
    (T : U →ₗ[𝔽] V)
    (S : V →ₗ[𝔽] W)
    (c : 𝔽) :
    (c • S).comp T = c • (S.comp T) ∧
    S.comp (c • T) = c • (S.comp T) := by
  constructor
  · -- Step 1: `(c • S) ∘ T = c • (S ∘ T)`.
    ext u
    calc
      ((c • S).comp T) u = (c • S) (T u) := rfl
      _ = c • S (T u) := by rfl
      _ = c • (S.comp T) u := rfl
      _ = (c • (S.comp T)) u := by rfl
  · -- Step 2: `S ∘ (c • T) = c • (S ∘ T)`.
    ext u
    calc
      (S.comp (c • T)) u = S ((c • T) u) := rfl
      _ = S (c • T u) := by rfl
      _ = c • S (T u) := by rw [S.map_smul]
      _ = c • (S.comp T) u := rfl
      _ = (c • (S.comp T)) u := by rfl

end Proposition5

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Supplies an explicit non-degenerate witness on `ℚ × ℚ` mirroring the preamble
of the Markdown proof: `T(x₁, x₂) = (x₁ + x₂, x₂)`, `S(x₁, x₂) = (x₁, 0)`, `c = 2`,
for which `(S.comp T) (1, 0) = (1, 0) ≠ (0, 0)`.
-/
lemma algebraic_properties_of_products_witness :
    ∃ (T S : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)) (c : ℚ),
      c = 2 ∧
      (S.comp T) (1, 0) ≠ 0 := by
  let T : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
    { toFun := fun x => (x.1 + x.2, x.2)
      map_add' := fun x y => by
        apply Prod.ext
        · exact add_add_add_comm x.1 y.1 x.2 y.2
        · rfl
      map_smul' := fun r x => by
        apply Prod.ext
        · exact (mul_add r x.1 x.2).symm
        · rfl }
  let S : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
    { toFun := fun x => (x.1, 0)
      map_add' := fun x y => by
        apply Prod.ext
        · rfl
        · exact (add_zero (0 : ℚ)).symm
      map_smul' := fun r x => by
        apply Prod.ext
        · rfl
        · exact (mul_zero r).symm }
  refine ⟨T, S, 2, rfl, ?_⟩
  intro h_zero
  have h0 : ((S.comp T) (1, 0)).1 = 0 := congrArg Prod.fst h_zero
  have h1 : ((S.comp T) (1, 0)).1 = 1 := by norm_num [T, S]
  exact one_ne_zero (h1.symm.trans h0)

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.product_of_linear_maps_is_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms product_of_linear_maps_is_linear

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.product_of_linear_maps_assoc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms product_of_linear_maps_assoc

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.product_of_linear_maps_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms product_of_linear_maps_id

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.product_of_linear_maps_distrib' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms product_of_linear_maps_distrib

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.product_of_linear_maps_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms product_of_linear_maps_smul

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.algebraic_properties_of_products_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms algebraic_properties_of_products_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1
