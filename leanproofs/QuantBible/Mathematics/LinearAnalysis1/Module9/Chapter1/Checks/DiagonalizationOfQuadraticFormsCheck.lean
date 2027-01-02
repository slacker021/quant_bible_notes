import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.DiagonalizationOfQuadraticForms

/-!
# Verification Check File
# Target: `DiagonalizationOfQuadraticForms`
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.Checks

open scoped RealInnerProductSpace

example
    {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (q : V → F)
    (hq : ∃ β : LinearMap.BilinForm F V, ∀ v : V, q v = β v v) :
    ∃ (e : Module.Basis (Fin (Module.finrank F V)) F V)
      (lam : Fin (Module.finrank F V) → F),
      ∀ x : Fin (Module.finrank F V) → F,
        q (∑ j, x j • e j) = ∑ j, lam j * (x j) ^ 2 :=
  diagonalization_of_quadratic_forms_part_a q hq

example
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (q : V → ℝ)
    (hq : ∃ β : LinearMap.BilinForm ℝ V, ∀ v : V, q v = β v v) :
    ∃ (e : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
      (lam : Fin (Module.finrank ℝ V) → ℝ),
      ∀ x : Fin (Module.finrank ℝ V) → ℝ,
        q (∑ j, x j • e j) = ∑ j, lam j * (x j) ^ 2 :=
  diagonalization_of_quadratic_forms_part_b q hq

example :
    let q₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => 2 * x 0 * x 1
    let s : ℝ := (Real.sqrt 2)⁻¹
    let e₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![s, s]
    let e₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![s, -s]
    (∀ c₀ c₁ : ℝ, q₀ (c₀ • e₀ + c₁ • e₁) = (1 : ℝ) * c₀ ^ 2 + (-1 : ℝ) * c₁ ^ 2) ∧
      (⟪e₀, e₀⟫ = 1 ∧ ⟪e₁, e₁⟫ = 1 ∧ ⟪e₀, e₁⟫ = 0) :=
  diagonalization_of_quadratic_forms_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.diagonalization_of_quadratic_forms_part_a' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diagonalization_of_quadratic_forms_part_a

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.diagonalization_of_quadratic_forms_part_b' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diagonalization_of_quadratic_forms_part_b

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.Checks
