import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.CoordinateRepresentationOfQuadraticForms

/-!
# Verification Check File
# Target: `CoordinateRepresentationOfQuadraticForms`
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.Checks

example
    {F : Type*} [Field F] {n : ℕ} (h_pos : 0 < n) (q : (Fin n → F) → F) :
    (∃ β : LinearMap.BilinForm F (Fin n → F), ∀ x : Fin n → F, q x = β x x) ↔
      (∃ A : Fin n → Fin n → F,
        ∀ x : Fin n → F, q x = ∑ k : Fin n, ∑ j : Fin n, A j k * x j * x k) :=
  coordinate_representation_of_quadratic_forms h_pos q

example :
    ∃ (q : (Fin 2 → ℝ) → ℝ) (A : Fin 2 → Fin 2 → ℝ),
      (0 < (2 : ℕ)) ∧
      (∀ x : Fin 2 → ℝ, q x = ∑ k : Fin 2, ∑ j : Fin 2, A j k * x j * x k) ∧
      (∃ β : LinearMap.BilinForm ℝ (Fin 2 → ℝ), ∀ x : Fin 2 → ℝ, q x = β x x) ∧
      (∃ x₁ x₂ : Fin 2 → ℝ, q x₁ ≠ q x₂) :=
  coordinate_representation_of_quadratic_forms_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.coordinate_representation_of_quadratic_forms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coordinate_representation_of_quadratic_forms

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.Checks
