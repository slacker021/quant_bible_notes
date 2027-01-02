import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.OperatorRepresentationOfBilinearForms

/-!
# Verification Check File
# Target: `OperatorRepresentationOfBilinearForms`
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.Checks

example
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V]
    (β : LinearMap.BilinForm ℝ V) :
    ∃! T : V →ₗ[ℝ] V, ∀ u v : V, β u v = inner ℝ u (T v) :=
  exists_unique_operator_representing_bilinForm β

example
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V]
    (β : LinearMap.BilinForm ℝ V) (T : V →ₗ[ℝ] V)
    (hT : ∀ u v : V, β u v = inner ℝ u (T v)) :
    ((∀ u v : V, β u v = β v u) ∧ (∀ v : V, 0 ≤ β v v) ∧ (∀ v : V, β v v = 0 → v = 0)) ↔
      (T.IsSymmetric ∧ (∀ v : V, 0 ≤ inner ℝ (T v) v) ∧ Function.Bijective T) :=
  bilinForm_is_inner_product_iff_pos_invertible_operator β T hT

example :
    ∃ (β : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 2)))
      (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      (∀ u v, β u v = inner ℝ u (T v)) ∧
      (T.IsSymmetric ∧ (∀ v, 0 ≤ inner ℝ (T v) v) ∧ Function.Bijective T) ∧
      ((∀ u v, β u v = β v u) ∧ (∀ v, 0 ≤ β v v) ∧ (∀ v, β v v = 0 → v = 0)) :=
  operator_representation_of_bilinForm_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.exists_unique_operator_representing_bilinForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unique_operator_representing_bilinForm

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.bilinForm_is_inner_product_iff_pos_invertible_operator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bilinForm_is_inner_product_iff_pos_invertible_operator

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.Checks
