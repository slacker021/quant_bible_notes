-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 4 - Tensor Products
# Target: Theorem: Universal Property of the Tensor Product of Two Vector Spaces
# Markdown Proof:
  [[Proof of Universal Property of the Tensor Product of Two Vector Spaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Uses Mathlib's `TensorProduct` (`V ⊗[F] W`) with pure tensors
  `v ⊗ₜ[F] w` and bilinear maps `V →ₗ[F] W →ₗ[F] U`. We prove both directions of the
  universal property (existence and uniqueness of `Γ̂` from a bilinear map `Γ`, and existence
  and uniqueness of `T♯` from a linear map `T`), as well as the boundary case where either
  `V` or `W` is subsingleton (zero-dimensional).
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

open scoped TensorProduct

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4

-- Zone 3: Main Theorems

/--
Universal property of the tensor product (forward direction):
for any bilinear map `Γ : V →ₗ[F] W →ₗ[F] U`, there exists a unique linear map
`Γ̂ : V ⊗[F] W →ₗ[F] U` such that `Γ̂ (v ⊗ₜ[F] w) = Γ v w` for all `v ∈ V`, `w ∈ W`.
-/
theorem universal_property_tensor_product_forward
    {F V W U : Type*} [Field F]
    [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]
    [AddCommGroup U] [Module F U]
    (Γ : V →ₗ[F] W →ₗ[F] U) :
    ∃! Γhat : V ⊗[F] W →ₗ[F] U, ∀ (v : V) (w : W), Γhat (v ⊗ₜ[F] w) = Γ v w := by
  refine ⟨TensorProduct.lift Γ, ?_, ?_⟩
  · intro v w
    exact TensorProduct.lift.tmul v w
  · intro Γtilde hΓtilde
    apply TensorProduct.ext'
    intro v w
    rw [hΓtilde v w, TensorProduct.lift.tmul]

/--
Universal property of the tensor product (converse direction):
for any linear map `T : V ⊗[F] W →ₗ[F] U`, there exists a unique bilinear map
`T♯ : V →ₗ[F] W →ₗ[F] U` such that `T♯ v w = T (v ⊗ₜ[F] w)` for all `v ∈ V`, `w ∈ W`.
-/
theorem universal_property_tensor_product_converse
    {F V W U : Type*} [Field F]
    [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]
    [AddCommGroup U] [Module F U]
    (T : V ⊗[F] W →ₗ[F] U) :
    ∃! Tsharp : V →ₗ[F] W →ₗ[F] U, ∀ (v : V) (w : W), Tsharp v w = T (v ⊗ₜ[F] w) := by
  refine ⟨(TensorProduct.mk F V W).compr₂ T, ?_, ?_⟩
  · intro v w
    rfl
  · intro Γ hΓ
    ext v w
    exact hΓ v w

/--
Boundary case: if `V` is trivial (`Subsingleton V`, i.e., `dim V = 0`), then every bilinear
map `Γ : V →ₗ[F] W →ₗ[F] U` vanishes and the zero linear map `0` is the unique extension.
-/
theorem universal_property_tensor_product_subsingleton_left
    {F V W U : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Subsingleton V]
    [AddCommGroup W] [Module F W]
    [AddCommGroup U] [Module F U]
    (Γ : V →ₗ[F] W →ₗ[F] U) :
    ∀ (v : V) (w : W), (0 : V ⊗[F] W →ₗ[F] U) (v ⊗ₜ[F] w) = Γ v w := by
  intro v w
  rw [Subsingleton.elim v 0, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]

/--
Boundary case: if `W` is trivial (`Subsingleton W`, i.e., `dim W = 0`), then every bilinear
map `Γ : V →ₗ[F] W →ₗ[F] U` vanishes and the zero linear map `0` is the unique extension.
-/
theorem universal_property_tensor_product_subsingleton_right
    {F V W U : Type*} [Field F]
    [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [Subsingleton W]
    [AddCommGroup U] [Module F U]
    (Γ : V →ₗ[F] W →ₗ[F] U) :
    ∀ (v : V) (w : W), (0 : V ⊗[F] W →ₗ[F] U) (v ⊗ₜ[F] w) = Γ v w := by
  intro v w
  rw [Subsingleton.elim w 0, map_zero, LinearMap.zero_apply]

-- Zone 4: Explicit Non-Vacuity Witness

/-- Standard dot product bilinear map `Γ₀((x₀, x₁), (y₀, y₁)) = x₀ y₀ + x₁ y₁` on `ℝ² × ℝ²`. -/
def dotBilinearWitness : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun x y => x 0 * y 0 + x 1 * y 1)
    (fun x₁ x₂ y => by simp only [Pi.add_apply]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y₁ y₂ => by simp only [Pi.add_apply]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/--
Explicit non-vacuity witness with `V = ℝ²`, `W = ℝ²`, `U = ℝ`, and
`Γ₀((x₀, x₁), (y₀, y₁)) = x₀ y₀ + x₁ y₁`:
the lifted linear map `Γ̂₀ = TensorProduct.lift dotBilinearWitness` satisfies
`Γ̂₀(e_j ⊗ f_k) = δ_{j,k}`, `Γ̂₀(e₀ ⊗ f₀ + e₁ ⊗ f₁) = 2 ≠ 0`, and `(Γ̂₀)♯ = Γ₀`.
-/
theorem universal_property_tensor_product_witness :
    let e : Fin 2 → (Fin 2 → ℝ) := fun i => Pi.single i 1
    let Γhat := TensorProduct.lift dotBilinearWitness
    (∀ j k : Fin 2, Γhat (e j ⊗ₜ[ℝ] e k) = if j = k then 1 else 0) ∧
      Γhat (e 0 ⊗ₜ[ℝ] e 0 + e 1 ⊗ₜ[ℝ] e 1) = 2 ∧
      (∀ x y : Fin 2 → ℝ, Γhat (x ⊗ₜ[ℝ] y) = dotBilinearWitness x y) := by
  intro e Γhat
  refine ⟨?_, ?_, ?_⟩
  · intro j k
    rw [TensorProduct.lift.tmul]
    fin_cases j <;> fin_cases k <;>
      simp [dotBilinearWitness, e]
  · rw [map_add, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    simp [dotBilinearWitness, e]
    norm_num
  · intro x y
    exact TensorProduct.lift.tmul x y

-- Zone 5: Axiom Footprint Verification
/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.universal_property_tensor_product_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms universal_property_tensor_product_forward

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.universal_property_tensor_product_converse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms universal_property_tensor_product_converse

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.universal_property_tensor_product_subsingleton_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms universal_property_tensor_product_subsingleton_left

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.universal_property_tensor_product_subsingleton_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms universal_property_tensor_product_subsingleton_right

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.universal_property_tensor_product_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms universal_property_tensor_product_witness

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4
