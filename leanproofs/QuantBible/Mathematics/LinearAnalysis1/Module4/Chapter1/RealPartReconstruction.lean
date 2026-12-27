import Mathlib.Analysis.Complex.Basic

/-!
# Real-Part Reconstruction of Complex Linear Functionals

Source markdown proof:
`src/Mathematics/Linear Analysis 1/Module 4 - Polynomials/Proofs and Derivations/`
`Proof of Real-Part Reconstruction of Complex Linear Functionals.md`

For any complex vector space `V` and any `ℂ`-linear functional `φ : V →ₗ[ℂ] ℂ`,
define `σ : V → ℝ` by `σ v := (φ v).re`. Viewing `V` as a real vector space by
restricting scalars along `ℝ → ℂ`, `σ` is `ℝ`-linear and `φ` is reconstructed from
`σ` by:
```
φ v = (σ v : ℂ) - Complex.I * (σ (Complex.I • v) : ℂ)
```
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The real part of a complex linear functional `φ : V →ₗ[ℂ] ℂ`, viewed as an
`ℝ`-linear map `V →ₗ[ℝ] ℝ` by restricting scalars from `ℂ` to `ℝ`. -/
def realPartFunctional (φ : V →ₗ[ℂ] ℂ) : V →ₗ[ℝ] ℝ where
  toFun v := (φ v).re
  map_add' u v := by
    simp [map_add]
  map_smul' c v := by
    simp

@[simp]
lemma realPartFunctional_apply (φ : V →ₗ[ℂ] ℂ) (v : V) :
    realPartFunctional φ v = (φ v).re := rfl

/-- Reconstruction of a complex linear functional from its real part:
`φ v = (σ v : ℂ) - i · (σ (i • v) : ℂ)`. -/
theorem realPart_reconstruction (φ : V →ₗ[ℂ] ℂ) (v : V) :
    φ v =
      (realPartFunctional φ v : ℂ) -
        Complex.I * (realPartFunctional φ (Complex.I • v) : ℂ) := by
  simp only [realPartFunctional_apply, map_smul, smul_eq_mul, Complex.I_mul_re]
  apply Complex.ext
  · simp
  · simp

/-- Combined statement: `σ := realPartFunctional φ` is `ℝ`-linear (bundled as
`V →ₗ[ℝ] ℝ`), agrees pointwise with `fun v => (φ v).re`, and reconstructs `φ`. -/
theorem realPart_linear_and_reconstruction (φ : V →ₗ[ℂ] ℂ) :
    (∀ v : V, realPartFunctional φ v = (φ v).re) ∧
    (∀ v : V,
      φ v =
        (realPartFunctional φ v : ℂ) -
          Complex.I * (realPartFunctional φ (Complex.I • v) : ℂ)) :=
  ⟨fun _ => rfl, realPart_reconstruction φ⟩

/-- Non-degenerate witness on `V = ℂ` with `φ z = (2 - 3i) z`. -/
def witnessFunctional : ℂ →ₗ[ℂ] ℂ :=
  LinearMap.mulLeft ℂ (2 - 3 * Complex.I)

/-- Non-vacuity check: `witnessFunctional` is non-zero and satisfies both
`ℝ`-linearity of its real part and the reconstruction identity. -/
theorem witness_realPart_reconstruction :
    witnessFunctional 1 ≠ 0 ∧
    ∀ z : ℂ,
      witnessFunctional z =
        (realPartFunctional witnessFunctional z : ℂ) -
          Complex.I * (realPartFunctional witnessFunctional (Complex.I • z) : ℂ) := by
  constructor
  · intro h
    have hre : (witnessFunctional 1).re = 0 := congrArg Complex.re h
    simp [witnessFunctional] at hre
  · exact realPart_reconstruction witnessFunctional

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.realPart_reconstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms realPart_reconstruction

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1
