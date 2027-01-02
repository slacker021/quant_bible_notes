-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 3 - Determinants
# Target: Theorem: Volume Scaling Law for Linear Operators on ℝⁿ
# Markdown Proof:
  [[Proof of Volume Scaling Law for Linear Operators on Rn]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note:
  `ℝⁿ` equipped with the standard Euclidean inner product is modeled as
  `EuclideanSpace ℝ (Fin n)`. The `n`-dimensional Lebesgue volume is
  `MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))`,
  taking values in `ENNReal = [0, ∞]` with the standard convention `0 * ∞ = 0`.
  `T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)` is a linear operator.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

open MeasureTheory

-- Zone 3: Primary Target Theorem (Volume Scaling Law)

/--
For any `n ≥ 1`, any linear operator `T` on `ℝⁿ` (`EuclideanSpace ℝ (Fin n)`),
and any subset `Ω ⊆ ℝⁿ`,
`volume (T '' Ω) = ENNReal.ofReal |det T| * volume Ω`.
-/
theorem volume_image_linearMap_eq_abs_det_mul
    {n : ℕ} (_hn : 1 ≤ n)
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    volume (T '' Ω) = ENNReal.ofReal |LinearMap.det T| * volume Ω :=
  Measure.addHaar_image_linearMap volume T Ω

/--
Non-vacuity witness matching the Markdown proof:
for `n = 2`, `T₀(x₁, x₂) = (2x₁, 3x₂)`, and `Ω₀ = {x | x₀ ∈ (0, 1) ∧ x₁ ∈ (0, 1)}`,
`|det T₀| = 6`, `volume Ω₀ = 1`, `volume (T₀ '' Ω₀) = 6`, and the scaling law holds.
-/
theorem volume_scaling_law_witness :
    ∃ (T₀ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))),
      |LinearMap.det T₀| = 6 ∧
      volume Ω₀ = 1 ∧
      volume (T₀ '' Ω₀) = 6 ∧
      volume (T₀ '' Ω₀) = ENNReal.ofReal |LinearMap.det T₀| * volume Ω₀ := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let T_pi : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x i => if i = 0 then 2 * x 0 else 3 * x 1
      map_add' := by
        intro x y; ext i; fin_cases i <;> simp [mul_add]
      map_smul' := by
        intro c x; ext i; fin_cases i <;> simp [mul_left_comm] }
  let T₀ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    e.symm.toLinearMap ∘ₗ T_pi ∘ₗ e.toLinearMap
  let Ω₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
    e ⁻¹' (Set.pi Set.univ fun _ : Fin 2 => Set.Ioo (0 : ℝ) 1)
  have hdet : LinearMap.det T₀ = 6 := by
    have h1 : LinearMap.det T₀ = LinearMap.det T_pi := by
      simpa [T₀, LinearMap.comp_assoc] using LinearMap.det_conj T_pi e.symm
    rw [h1]
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)) T_pi]
    rw [Matrix.det_fin_two]
    simp [T_pi]
    norm_num
  have habs : |LinearMap.det T₀| = 6 := by
    rw [hdet]; norm_num
  have hvol_Ω₀ : volume Ω₀ = 1 := by
    have hmp := PiLp.volume_preserving_ofLp (Fin 2)
    have hmeas : MeasurableSet (Set.pi Set.univ fun _ : Fin 2 => Set.Ioo (0 : ℝ) 1) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ioo
    have h := hmp.measure_preimage hmeas.nullMeasurableSet
    rw [show Ω₀ = WithLp.ofLp ⁻¹' (Set.pi Set.univ fun _ : Fin 2 => Set.Ioo (0 : ℝ) 1) from rfl]
    simpa [Real.volume_pi_Ioo] using h
  have hscale : volume (T₀ '' Ω₀) = ENNReal.ofReal |LinearMap.det T₀| * volume Ω₀ :=
    volume_image_linearMap_eq_abs_det_mul (by norm_num) T₀ Ω₀
  have hvol_img : volume (T₀ '' Ω₀) = 6 := by
    rw [hscale, habs, hvol_Ω₀, mul_one]
    norm_num
  exact ⟨T₀, Ω₀, habs, hvol_Ω₀, hvol_img, hscale⟩

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3
