import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Coordinate Invariance of Tangency

Formalizes the Proposition on the Coordinate Invariance of Tangency from
Real Analysis 1, Module 5, Chapter 1 (Differentiable Functions).

## Main Results
- `coordinate_invariance_of_tangency`: Under a rigid coordinate transformation
  `Φ(w) = R w + b` (where `R` is a linear isometry equivalence and `b` is a
  constant translation vector), a differentiable curve `r : ℝ → E` with nonzero
  velocity `v₀` at `t₀` transforms to `r̃(t) = R (r t) + b` with:
  1. transformed derivative `R v₀`,
  2. non-vanishing velocity `R v₀ ≠ 0`,
  3. covariant tangent line `{ R (r t₀) + b + λ • R v₀ | λ ∈ ℝ } = Φ '' { r t₀ + λ • v₀ | λ ∈ ℝ }`,
  4. preserved Euclidean deviation norm `‖δ̃(h)‖ = ‖δ(h)‖`, and
  5. preserved first-order geometric contact `lim_{h → 0} ‖δ̃(h)‖ / |h| = 0`.
- `coordinate_invariance_of_tangency_witness`: Non-vacuity witness on `ℝ` with a
  non-constant quadratic curve and nonzero translation.

## Technical Typeclasses
- `NormedAddCommGroup E`, `InnerProductSpace ℝ E`: coordinate-free Euclidean
  ambient space generalizing `ℝ²`.

## Markdown Backlink
- Statement: `src/Mathematics/Real Analysis 1/Module 5 - Differentiation/`
  `Chapter 1 - Differentiable Functions.md`
- Proof: `[[Proof of the Coordinate Invariance of Tangency]]`
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1

/-! ## Zone 2: Definitions -/

/-- The geometric tangent line anchored at `p` in the direction `v`. -/
def tangentLine {E : Type*} [AddCommGroup E] [Module ℝ E] (p v : E) : Set E :=
  { w : E | ∃ lam : ℝ, w = p + lam • v }

/-- A rigid coordinate transformation composed of a linear isometry equivalence
and a constant translation vector. -/
def rigidTransform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : E ≃ₗᵢ[ℝ] E) (b : E) (w : E) : E :=
  R w + b

/-! ## Zone 3: Main Theorem -/

/-- Coordinate invariance of tangency under rigid transformations.

Let `r : ℝ → E` be differentiable at `t₀` with nonzero derivative `v₀`.
Under any rigid transformation `Φ(w) = R w + b` where `R` is a linear isometry
equivalence and `b ∈ E`, the transformed curve `r̃(t) = Φ(r(t))` is differentiable
at `t₀` with nonzero derivative `R v₀`, its geometric tangent line is the image
of the original tangent line under `Φ`, the Euclidean deviation from the linear
approximation is preserved pointwise, and first-order geometric contact holds. -/
theorem coordinate_invariance_of_tangency
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℝ → E) (t₀ : ℝ) (v₀ : E) (R : E ≃ₗᵢ[ℝ] E) (b : E)
    (hr : HasDerivAt r v₀ t₀) (hv₀ : v₀ ≠ 0) :
    let rTilde : ℝ → E := fun t => rigidTransform R b (r t)
    HasDerivAt rTilde (R v₀) t₀ ∧
    R v₀ ≠ 0 ∧
    tangentLine (rTilde t₀) (R v₀) = rigidTransform R b '' tangentLine (r t₀) v₀ ∧
    (∀ h : ℝ,
      ‖rTilde (t₀ + h) - (rTilde t₀ + h • R v₀)‖ =
      ‖r (t₀ + h) - (r t₀ + h • v₀)‖) ∧
    Filter.Tendsto
      (fun h : ℝ => ‖rTilde (t₀ + h) - (rTilde t₀ + h • R v₀)‖ / |h|)
      (nhdsWithin 0 ({0}ᶜ))
      (nhds 0) := by
  intro rTilde
  -- Step 1: Differentiability and transformed tangent vector (eq. 11).
  have hderiv : HasDerivAt rTilde (R v₀) t₀ := by
    have hlin : HasDerivAt (fun t => R (r t)) (R v₀) t₀ := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero] at hr ⊢
      have heq : (fun h : ℝ => R (r (t₀ + h)) - R (r t₀) - h • R v₀) =
          fun h : ℝ => R (r (t₀ + h) - r t₀ - h • v₀) := by
        funext h
        simp [map_sub, map_smul]
      rw [heq]
      rw [← Asymptotics.isLittleO_norm_left]
      exact (Asymptotics.isLittleO_congr (Filter.Eventually.of_forall fun h => R.norm_map _)
        Filter.EventuallyEq.rfl).mpr hr.norm_left
    simpa [rTilde, rigidTransform] using hlin.add_const b
  -- Step 2: Non-degeneracy of the transformed tangent vector.
  have hnonzero : R v₀ ≠ 0 := by
    intro hzero
    exact hv₀ (R.injective (by simpa using hzero))
  -- Step 3: Covariant transformation of the geometric tangent line (eq. 14).
  have hline :
      tangentLine (rTilde t₀) (R v₀) = rigidTransform R b '' tangentLine (r t₀) v₀ := by
    ext w
    constructor
    · rintro ⟨lam, rfl⟩
      refine ⟨r t₀ + lam • v₀, ⟨lam, rfl⟩, ?_⟩
      simp [rTilde, rigidTransform, map_add, map_smul, add_assoc, add_comm]
    · rintro ⟨u, ⟨lam, rfl⟩, rfl⟩
      refine ⟨lam, ?_⟩
      simp [rTilde, rigidTransform, map_add, map_smul, add_assoc, add_comm]
  -- Step 4: Pointwise invariance of the Euclidean deviation norm (eq. 18).
  have hnorm : ∀ h : ℝ,
      ‖rTilde (t₀ + h) - (rTilde t₀ + h • R v₀)‖ =
      ‖r (t₀ + h) - (r t₀ + h • v₀)‖ := by
    intro h
    have hdev :
        rTilde (t₀ + h) - (rTilde t₀ + h • R v₀) =
        R (r (t₀ + h) - (r t₀ + h • v₀)) := by
      simp [rTilde, rigidTransform, map_add, map_smul, sub_eq_add_neg]
      abel
    rw [hdev, R.norm_map]
  -- Step 5: First-order geometric contact in the transformed frame (eq. 19).
  have hcontact :
      Filter.Tendsto
        (fun h : ℝ => ‖rTilde (t₀ + h) - (rTilde t₀ + h • R v₀)‖ / |h|)
        (nhdsWithin 0 ({0}ᶜ))
        (nhds 0) := by
    have hlo : (fun h : ℝ => r (t₀ + h) - r t₀ - h • v₀) =o[nhds 0] (fun h : ℝ => h) := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        (hasDerivAt_iff_isLittleO_nhds_zero.mp hr)
    have htend_orig :
        Filter.Tendsto
          (fun h : ℝ => ‖r (t₀ + h) - (r t₀ + h • v₀)‖ / |h|)
          (nhdsWithin 0 ({0}ᶜ))
          (nhds 0) := by
      have h0 :
          Filter.Tendsto
            (fun h : ℝ => ‖r (t₀ + h) - r t₀ - h • v₀‖ / ‖h‖)
            (nhds 0)
            (nhds 0) := hlo.norm_left.norm_right.tendsto_div_nhds_zero
      refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards with h
      simp [sub_eq_add_neg, Real.norm_eq_abs, add_assoc]
      congr 2
      abel
    refine htend_orig.congr fun h => ?_
    rw [hnorm h]
  exact ⟨hderiv, hnonzero, hline, hnorm, hcontact⟩

/-! ## Zone 4: Non-Vacuity Witness -/

/-- Non-vacuity witness certifying that all hypotheses of
`coordinate_invariance_of_tangency` are jointly satisfiable on a non-degenerate
curve in `ℝ`. -/
theorem coordinate_invariance_of_tangency_witness :
    ∃ (r : ℝ → ℝ) (t₀ : ℝ) (v₀ : ℝ) (R : ℝ ≃ₗᵢ[ℝ] ℝ) (b : ℝ),
      HasDerivAt r v₀ t₀ ∧ v₀ ≠ 0 ∧ R v₀ ≠ 0 ∧ b ≠ 0 ∧ r 0 ≠ r 1 := by
  refine ⟨fun t => t ^ 2 + t, 0, 1, LinearIsometryEquiv.refl ℝ ℝ, 3,
    ?_, by norm_num, by norm_num, by norm_num, ?_⟩
  · have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * (0 : ℝ)) 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ))
    have h2 : HasDerivAt (fun t : ℝ => t) (1 : ℝ) 0 := hasDerivAt_id 0
    have hsum : HasDerivAt (fun t : ℝ => t ^ 2 + t) (2 * (0 : ℝ) + 1) 0 := h1.add h2
    simpa using hsum
  · norm_num

/-! ## Zone 5: Guarded Axiom Inspection -/

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.coordinate_invariance_of_tangency' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms coordinate_invariance_of_tangency

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.coordinate_invariance_of_tangency_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms coordinate_invariance_of_tangency_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1
