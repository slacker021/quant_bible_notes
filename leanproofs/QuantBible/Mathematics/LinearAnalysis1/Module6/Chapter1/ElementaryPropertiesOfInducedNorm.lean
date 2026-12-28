import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 6, Chapter 1 - Inner Products and Norms
# Target: Lemma: Elementary Properties of the Induced Norm
# Markdown Proof: [[Proof of Elementary Properties of the Induced Norm]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 6A
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `𝕜 ∈ {ℝ, ℂ}` is modeled by `[RCLike 𝕜]`, and the arbitrary inner
  product space `V` is modeled by `[NormedAddCommGroup V] [InnerProductSpace 𝕜 V]`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes that the real part of the inner product of a vector with itself is
nonnegative in any inner product space over `ℝ` or `ℂ`.
-/
private lemma re_inner_self_nonneg
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (v : V) :
    0 ≤ RCLike.re (inner 𝕜 v v) := by
  exact inner_self_nonneg

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the three elementary properties of the induced norm
`‖v‖ = √(Re ⟨v, v⟩)` in an arbitrary inner product space `V` over `𝕜 ∈ {ℝ, ℂ}`:
nonnegativity (`0 ≤ ‖v‖`), definiteness (`‖v‖ = 0 ↔ v = 0`), and absolute
homogeneity (`‖λ • v‖ = ‖λ‖ * ‖v‖`).
-/
theorem elementary_properties_of_induced_norm
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (v : V)
    (lam : 𝕜) :
    0 ≤ Real.sqrt (RCLike.re (inner 𝕜 v v)) ∧
    (Real.sqrt (RCLike.re (inner 𝕜 v v)) = 0 ↔ v = 0) ∧
    Real.sqrt (RCLike.re (inner 𝕜 (lam • v) (lam • v))) =
      ‖lam‖ * Real.sqrt (RCLike.re (inner 𝕜 v v)) := by
  -- Domain guard: positivity of the inner product guarantees nonnegativity under `Real.sqrt`.
  have h_re_nonneg : 0 ≤ RCLike.re (inner 𝕜 v v) := re_inner_self_nonneg v
  -- Milestone 1: Nonnegativity follows directly from the range of the principal square root.
  have h_nonneg : 0 ≤ Real.sqrt (RCLike.re (inner 𝕜 v v)) := Real.sqrt_nonneg _
  -- Milestone 2: Definiteness reduces via the principal square root and inner-product definiteness.
  have h_def : Real.sqrt (RCLike.re (inner 𝕜 v v)) = 0 ↔ v = 0 := by
    rw [Real.sqrt_eq_zero h_re_nonneg, inner_self_eq_norm_sq (𝕜 := 𝕜) v,
      sq_eq_zero_iff, norm_eq_zero]
  -- Milestone 3: Absolute homogeneity follows by expanding `‖λ v‖² = λ λ̄ ‖v‖² = (|λ| ‖v‖)²`.
  have h_re_smul :
      RCLike.re (inner 𝕜 (lam • v) (lam • v)) = ‖lam‖ ^ 2 * RCLike.re (inner 𝕜 v v) := by
    calc
      RCLike.re (inner 𝕜 (lam • v) (lam • v))
          = RCLike.re (starRingEnd 𝕜 lam * (lam * inner 𝕜 v v)) := by
            rw [inner_smul_left, inner_smul_right]
      _ = RCLike.re ((starRingEnd 𝕜 lam * lam) * inner 𝕜 v v) := by
            rw [mul_assoc]
      _ = RCLike.re ((‖lam‖ ^ 2 : 𝕜) * inner 𝕜 v v) := by
            rw [RCLike.conj_mul]
      _ = ‖lam‖ ^ 2 * RCLike.re (inner 𝕜 v v) := by
            rw [← RCLike.ofReal_pow, RCLike.re_ofReal_mul]
  have h_hom :
      Real.sqrt (RCLike.re (inner 𝕜 (lam • v) (lam • v))) =
        ‖lam‖ * Real.sqrt (RCLike.re (inner 𝕜 v v)) := by
    calc
      Real.sqrt (RCLike.re (inner 𝕜 (lam • v) (lam • v)))
          = Real.sqrt (‖lam‖ ^ 2 * RCLike.re (inner 𝕜 v v)) := by
            rw [h_re_smul]
      _ = Real.sqrt (‖lam‖ ^ 2) * Real.sqrt (RCLike.re (inner 𝕜 v v)) := by
            rw [Real.sqrt_mul (sq_nonneg ‖lam‖)]
      _ = ‖lam‖ * Real.sqrt (RCLike.re (inner 𝕜 v v)) := by
            rw [Real.sqrt_sq (norm_nonneg lam)]
  exact ⟨h_nonneg, h_def, h_hom⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `elementary_properties_of_induced_norm` are
jointly satisfied by the explicit non-degenerate complex witness `V = ℂ`,
`v = 3 + 4i`, and `λ = 2i`, where `‖v‖ = 5` and `‖λ v‖ = 10 = |2i| * 5`.
-/
lemma elementary_properties_of_induced_norm_witness :
    ∃ (v lam : ℂ),
      v ≠ 0 ∧
      lam ≠ 0 ∧
      Real.sqrt (RCLike.re (inner ℂ v v)) = 5 ∧
      Real.sqrt (RCLike.re (inner ℂ (lam • v) (lam • v))) = 10 ∧
      Real.sqrt (RCLike.re (inner ℂ (lam • v) (lam • v))) =
        ‖lam‖ * Real.sqrt (RCLike.re (inner ℂ v v)) := by
  refine ⟨⟨3, 4⟩, ⟨0, 2⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h_re : (⟨3, 4⟩ : ℂ).re = (0 : ℂ).re := congrArg Complex.re h
    norm_num at h_re
  · intro h
    have h_im : (⟨0, 2⟩ : ℂ).im = (0 : ℂ).im := congrArg Complex.im h
    norm_num at h_im
  · rw [inner_self_eq_norm_sq (𝕜 := ℂ), Real.sqrt_sq (norm_nonneg _), Complex.norm_def]
    norm_num [Complex.normSq_apply]
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [inner_self_eq_norm_sq (𝕜 := ℂ), Real.sqrt_sq (norm_nonneg _), norm_smul,
      Complex.norm_def, Complex.norm_def]
    norm_num [Complex.normSq_apply]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, show (25 : ℝ) = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num
  · exact (elementary_properties_of_induced_norm (𝕜 := ℂ) (V := ℂ) ⟨3, 4⟩ ⟨0, 2⟩).2.2

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.elementary_properties_of_induced_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms elementary_properties_of_induced_norm

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.elementary_properties_of_induced_norm_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms elementary_properties_of_induced_norm_witness

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1
