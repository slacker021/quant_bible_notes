-- Zone 1: Targeted Imports
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 4
# Target: Theorem: Monotonicity Criterion for Non-Negative Improper Integrals
# Markdown Proof: [[Proof of the Monotonicity Criterion for Non-Negative Improper Integrals]]
# Primary Source: Tao, *Analysis I*, 4th ed., 2022, Chapter 11, ISBN 978-981-19-7261-4
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 using Mathlib's
  `intervalIntegral` against Lebesgue measure `MeasureTheory.volume`. Additional Lean-only technical
  typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4

open Filter MeasureTheory Topology

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the monotonicity criterion for improper integrals of non-negative functions on
`[a, ∞)`:
1. The accumulation function `F(B) = ∫ x in a..B, f x` is monotonically non-decreasing on `[a, ∞)`.
2. The improper integral converges to a finite real limit if and only if the image set
   `S = {F(B) : B ≥ a}` is bounded from above.
3. If `S` is bounded from above, then `F(B) → sSup S` as `B → ∞`.
4. If `S` is not bounded from above, then `F(B) → +∞` as `B → ∞`.
-/
theorem monotonicity_criterion_nonneg_improper_integral
    (a : ℝ)
    (f : ℝ → ℝ)
    (h_nonneg : ∀ x, a ≤ x → 0 ≤ f x)
    (h_int : ∀ B, a ≤ B → IntervalIntegrable f volume a B) :
    let F : ℝ → ℝ := fun B => ∫ x in a..B, f x
    let S : Set ℝ := F '' Set.Ici a
    MonotoneOn F (Set.Ici a) ∧
    ((∃ I : ℝ, Tendsto F atTop (𝓝 I)) ↔ BddAbove S) ∧
    (BddAbove S → Tendsto F atTop (𝓝 (sSup S))) ∧
    (¬ BddAbove S → Tendsto F atTop atTop) := by
  intro F S
  -- Step 1: Monotonicity of the accumulation function on `[a, ∞)`.
  have h_mono : MonotoneOn F (Set.Ici a) := by
    intro B₁ hB₁ B₂ hB₂ h12
    have h_int_aB₁ : IntervalIntegrable f volume a B₁ := h_int B₁ hB₁
    have h_int_aB₂ : IntervalIntegrable f volume a B₂ := h_int B₂ hB₂
    have h_int_B₁B₂ : IntervalIntegrable f volume B₁ B₂ :=
      (h_int_aB₁.symm).trans h_int_aB₂
    have h_add : F B₁ + ∫ x in B₁..B₂, f x = F B₂ :=
      intervalIntegral.integral_add_adjacent_intervals h_int_aB₁ h_int_B₁B₂
    have h_pos_seg : 0 ≤ ∫ x in B₁..B₂, f x :=
      intervalIntegral.integral_nonneg h12 (fun x hx => h_nonneg x (le_trans hB₁ hx.1))
    linarith
  -- Step 3 helper: Boundedness from above implies convergence to `sSup S`.
  have h_bdd_imp_tendsto : BddAbove S → Tendsto F atTop (𝓝 (sSup S)) := by
    intro h_bdd
    have h_nonempty : S.Nonempty := ⟨F a, ⟨a, Set.mem_Ici.mpr le_rfl, rfl⟩⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h_lt : sSup S - ε < sSup S := by linarith
    obtain ⟨y, hyS, hy_gt⟩ := exists_lt_of_lt_csSup h_nonempty h_lt
    obtain ⟨B₀, hB₀, rfl⟩ := hyS
    refine ⟨B₀, ?_⟩
    intro B hB
    have hBa : a ≤ B := le_trans hB₀ hB
    have h_lower : sSup S - ε < F B := lt_of_lt_of_le hy_gt (h_mono hB₀ hBa hB)
    have h_upper : F B ≤ sSup S := le_csSup h_bdd ⟨B, hBa, rfl⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  -- Step 2: Convergence implies boundedness from above.
  have h_tendsto_imp_bdd : (∃ I : ℝ, Tendsto F atTop (𝓝 I)) → BddAbove S := by
    rintro ⟨I, hI⟩
    rw [Metric.tendsto_atTop] at hI
    obtain ⟨N, hN⟩ := hI 1 (by norm_num)
    let B₀ : ℝ := max a N
    have hB₀a : a ≤ B₀ := le_max_left a N
    have hB₀N : N ≤ B₀ := le_max_right a N
    refine ⟨I + 1, ?_⟩
    rintro y ⟨B, hBa, rfl⟩
    by_cases h_le : B ≤ B₀
    · have h_step1 : F B ≤ F B₀ := h_mono hBa hB₀a h_le
      have h_dist : |F B₀ - I| < 1 := by
        simpa [Real.dist_eq] using hN B₀ hB₀N
      have h_step2 : F B₀ < I + 1 := by linarith [(abs_lt.mp h_dist).2]
      linarith
    · push Not at h_le
      have h_dist : |F B - I| < 1 := by
        simpa [Real.dist_eq] using hN B (le_trans hB₀N (le_of_lt h_le))
      have h_step2 : F B < I + 1 := by linarith [(abs_lt.mp h_dist).2]
      linarith
  -- Step 4: Unboundedness from above implies divergence to `+∞`.
  have h_unbdd_imp_atTop : ¬ BddAbove S → Tendsto F atTop atTop := by
    intro h_unbdd
    rw [Filter.tendsto_atTop_atTop]
    intro E
    rw [not_bddAbove_iff] at h_unbdd
    obtain ⟨y, hyS, hy_gt⟩ := h_unbdd E
    obtain ⟨B₀, hB₀, rfl⟩ := hyS
    refine ⟨B₀, ?_⟩
    intro B hB
    have hBa : a ≤ B := le_trans hB₀ hB
    exact le_trans (le_of_lt hy_gt) (h_mono hB₀ hBa hB)
  refine ⟨h_mono, ⟨h_tendsto_imp_bdd, fun h_bdd => ⟨sSup S, h_bdd_imp_tendsto h_bdd⟩⟩,
    h_bdd_imp_tendsto, h_unbdd_imp_atTop⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `monotonicity_criterion_nonneg_improper_integral` are jointly
satisfiable by the non-constant non-negative function `f(x) = 1` on `[0, ∞)`, whose accumulation
function `F(B) = B` is strictly increasing.
-/
lemma monotonicity_criterion_nonneg_improper_integral_witness :
    ∃ (a : ℝ) (f : ℝ → ℝ),
      (∀ x, a ≤ x → 0 ≤ f x) ∧
      (∀ B, a ≤ B → IntervalIntegrable f volume a B) ∧
      (Set.Ici a).Nonempty ∧
      (∃ B₁ ∈ Set.Ici a, ∃ B₂ ∈ Set.Ici a,
        (∫ x in a..B₁, f x) ≠ (∫ x in a..B₂, f x)) := by
  refine ⟨0, fun _ => 1, ?_, ?_, ?_, ?_⟩
  · intro _ _
    norm_num
  · intro B _
    exact intervalIntegrable_const
  · exact ⟨0, Set.mem_Ici.mpr le_rfl⟩
  · refine ⟨0, Set.mem_Ici.mpr le_rfl, 1, by norm_num, ?_⟩
    simp

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.monotonicity_criterion_nonneg_improper_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monotonicity_criterion_nonneg_improper_integral

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.monotonicity_criterion_nonneg_improper_integral_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monotonicity_criterion_nonneg_improper_integral_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4
