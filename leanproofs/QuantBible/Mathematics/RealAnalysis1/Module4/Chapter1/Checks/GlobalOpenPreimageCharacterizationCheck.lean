import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.GlobalOpenPreimageCharacterization
import Aesop

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.GlobalOpenPreimageCharacterization
# Markdown Proof: [[Proof of the Global Open Preimage Characterization]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the `IsOpen G` premise and exhibits a continuous function on `ℝ` with a non-open
-- target set `G = {0}` whose preimage cannot be written as `Ω ∩ E` for any open set `Ω`.
/--
Demonstrates that removing the openness assumption on the codomain set `G` invalidates
the open-preimage conclusion even for the continuous identity function on `ℝ`.
-/
lemma global_open_preimage_characterization_sensitivity_counterexample :
    ∃ (E : Set ℝ) (f : ℝ → ℝ) (G : Set ℝ),
      (∀ a ∈ E, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε) ∧
      ¬ IsOpen G ∧
      ¬ (∃ Ω : Set ℝ, IsOpen Ω ∧ E ∩ f ⁻¹' G = Ω ∩ E) := by
  refine ⟨Set.univ, id, {0}, ?_, ?_, ?_⟩
  · intro a _ ε hε_pos
    exact ⟨ε, hε_pos, fun _ _ h_dist => h_dist⟩
  · intro h_open
    obtain ⟨δ, hδ_pos, h_sub⟩ := Metric.isOpen_iff.mp h_open 0 (Set.mem_singleton 0)
    have h_half_mem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
    have h_eq : δ / 2 = 0 := Set.mem_singleton_iff.mp (h_sub h_half_mem)
    linarith
  · rintro ⟨Ω, hΩ_open, h_eq⟩
    have h_Ω_eq : Ω = {0} := by
      ext x
      have hx := Set.ext_iff.mp h_eq x
      simpa using hx.symm
    rw [h_Ω_eq] at hΩ_open
    obtain ⟨δ, hδ_pos, h_sub⟩ := Metric.isOpen_iff.mp hΩ_open 0 (Set.mem_singleton 0)
    have h_half_mem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
    have h_eq_zero : δ / 2 = 0 := Set.mem_singleton_iff.mp (h_sub h_half_mem)
    linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example (E : Set ℝ) (f : ℝ → ℝ) : True := by
  have _ := (E, f)
  fail_if_success
    (have _ :
      ¬ ((∀ a ∈ E, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
            ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε) ↔
          (∀ G : Set ℝ, IsOpen G → ∃ Ω : Set ℝ, IsOpen Ω ∧ E ∩ f ⁻¹' G = Ω ∩ E)) := by
      aesop)
  fail_if_success
    (have _ :
      ¬ ((∀ a ∈ E, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
            ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε) ↔
          (∀ G : Set ℝ, IsOpen G → ∃ Ω : Set ℝ, IsOpen Ω ∧ E ∩ f ⁻¹' G = Ω ∩ E)) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks.global_open_preimage_characterization_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms global_open_preimage_characterization_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks
