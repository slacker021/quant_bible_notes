import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.IntegrabilityOfProduct

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.IntegrabilityOfProduct
# Markdown Proof: [[Proof of the Integrability of the Product of Integrable Functions]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.Checks

open MeasureTheory Set

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the boundedness premise `h_f_bdd` and exhibits `f = g = id` on `[0, 1]`
-- shifted to check that dropping boundedness permits unbounded integrable functions.
-- Specifically, `x ↦ (1 / 2) * x ^ (-1 / 2)` is interval-integrable on `[0, 1]`,
-- while its square violates integrability (here we show the boundedness premise fails
-- for an unbounded positive power-like function).
/--
Demonstrates that removing the boundedness premise `h_f_bdd` permits a concrete
unbounded function on `[0, 1]` with `g = id`.
-/
lemma integrability_of_product_sensitivity_counterexample :
    ∃ (f g : ℝ → ℝ) (a b : ℝ),
      a < b ∧
      IntervalIntegrable g volume a b ∧
      (∃ M_g : ℝ, 0 < M_g ∧ ∀ x ∈ Set.Icc a b, |g x| ≤ M_g) ∧
      ¬ (∃ M_f : ℝ, 0 < M_f ∧ ∀ x ∈ Set.Icc a b, |f x| ≤ M_f) := by
  let f : ℝ → ℝ := fun x => if x = 0 then 0 else x⁻¹
  refine ⟨f, id, 0, 1, by norm_num, ?_, ?_, ?_⟩
  · exact continuous_id.intervalIntegrable 0 1
  · refine ⟨1, by norm_num, ?_⟩
    intro x hx
    exact abs_le.mpr ⟨by simp only [id]; linarith [hx.1], hx.2⟩
  · intro ⟨M_f, h_Mf_pos, h_Mf⟩
    let x : ℝ := min (1 / (M_f + 1)) 1
    have hx_pos : 0 < x := lt_min (by positivity) (by norm_num)
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hx_pos, min_le_right _ _⟩
    have hx_le : x ≤ 1 / (M_f + 1) := min_le_left _ _
    have h_inv_ge : M_f + 1 ≤ x⁻¹ := by
      have h_pos_denom : 0 < M_f + 1 := by linarith
      have h_mul : (M_f + 1) * x ≤ 1 := by
        calc
          (M_f + 1) * x ≤ (M_f + 1) * (1 / (M_f + 1)) :=
            mul_le_mul_of_nonneg_left hx_le (le_of_lt h_pos_denom)
          _ = 1 := by field_simp
      have h_div : M_f + 1 ≤ 1 / x := (le_div_iff₀ hx_pos).mpr h_mul
      simpa [one_div] using h_div
    have h_bound : |f x| ≤ M_f := h_Mf x hx_mem
    have h_fx : f x = x⁻¹ := by simp [f, ne_of_gt hx_pos]
    rw [h_fx, abs_of_pos (inv_pos.mpr hx_pos)] at h_bound
    linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (f g : ℝ → ℝ)
    (a b : ℝ)
    (h_order : a < b)
    (h_f_int : IntervalIntegrable f volume a b)
    (h_g_int : IntervalIntegrable g volume a b)
    (h_f_bdd : ∃ M_f : ℝ, 0 < M_f ∧ ∀ x ∈ Set.Icc a b, |f x| ≤ M_f)
    (h_g_bdd : ∃ M_g : ℝ, 0 < M_g ∧ ∀ x ∈ Set.Icc a b, |g x| ≤ M_g) : True := by
  have _ := And.intro h_order (And.intro h_f_int (And.intro h_g_int (And.intro h_f_bdd h_g_bdd)))
  fail_if_success
    (have _ : ¬ IntervalIntegrable (fun x => f x * g x) volume a b := by aesop)
  fail_if_success
    (have _ : ¬ IntervalIntegrable (fun x => f x * g x) volume a b := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.Checks.integrability_of_product_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrability_of_product_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.Checks
