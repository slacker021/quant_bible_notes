import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.ContinuityOfInverseFunction
import Aesop

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.ContinuityOfInverseFunction
# Markdown Proof: [[Proof of the Continuity of the Inverse Function]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops `Set.OrdConnected I` and takes `E = [0, 1) ∪ [2, 3]` with
-- `f(x) = x` for `x < 1` and `f(x) = x - 1` for `x ≥ 1`.
-- Then `f` is continuous and strictly increasing on `E`, yet any left inverse `g` on `f '' E`
-- satisfies `g(1) = 2` while `g(x) = x` for all `x ∈ [0, 1)`, so `g` jumps at `1` and cannot be
-- continuous on `f '' E`.
/--
Demonstrates that removing the interval hypothesis `Set.OrdConnected I` allows a continuous,
strictly increasing function whose inverse is discontinuous.
-/
lemma continuity_of_inverse_function_sensitivity_counterexample :
    ∃ (E : Set ℝ) (f : ℝ → ℝ),
      ¬ Set.OrdConnected E ∧
      ContinuousOn f E ∧
      StrictMonoOn f E ∧
      ∀ g : ℝ → ℝ, (∀ x ∈ E, g (f x) = x) → ¬ ContinuousOn g (f '' E) := by
  classical
  let E : Set ℝ := Set.Ico 0 1 ∪ Set.Icc 2 3
  let f : ℝ → ℝ := fun x => if x < 1 then x else x - 1
  have h_not_ord : ¬ Set.OrdConnected E := by
    intro h_ord
    have h0 : (0 : ℝ) ∈ E := Or.inl ⟨by norm_num, by norm_num⟩
    have h2 : (2 : ℝ) ∈ E := Or.inr ⟨by norm_num, by norm_num⟩
    have h1 : (1 : ℝ) ∈ E := h_ord.out h0 h2 ⟨by norm_num, by norm_num⟩
    rcases h1 with h_left | h_right
    · linarith [h_left.2]
    · linarith [h_right.1]
  have h_cont : ContinuousOn f E := by
    intro x hx
    rcases hx with hx_left | hx_right
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨min ε (1 - x), lt_min hε (by linarith [hx_left.2]), fun z _ hdist => ?_⟩
      rw [Real.dist_eq, abs_lt] at hdist
      have hz_lt : z < 1 := by linarith [min_le_right ε (1 - x)]
      have hfz : f z = z := ite_eq_left hz_lt
      have hfx : f x = x := ite_eq_left hx_left.2
      rw [hfz, hfx, Real.dist_eq, abs_lt]
      exact ⟨by linarith [min_le_left ε (1 - x)], by linarith [min_le_left ε (1 - x)]⟩
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨min ε 1, lt_min hε (by norm_num), fun z _ hdist => ?_⟩
      rw [Real.dist_eq, abs_lt] at hdist
      have hz_not_lt : ¬ (z < 1) := by linarith [hx_right.1, min_le_right ε 1]
      have hx_not_lt : ¬ (x < 1) := by linarith [hx_right.1]
      have hfz : f z = z - 1 := ite_eq_right hz_not_lt
      have hfx : f x = x - 1 := ite_eq_right hx_not_lt
      rw [hfz, hfx, Real.dist_eq, abs_lt]
      exact ⟨by linarith [min_le_left ε 1], by linarith [min_le_left ε 1]⟩
  have h_mono : StrictMonoOn f E := by
    intro x hx y hy hxy
    dsimp only [f]
    split_ifs with hx_lt hy_lt hy_lt
    · exact hxy
    · rcases hy with hy_l | hy_r
      · exact (hy_lt hy_l.2).elim
      · linarith [hx_lt, hy_r.1]
    · rcases hx with hx_l | hx_r
      · exact (hx_lt hx_l.2).elim
      · linarith [hy_lt, hx_r.1]
    · linarith
  refine ⟨E, f, h_not_ord, h_cont, h_mono, ?_⟩
  intro g h_inv h_g_cont
  have h2_mem : (2 : ℝ) ∈ E := Or.inr ⟨by norm_num, by norm_num⟩
  have hf2 : f 2 = 1 := by dsimp only [f]; norm_num
  have h1_img : (1 : ℝ) ∈ f '' E := ⟨2, h2_mem, hf2⟩
  have hg1 : g 1 = 2 := by
    rw [← hf2]
    exact h_inv 2 h2_mem
  have h_at : ContinuousWithinAt g (f '' E) 1 := h_g_cont 1 h1_img
  rw [Metric.continuousWithinAt_iff] at h_at
  obtain ⟨δ, hδ, h_ball⟩ := h_at (1 / 2) (by norm_num)
  let x : ℝ := max (1 / 2) (1 - δ / 2)
  have hx_lt_one : x < 1 := max_lt (by norm_num) (by linarith)
  have hx_ge_half : (1 / 2 : ℝ) ≤ x := le_max_left _ _
  have hx_mem : x ∈ E := Or.inl ⟨by linarith, hx_lt_one⟩
  have hfx : f x = x := ite_eq_left hx_lt_one
  have hx_img : x ∈ f '' E := ⟨x, hx_mem, hfx⟩
  have hgx : g x = x := by
    calc g x = g (f x) := by rw [hfx]
    _ = x := h_inv x hx_mem
  have hdist : dist x 1 < δ := by
    rw [Real.dist_eq, abs_lt]
    have h_ge : 1 - δ / 2 ≤ x := le_max_right _ _
    exact ⟨by linarith, by linarith⟩
  have hgdist : dist (g x) (g 1) < 1 / 2 := h_ball hx_img hdist
  rw [hgx, hg1, Real.dist_eq, abs_lt] at hgdist
  linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (I : Set ℝ)
    (h_interval : Set.OrdConnected I)
    (f : ℝ → ℝ)
    (h_cont : ContinuousOn f I)
    (h_mono : StrictMonoOn f I ∨ StrictAntiOn f I) : True := by
  have _ := And.intro h_interval (And.intro h_cont h_mono)
  fail_if_success
    (have _ : ¬ (let J := f '' I;
      ∃ g : ℝ → ℝ,
        (∀ x ∈ I, g (f x) = x) ∧
        (∀ y ∈ J, f (g y) = y) ∧
        (∀ y ∈ J, g y ∈ I) ∧
        ((StrictMonoOn f I → StrictMonoOn g J) ∧ (StrictAntiOn f I → StrictAntiOn g J)) ∧
        ContinuousOn g J) := by aesop)
  fail_if_success
    (have _ : ¬ (let J := f '' I;
      ∃ g : ℝ → ℝ,
        (∀ x ∈ I, g (f x) = x) ∧
        (∀ y ∈ J, f (g y) = y) ∧
        (∀ y ∈ J, g y ∈ I) ∧
        ((StrictMonoOn f I → StrictMonoOn g J) ∧ (StrictAntiOn f I → StrictAntiOn g J)) ∧
        ContinuousOn g J) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks.continuity_of_inverse_function_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuity_of_inverse_function_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks
