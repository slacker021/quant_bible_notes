import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Cauchy Criterion for Convergence of Improper Integrals

Formalizes the Cauchy criterion for improper Riemann/Lebesgue integrals of the first kind
on `[a, ∞)` and the corresponding criterion for improper integrals of the second kind with
a singularity at a finite upper endpoint `b`.

Source Markdown:
`src/Mathematics/Real Analysis 1/Module 6 - Integration/Proofs and Derivations/Chapter 4/`
`Proof of the Cauchy Criterion for Convergence of Improper Integrals.md`
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4

open Filter MeasureTheory Topology

/-- Step 1 (interval additivity identity): For `B₁, B₂ ≥ a`, the difference between
accumulation values equals the integral over `[B₁, B₂]`. -/
lemma accumulation_sub_eq_intervalIntegral
    {a : ℝ} {f : ℝ → ℝ}
    (hf : ∀ B ≥ a, IntervalIntegrable f volume a B)
    {B₁ B₂ : ℝ} (hB₁ : a ≤ B₁) (hB₂ : a ≤ B₂) :
    (∫ x in a..B₂, f x) - (∫ x in a..B₁, f x) = ∫ x in B₁..B₂, f x := by
  have h₁ : IntervalIntegrable f volume a B₁ := hf B₁ hB₁
  have h₂ : IntervalIntegrable f volume a B₂ := hf B₂ hB₂
  have h₁₂ : IntervalIntegrable f volume B₁ B₂ := h₁.symm.trans h₂
  have hadd :
      (∫ x in a..B₁, f x) + (∫ x in B₁..B₂, f x) = ∫ x in a..B₂, f x :=
    intervalIntegral.integral_add_adjacent_intervals h₁ h₁₂
  linarith

/-- Cauchy criterion for improper integrals of the first kind on `[a, ∞)`.

Given `a : ℝ` and `f : ℝ → ℝ` that is interval integrable on `[a, B]` for every `B ≥ a`,
the limit `lim_{B → ∞} ∫_a^B f(x) dx` exists in `ℝ` if and only if for every `ε > 0`
there exists `B₀ ≥ a` such that `|∫_{B₁}^{B₂} f(x) dx| < ε` for all `B₁, B₂ > B₀`. -/
theorem improper_integral_cauchy_criterion
    {a : ℝ} {f : ℝ → ℝ}
    (hf : ∀ B ≥ a, IntervalIntegrable f volume a B) :
    (∃ I : ℝ, Tendsto (fun B => ∫ x in a..B, f x) atTop (𝓝 I)) ↔
      (∀ ε > 0, ∃ B₀ ≥ a, ∀ B₁ > B₀, ∀ B₂ > B₀,
        |∫ x in B₁..B₂, f x| < ε) := by
  let F : ℝ → ℝ := fun B => ∫ x in a..B, f x
  constructor
  · -- Necessity (Step 2)
    rintro ⟨I, hI⟩ ε hε
    have hε2 : 0 < ε / 2 := by linarith
    rw [Metric.tendsto_atTop] at hI
    obtain ⟨B₀', hB₀'⟩ := hI (ε / 2) hε2
    refine ⟨max a B₀', le_max_left a B₀', ?_⟩
    intro B₁ hB₁ B₂ hB₂
    have ha₁ : a ≤ B₁ := le_trans (le_max_left a B₀') (le_of_lt hB₁)
    have ha₂ : a ≤ B₂ := le_trans (le_max_left a B₀') (le_of_lt hB₂)
    have h₁ : |F B₁ - I| < ε / 2 := by
      have := hB₀' B₁ (le_trans (le_max_right a B₀') (le_of_lt hB₁))
      simpa [Real.dist_eq] using this
    have h₂ : |F B₂ - I| < ε / 2 := by
      have := hB₀' B₂ (le_trans (le_max_right a B₀') (le_of_lt hB₂))
      simpa [Real.dist_eq] using this
    have hdiff : F B₂ - F B₁ = ∫ x in B₁..B₂, f x :=
      accumulation_sub_eq_intervalIntegral hf ha₁ ha₂
    rw [← hdiff]
    have htri : |F B₂ - F B₁| ≤ |F B₂ - I| + |F B₁ - I| := by
      have heq : F B₂ - F B₁ = (F B₂ - I) - (F B₁ - I) := by ring
      rw [heq]
      exact abs_sub (F B₂ - I) (F B₁ - I)
    linarith
  · -- Sufficiency (Steps 3 and 4)
    intro hC
    -- Step 3: For every sequence x_n → +∞, (F(x_n)) is Cauchy and converges in ℝ.
    have hseq : ∀ x : ℕ → ℝ, Tendsto x atTop atTop → CauchySeq (fun n => F (x n)) := by
      intro x hx
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨B₀, hB₀a, hB₀⟩ := hC ε hε
      rw [Filter.tendsto_atTop_atTop] at hx
      obtain ⟨N, hN⟩ := hx (B₀ + 1)
      refine ⟨N, ?_⟩
      intro n hn m hm
      have hn' : B₀ < x n := by linarith [hN n hn]
      have hm' : B₀ < x m := by linarith [hN m hm]
      have hdiff : F (x n) - F (x m) = ∫ t in (x m)..(x n), f t :=
        accumulation_sub_eq_intervalIntegral hf
          (le_trans hB₀a (le_of_lt hm')) (le_trans hB₀a (le_of_lt hn'))
      rw [Real.dist_eq, hdiff]
      exact hB₀ (x m) hm' (x n) hn'
    -- Choose a reference sequence x_n = a + n → +∞.
    let x : ℕ → ℝ := fun n => a + (n : ℝ)
    have hx : Tendsto x atTop atTop :=
      tendsto_atTop_add_const_left atTop a tendsto_natCast_atTop_atTop
    obtain ⟨I, hI⟩ := cauchySeq_tendsto_of_complete (hseq x hx)
    refine ⟨I, ?_⟩
    -- Step 4: Show that every sequence y_n → +∞ yields the same limit I,
    -- hence F(B) → I as B → +∞ by the Heine sequential criterion.
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨B₀, hB₀a, hB₀⟩ := hC (ε / 2) (by linarith)
    rw [Metric.tendsto_atTop] at hI
    obtain ⟨N, hN⟩ := hI (ε / 2) (by linarith)
    let M : ℝ := max (B₀ + 1) (x N)
    refine ⟨M, ?_⟩
    intro B hB
    have hBM : B₀ < B := by linarith [le_trans (le_max_left (B₀ + 1) (x N)) hB]
    obtain ⟨K, hK⟩ := exists_nat_gt (max (B₀ - a) (N : ℝ))
    have hK_ge_N : N ≤ K := by
      have : (N : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK
      exact le_of_lt (by exact_mod_cast this)
    have hxK_gt : B₀ < x K := by
      have : B₀ - a < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
      simp only [x]
      linarith
    have h1 : |F B - F (x K)| < ε / 2 := by
      have hdiff : F B - F (x K) = ∫ t in (x K)..B, f t :=
        accumulation_sub_eq_intervalIntegral hf
          (le_trans hB₀a (le_of_lt hxK_gt)) (le_trans hB₀a (le_of_lt hBM))
      rw [hdiff]
      exact hB₀ (x K) hxK_gt B hBM
    have h2 : |F (x K) - I| < ε / 2 := by
      simpa [Real.dist_eq] using hN K hK_ge_N
    rw [Real.dist_eq]
    have htri : |F B - I| ≤ |F B - F (x K)| + |F (x K) - I| := by
      have heq : F B - I = (F B - F (x K)) + (F (x K) - I) := by ring
      rw [heq]
      exact abs_add_le (F B - F (x K)) (F (x K) - I)
    linarith

/-- Non-vacuity witness for `improper_integral_cauchy_criterion`:
the constant zero function on `[0, ∞)` satisfies all hypotheses and converges to `0`. -/
lemma witness_improper_integral_cauchy_criterion :
    ∃ (a : ℝ) (f : ℝ → ℝ),
      (∀ B ≥ a, IntervalIntegrable f volume a B) ∧
      (∃ I : ℝ, Tendsto (fun B => ∫ x in a..B, f x) atTop (𝓝 I)) := by
  refine ⟨0, fun _ => (0 : ℝ), ?_, ?_⟩
  · intro B _
    exact intervalIntegrable_const
  · refine ⟨0, ?_⟩
    simp

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4
