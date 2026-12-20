import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.TaylorIntermediateFractionLimit

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.TaylorIntermediateFractionLimit
# Markdown Proof: [[Proof of the Asymptotic Limit of the Taylor Intermediate Fraction]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

open scoped Topology
open Filter

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the non-vanishing premise `iteratedDeriv (n + 2) f x₀ ≠ 0`:
-- for `f x = 0`, `n = 0`, `x₀ = 0`, `δ = 1`, the constant function `θ x = 1 / 4` satisfies
-- the Lagrange remainder identity on `(-1, 1) \ {0}`, yet `θ x → 1 / 4 ≠ 1 / 2`.
/--
Demonstrates that dropping `iteratedDeriv (n + 2) f x₀ ≠ 0` allows the conclusion of
`taylor_intermediate_fraction_limit` to fail.
-/
lemma taylor_intermediate_fraction_limit_sensitivity_counterexample :
    ∃ (f : ℝ → ℝ) (n : ℕ) (x₀ δ : ℝ) (θ : ℝ → ℝ),
      0 < δ ∧
      ContDiffOn ℝ (n + 2 : ℕ) f (Set.Ioo (x₀ - δ) (x₀ + δ)) ∧
      (∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀}, θ x ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀},
        f x - taylorPoly f n x₀ x =
          (iteratedDeriv (n + 1) f (x₀ + θ x * (x - x₀)) / (Nat.factorial (n + 1) : ℝ)) *
            (x - x₀) ^ (n + 1)) ∧
      ¬ Tendsto θ (nhdsWithin x₀ {x₀}ᶜ) (nhds (1 / ((n : ℝ) + 2))) := by
  refine ⟨fun _ => 0, 0, 0, 1, fun _ => (1 : ℝ) / 4, by norm_num, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.contDiffOn
  · intro x _
    norm_num
  · intro x _
    simp [taylorPoly, iteratedDeriv_zero, iteratedDeriv_one]
  · intro h
    have hconst : Tendsto (fun _ : ℝ => (1 : ℝ) / 4) (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
        (nhds ((1 : ℝ) / 4)) := tendsto_const_nhds
    have heq : (1 : ℝ) / 4 = 1 / ((0 : ℝ) + 2) :=
      tendsto_nhds_unique hconst h
    norm_num at heq

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (f : ℝ → ℝ)
    (n : ℕ)
    (x₀ δ : ℝ)
    (hδ : 0 < δ)
    (hcd : ContDiffOn ℝ (n + 2 : ℕ) f (Set.Ioo (x₀ - δ) (x₀ + δ)))
    (h_ne : iteratedDeriv (n + 2) f x₀ ≠ 0)
    (θ : ℝ → ℝ)
    (hθ_mem : ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀}, θ x ∈ Set.Ioo (0 : ℝ) 1)
    (hθ_eq : ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀},
      f x - taylorPoly f n x₀ x =
        (iteratedDeriv (n + 1) f (x₀ + θ x * (x - x₀)) / (Nat.factorial (n + 1) : ℝ)) *
          (x - x₀) ^ (n + 1)) : True := by
  have _ : 0 < δ ∧
      ContDiffOn ℝ (n + 2 : ℕ) f (Set.Ioo (x₀ - δ) (x₀ + δ)) ∧
      iteratedDeriv (n + 2) f x₀ ≠ 0 ∧
      (∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀}, θ x ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀},
        f x - taylorPoly f n x₀ x =
          (iteratedDeriv (n + 1) f (x₀ + θ x * (x - x₀)) / (Nat.factorial (n + 1) : ℝ)) *
            (x - x₀) ^ (n + 1)) :=
    ⟨hδ, hcd, h_ne, hθ_mem, hθ_eq⟩
  fail_if_success
    (have _ : ¬ Tendsto θ (nhdsWithin x₀ {x₀}ᶜ) (nhds (1 / ((n : ℝ) + 2))) := by
      aesop)
  fail_if_success
    (have _ : ¬ Tendsto θ (nhdsWithin x₀ {x₀}ᶜ) (nhds (1 / ((n : ℝ) + 2))) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks.taylor_intermediate_fraction_limit_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms taylor_intermediate_fraction_limit_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks
