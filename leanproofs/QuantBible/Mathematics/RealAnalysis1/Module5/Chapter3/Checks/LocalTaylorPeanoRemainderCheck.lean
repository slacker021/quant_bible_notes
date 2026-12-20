import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.LocalTaylorPeanoRemainder

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.LocalTaylorPeanoRemainder
# Markdown Proof: [[Proof of the Local Taylor Formula with Peano Remainder]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

open Filter Topology

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops differentiability at `x₀ = 0` for `n = 1` on `(-1, 1)` using `f x = |x|`:
-- `deriv f 0 = 0`, so `taylorPoly f 1 0 x = 0`, and `(|x| - 0) / x` does not tend to `0`
-- as `x → 0` (`x ≠ 0`) because its norm is identically `1`.
/--
Demonstrates that dropping the differentiability premise at `x₀` allows the conclusion of
`local_taylor_peano_remainder` to fail for `n = 1` on `(-1, 1)` with `f x = |x|`.
-/
lemma local_taylor_peano_remainder_sensitivity_counterexample :
    ∃ (n : ℕ) (f : ℝ → ℝ) (a b x₀ : ℝ),
      1 ≤ n ∧
      x₀ ∈ Set.Ioo a b ∧
      ¬ Tendsto
          (fun x => (f x - taylorPoly f n x₀ x) / (x - x₀) ^ n)
          (nhdsWithin x₀ {x₀}ᶜ)
          (nhds 0) := by
  refine ⟨1, fun x => |x|, -1, 1, 0, by omega, by norm_num, ?_⟩
  intro h_tend
  have h_ev := Metric.tendsto_nhds.mp h_tend (1 / 2 : ℝ) (by norm_num)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev
  obtain ⟨δ, hδ_pos, hδ⟩ := h_ev
  let x : ℝ := δ / 2
  have hx_ne : x ≠ 0 := by positivity
  have hx_dist : dist x 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < x)]
    dsimp [x]
    linarith
  have h_lt := hδ hx_dist (Set.mem_compl_singleton_iff.mpr hx_ne)
  have h_deriv_zero : deriv (fun t : ℝ => |t|) 0 = 0 :=
    deriv_zero_of_not_differentiableAt (fun hd => by
      have h1 : HasDerivWithinAt (fun t : ℝ => |t|) 1 (Set.Ici 0) 0 :=
        (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr (fun t ht => abs_of_nonneg ht) (by simp)
      have h2 : HasDerivWithinAt (fun t : ℝ => |t|) (-1) (Set.Iic 0) 0 :=
        (hasDerivAt_id (0 : ℝ)).neg.hasDerivWithinAt.congr (fun t ht => abs_of_nonpos ht) (by simp)
      have e1 : deriv (fun t : ℝ => |t|) 0 = 1 :=
        h1.derivWithin (uniqueDiffWithinAt_Ici 0) ▸ (hd.hasDerivAt.hasDerivWithinAt.derivWithin
          (uniqueDiffWithinAt_Ici 0)).symm ▸ rfl
      have e2 : deriv (fun t : ℝ => |t|) 0 = -1 :=
        h2.derivWithin (uniqueDiffWithinAt_Iic 0) ▸ (hd.hasDerivAt.hasDerivWithinAt.derivWithin
          (uniqueDiffWithinAt_Iic 0)).symm ▸ rfl
      linarith)
  have h_poly : taylorPoly (fun t : ℝ => |t|) 1 0 x = 0 := by
    simp [taylorPoly, Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one, h_deriv_zero]
  rw [h_poly, sub_zero, sub_zero, pow_one] at h_lt
  dsimp only at h_lt
  rw [abs_of_pos (by positivity : 0 < x), div_self hx_ne] at h_lt
  norm_num [Real.dist_eq] at h_lt

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (n : ℕ)
    (hn : 1 ≤ n)
    (f : ℝ → ℝ)
    (a b x₀ : ℝ)
    (hx₀ : x₀ ∈ Set.Ioo a b)
    (h_diff : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo a b)) : True := by
  have _ : 1 ≤ n ∧ x₀ ∈ Set.Ioo a b ∧
      (∀ k < n, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo a b)) :=
    ⟨hn, hx₀, h_diff⟩
  fail_if_success
    (have _ : ¬ Tendsto
        (fun x => (f x - taylorPoly f n x₀ x) / (x - x₀) ^ n)
        (nhdsWithin x₀ {x₀}ᶜ)
        (nhds 0) := by
      aesop)
  fail_if_success
    (have _ : ¬ Tendsto
        (fun x => (f x - taylorPoly f n x₀ x) / (x - x₀) ^ n)
        (nhdsWithin x₀ {x₀}ᶜ)
        (nhds 0) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks.local_taylor_peano_remainder_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms local_taylor_peano_remainder_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks
