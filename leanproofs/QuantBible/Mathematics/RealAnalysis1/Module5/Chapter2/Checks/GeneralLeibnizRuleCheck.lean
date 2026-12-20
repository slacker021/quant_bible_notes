import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.GeneralLeibnizRule

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.GeneralLeibnizRule
# Markdown Proof: [[Proof of The General Leibniz Rule]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the `C^n` regularity premise `hu` on `u` and chooses `u(t) = 0` for `t < 0`
-- else `1`, `v(t) = t`, `n = 1`, `E = Set.univ`, `x = 0`.
-- Then `u(t) * v(t) = 0` for `t < 0` and `t` for `t ≥ 0` (the ReLU function),
-- which has `iteratedDerivWithin 1 (u * v) Set.univ 0 = 0`, whereas the RHS gives
-- `deriv u 0 * v 0 + u 0 * deriv v 0 = 0 * 0 + 1 * 1 = 1 ≠ 0`.
/--
Demonstrates that removing the regularity premise `hu` on `u` admits a concrete
pair `(u, v)` on `Set.univ` with `v` smooth (`C^1`) for which the General Leibniz
Rule identity fails at `x = 0` and `n = 1`.
-/
lemma general_leibniz_rule_sensitivity_counterexample :
    ∃ (E : Set ℝ) (n : ℕ) (u v : ℝ → ℝ) (x : ℝ),
      IsOpen E ∧
      ContDiffOn ℝ n v E ∧
      x ∈ E ∧
      iteratedDerivWithin n (fun t => u t * v t) E x ≠
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * iteratedDerivWithin k u E x * iteratedDerivWithin (n - k) v E x := by
  let u : ℝ → ℝ := fun t => if t < 0 then 0 else 1
  let v : ℝ → ℝ := fun t => t
  refine ⟨Set.univ, 1, u, v, 0, isOpen_univ, contDiffOn_id, Set.mem_univ 0, ?_⟩
  simp only [iteratedDerivWithin_univ, iteratedDeriv_one, iteratedDeriv_zero,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.sub_self]
  have h_v0 : v 0 = 0 := rfl
  have h_u0 : u 0 = 1 := by
    dsimp only [u]
    exact ite_eq_right (by linarith)
  have h_dv0 : deriv v 0 = 1 := deriv_id 0
  have h_not_diff : ¬ DifferentiableAt ℝ (fun t => u t * v t) 0 := by
    intro hdiff
    have hL : HasDerivWithinAt (fun t => u t * v t) 0 (Set.Iio 0) 0 := by
      have hconst : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Set.Iio 0) 0 :=
        hasDerivWithinAt_const 0 (Set.Iio 0) 0
      refine hconst.congr ?_ ?_
      · intro t ht
        dsimp only [u, v]
        rw [ite_eq_left (Set.mem_Iio.mp ht), zero_mul]
      · dsimp only [u, v]
        rw [ite_eq_right (by linarith), mul_zero]
    have hR : HasDerivWithinAt (fun t => u t * v t) 1 (Set.Ici 0) 0 := by
      have hid : HasDerivWithinAt (fun t : ℝ => t) 1 (Set.Ici 0) 0 :=
        hasDerivWithinAt_id 0 (Set.Ici 0)
      refine hid.congr ?_ ?_
      · intro t ht
        dsimp only [u, v]
        rw [ite_eq_right (not_lt.mpr ht), one_mul]
      · dsimp only [u, v]
        rw [ite_eq_right (by linarith), one_mul]
    have h1 : deriv (fun t => u t * v t) 0 = 0 := by
      have h_eq := (uniqueDiffWithinAt_Iio (0 : ℝ)).eq
        (hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Iio 0)) hL
      simpa using congr_arg (fun L => L 1) h_eq
    have h2 : deriv (fun t => u t * v t) 0 = 1 := by
      have h_eq := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq
        (hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Ici 0)) hR
      simpa using congr_arg (fun L => L 1) h_eq
    linarith
  have h_lhs : deriv (fun t => u t * v t) 0 = 0 := deriv_zero_of_not_differentiableAt h_not_diff
  rw [h_lhs, h_v0, h_u0, h_dv0]
  norm_num

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (E : Set ℝ)
    (hE : IsOpen E)
    (n : ℕ)
    (u v : ℝ → ℝ)
    (hu : ContDiffOn ℝ n u E)
    (hv : ContDiffOn ℝ n v E)
    (x : ℝ)
    (hx : x ∈ E) : True := by
  have _ : IsOpen E ∧ ContDiffOn ℝ n u E ∧ ContDiffOn ℝ n v E ∧ x ∈ E :=
    ⟨hE, hu, hv, hx⟩
  fail_if_success
    (have _ :
        iteratedDerivWithin n (fun t => u t * v t) E x ≠
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * iteratedDerivWithin k u E x * iteratedDerivWithin (n - k) v E x := by
      aesop)
  fail_if_success
    (have _ :
        iteratedDerivWithin n (fun t => u t * v t) E x ≠
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * iteratedDerivWithin k u E x * iteratedDerivWithin (n - k) v E x := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks.general_leibniz_rule_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms general_leibniz_rule_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks
