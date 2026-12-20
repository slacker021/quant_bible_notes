import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.AbelsLemmaPowerSeries

/-!
# Audit Check — Abel's Lemma for Power Series
-/

open QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.AbelsLemmaPowerSeries

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.AbelsLemmaPowerSeries.abels_lemma_power_series' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abels_lemma_power_series

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.AbelsLemmaPowerSeries.prop1_abs_converges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prop1_abs_converges

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.AbelsLemmaPowerSeries.prop2_uniform_converges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prop2_uniform_converges

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.AbelsLemmaPowerSeries.prop2_diverges_outside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prop2_diverges_outside

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.AbelsLemmaPowerSeries.boundary_not_summable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundary_not_summable

-- Smoke test: strict inequality `‖z‖ < ‖z₀‖` cannot be weakened to `‖z‖ ≤ ‖z₀‖`
example : ¬ (∀ (c : ℕ → ℂ) (z₀ z : ℂ) (M : ℝ),
    z₀ ≠ 0 → 0 < M → (∀ n, ‖c n * z₀ ^ n‖ ≤ M) → ‖z‖ ≤ ‖z₀‖ →
    Summable (fun n => c n * z ^ n)) := by
  intro h
  exact boundary_not_summable.2 (h (fun _ => 1) 1 1 1 (by norm_num) (by norm_num)
    boundary_not_summable.1 (by norm_num))

example : True := by
  fail_if_success
    exact boundary_not_summable.2 (prop1_abs_converges (c := fun _ => 1) (z₀ := 1) (z := 1) (M := 1)
      (by norm_num) (by norm_num) boundary_not_summable.1 (by norm_num)).2.1
  trivial
