import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.CauchyHadamardRadiusFormula

/-!
# Audit Check — Cauchy-Hadamard Radius Formula and Convergence Disk
-/

open QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.CauchyHadamardRadiusFormula

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.CauchyHadamardRadiusFormula.cauchy_hadamard_radius_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchy_hadamard_radius_formula

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.CauchyHadamardRadiusFormula.abs_converges_inside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_converges_inside

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.CauchyHadamardRadiusFormula.uniform_converges_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniform_converges_closedBall

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.CauchyHadamardRadiusFormula.diverges_outside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diverges_outside

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.CauchyHadamardRadiusFormula.boundary_not_summable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundary_not_summable

-- Smoke test: strict inequality `‖z‖ < radius c` cannot be weakened to `‖z‖ ≤ radius c`
example : ¬ (∀ (c : ℕ → ℂ) (z : ℂ),
    (‖z‖₊ : ENNReal) ≤ radius c → Summable (fun n => c n * z ^ n)) := by
  intro h
  exact boundary_not_summable.2 (h (fun _ => 1) 1 boundary_not_summable.1.le)

example : True := by
  fail_if_success
    exact boundary_not_summable.2
      (abs_converges_inside (c := fun _ => 1) (z := 1) (by simp [geometric_radius_eq_one.2])).2
  trivial
