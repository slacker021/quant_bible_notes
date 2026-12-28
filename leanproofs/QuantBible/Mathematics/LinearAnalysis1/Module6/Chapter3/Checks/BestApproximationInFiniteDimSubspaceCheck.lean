import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.BestApproximationInFiniteDimSubspace

/-!
# Audit Check: Best Approximation in a Finite-Dimensional Subspace

Verifies that all theorems in `BestApproximationInFiniteDimSubspace` depend only on
standard Lean axioms.
-/

open QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.BestApproximationInFiniteDimSubspace

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.BestApproximationInFiniteDimSubspace.best_approx_boundary_bot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms best_approx_boundary_bot

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.BestApproximationInFiniteDimSubspace.best_approx_pythagorean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms best_approx_pythagorean

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.BestApproximationInFiniteDimSubspace.best_approximation_ineq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms best_approximation_ineq

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.BestApproximationInFiniteDimSubspace.best_approximation_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms best_approximation_eq_iff

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.BestApproximationInFiniteDimSubspace.best_approximation_in_finite_dim_subspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms best_approximation_in_finite_dim_subspace

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.BestApproximationInFiniteDimSubspace.non_vacuity_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms non_vacuity_witness
