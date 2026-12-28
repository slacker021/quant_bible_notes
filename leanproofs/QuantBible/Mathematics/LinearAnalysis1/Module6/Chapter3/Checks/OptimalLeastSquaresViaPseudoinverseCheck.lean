import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.OptimalLeastSquaresViaPseudoinverse

/-!
# Audit Check for Optimal Least-Squares and Minimum-Norm Solution via the Pseudoinverse

Verifies that all main theorems depend only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

open QuantBible.LinearAnalysis1.Module6.Chapter3.OptimalLeastSquaresViaPseudoinverse

/-- info: 'QuantBible.LinearAnalysis1.Module6.Chapter3.OptimalLeastSquaresViaPseudoinverse.boundary_case_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms boundary_case_zero

/-- info: 'QuantBible.LinearAnalysis1.Module6.Chapter3.OptimalLeastSquaresViaPseudoinverse.least_squares_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms least_squares_norm_le

/-- info: 'QuantBible.LinearAnalysis1.Module6.Chapter3.OptimalLeastSquaresViaPseudoinverse.least_squares_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms least_squares_eq_iff

/-- info: 'QuantBible.LinearAnalysis1.Module6.Chapter3.OptimalLeastSquaresViaPseudoinverse.minimum_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms minimum_norm_le

/-- info: 'QuantBible.LinearAnalysis1.Module6.Chapter3.OptimalLeastSquaresViaPseudoinverse.minimum_norm_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms minimum_norm_eq_iff

/-- info: 'QuantBible.LinearAnalysis1.Module6.Chapter3.OptimalLeastSquaresViaPseudoinverse.optimal_least_squares_via_pseudoinverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms optimal_least_squares_via_pseudoinverse

/-- info: 'QuantBible.LinearAnalysis1.Module6.Chapter3.OptimalLeastSquaresViaPseudoinverse.witness_R2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms witness_R2
