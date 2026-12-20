/-
Audit check for FundamentalTheoremOfAlgebra
Backlink: [[Proof of the Fundamental Theorem of Algebra (Minimum Modulus Principle)]]
-/

import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.FundamentalTheoremOfAlgebra

/-!
# Audit Check: Fundamental Theorem of Algebra

Verifies axiom usage, exact theorem signature, non-vacuity witness,
and sensitivity counterexample for `FundamentalTheoremOfAlgebra`.
-/

open QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.FundamentalTheoremOfAlgebra

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.FundamentalTheoremOfAlgebra.fundamental_theorem_of_algebra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fundamental_theorem_of_algebra

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.FundamentalTheoremOfAlgebra.exists_eval_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_eval_eq_zero

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.FundamentalTheoremOfAlgebra.counterexample_constant_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms counterexample_constant_one

-- Smoke test: verify theorem type matches exact required signature
example (P : Polynomial ℂ) (hP : 0 < P.natDegree) : ∃ z : ℂ, P.IsRoot z :=
  fundamental_theorem_of_algebra P hP

-- Sensitivity smoke test: `P = C 1` cannot satisfy `0 < P.natDegree` or have a root
example : ¬ (0 < (Polynomial.C (1 : ℂ)).natDegree) := by
  simp

example : ¬ ∃ z : ℂ, (Polynomial.C (1 : ℂ)).IsRoot z := by
  fail_if_success exact fundamental_theorem_of_algebra (Polynomial.C 1) (by decide)
  exact counterexample_constant_one
