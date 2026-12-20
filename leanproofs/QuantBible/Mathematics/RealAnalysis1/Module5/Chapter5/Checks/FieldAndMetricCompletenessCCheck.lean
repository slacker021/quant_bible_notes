module

public import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.FieldAndMetricCompletenessC

/-!
Audit check for `FieldAndMetricCompletenessC`.
Backlink: [[Proof of Algebraic and Metric Completeness of C]]
-/

open QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.FieldAndMetricCompletenessC

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.FieldAndMetricCompletenessC.cMul_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms cMul_inv

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.FieldAndMetricCompletenessC.complexPair_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms complexPair_complete

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.FieldAndMetricCompletenessC.complexPair_limit_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms complexPair_limit_unique

-- Smoke test: `cMul_inv` cannot be applied without the nonzero hypothesis.
example : True := by
  fail_if_success
    have : cMul cZero (cInv cZero) = cOne := cMul_inv rfl
  trivial
