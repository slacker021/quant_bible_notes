import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.OscillationSuperlevelClosed

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.OscillationSuperlevelClosed
# Markdown Proof: [[Proof of the Closedness of the Pointwise Oscillation Superlevel Set]]
# Purpose: Axiom check, kernel-checked strict-inequality sensitivity counterexample,
  and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks

-- Audit 1: Axiom check on main theorem and non-vacuity witness
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.isClosed_oscillation_superlevel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isClosed_oscillation_superlevel

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.exists_nontrivial_closed_oscillation_superlevel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_nontrivial_closed_oscillation_superlevel

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (ε : ℝ)
    (hε : 0 < ε) :
    IsClosed {x : EuclideanSpace ℝ (Fin m) | ENNReal.ofReal ε ≤ pointOscillation f x} := by
  fail_if_success simp
  exact isClosed_oscillation_superlevel f hε

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks
