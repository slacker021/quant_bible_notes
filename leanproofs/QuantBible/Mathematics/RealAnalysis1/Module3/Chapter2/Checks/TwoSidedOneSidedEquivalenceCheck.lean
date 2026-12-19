import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.TwoSidedOneSidedEquivalence

/-!
# Audit Checks for TwoSidedOneSidedEquivalence

Sensitivity counterexample using the step function at $0$:
$f(x) = -1$ for $x < 0$ and $f(x) = 1$ for $x \ge 0$.
Both one-sided limits exist ($\lim_{x \to 0^-} f(x) = -1$ and $\lim_{x \to 0^+} f(x) = 1$),
yet the two-sided limit $\lim_{x \to 0} f(x) = 1$ fails because the left-hand limit disagrees.
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.Checks

open QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2

/-- Sensitivity counterexample: the step function at `0` has left limit `-1` and right limit `1`,
so it does not have two-sided limit `1`. -/
lemma two_sided_one_sided_step_sensitivity :
    let f : ℝ → ℝ := fun x => if x < 0 then -1 else 1
    tso_hasLeftLimit Set.univ 0 f (-1) ∧
    tso_hasRightLimit Set.univ 0 f 1 ∧
    ¬ tso_hasLimit Set.univ 0 f 1 := by
  intro f
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε
    refine ⟨1, one_pos, fun x _ ⟨_, hr⟩ => ?_⟩
    simp [f, hr, hε]
  · intro ε hε
    refine ⟨1, one_pos, fun x _ ⟨hl, _⟩ => ?_⟩
    have hnot : ¬ x < 0 := not_lt.mpr (le_of_lt hl)
    simp [f, hnot, hε]
  · intro hlim
    have hleft : tso_hasLeftLimit Set.univ 0 f 1 :=
      (two_sided_one_sided_equivalence.mp hlim).1
    obtain ⟨δ, hδ, hbound⟩ := hleft (1 : ℝ) one_pos
    have hcontra := hbound (-(δ / 2)) (Set.mem_univ _) ⟨by linarith, by linarith⟩
    have hneg : -(δ / 2) < 0 := by linarith
    simp [f, hneg] at hcontra
    norm_num at hcontra

/-- Smoke test: `two_sided_one_sided_equivalence` cannot establish a two-sided limit
for the step function using only its right-hand limit. -/
example : True := by
  fail_if_success
    exact (two_sided_one_sided_equivalence.mpr
      (fun ε hε => ⟨1, one_pos, fun x _ ⟨hl, _⟩ => by simp [not_lt.mpr (le_of_lt hl), hε]⟩) :
        tso_hasLimit Set.univ 0 (fun x : ℝ => if x < 0 then -1 else 1) 1)
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.Checks
