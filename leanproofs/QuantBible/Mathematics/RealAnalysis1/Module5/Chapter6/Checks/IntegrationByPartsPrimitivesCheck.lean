import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.IntegrationByPartsPrimitives

/-!
# Checks for IntegrationByPartsPrimitives

* `#guard_msgs in #print axioms` for the main theorems.
* Sensitivity counterexample: omitting the minus sign (`Q = u * v + W` instead of `u * v - W`)
  fails for `u(x) = x, v(x) = x, W(x) = x^2 / 2` on `Set.univ`.
* `fail_if_success` smoke test verifying the wrong sign cannot satisfy `IsPrimitiveOn`.
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.Checks.IntegrationByPartsPrimitivesCheck

open QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.IntegrationByPartsPrimitives

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.IntegrationByPartsPrimitives.isPrimitiveOn_sub_of_mul_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isPrimitiveOn_sub_of_mul_left

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.IntegrationByPartsPrimitives.isPrimitiveOn_sub_of_mul_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isPrimitiveOn_sub_of_mul_right

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.IntegrationByPartsPrimitives.integration_by_parts_primitives_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integration_by_parts_primitives_eq

/-- Sensitivity counterexample: omitting the minus sign fails.
For `u(x) = x, v(x) = x, W(x) = x^2 / 2`, the function `u * v + W` has derivative `3x` at `x = 1`,
not `u(1) * v'(1) = 1`. -/
theorem counterexample_wrong_sign :
    ¬ IsPrimitiveOn Set.univ
      ((fun x : ℝ => x) * (fun x : ℝ => x) + fun x : ℝ => x ^ 2 / 2)
      ((fun x : ℝ => x) * (fun _ : ℝ => (1 : ℝ))) := by
  intro h
  have h1 := h 1 (Set.mem_univ 1)
  have hprod : HasDerivWithinAt ((fun x : ℝ => x) * (fun x : ℝ => x))
      ((1 : ℝ) * 1 + 1 * 1) Set.univ 1 :=
    (hasDerivWithinAt_id (1 : ℝ) Set.univ).mul (hasDerivWithinAt_id (1 : ℝ) Set.univ)
  have hW : HasDerivWithinAt (fun x : ℝ => x ^ 2 / 2) (1 : ℝ) Set.univ 1 := by
    have hpow := (hasDerivAt_pow 2 (1 : ℝ)).div_const (2 : ℝ)
    convert hpow.hasDerivWithinAt (s := Set.univ) using 1
    norm_num
  have hsum := hprod.add hW
  have heq : (fun x : ℝ => x) 1 * 1 = (1 * 1 + 1 * 1) + 1 :=
    (h1.derivWithin (uniqueDiffWithinAt_univ)).symm.trans
      (hsum.derivWithin (uniqueDiffWithinAt_univ))
  norm_num at heq

/-- Smoke test: `1 = 3` cannot be proved by `norm_num`. -/
example : True := by
  fail_if_success
    have : (1 : ℝ) = 3 := by norm_num
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.Checks.IntegrationByPartsPrimitivesCheck
