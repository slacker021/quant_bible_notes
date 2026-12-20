-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 4 - Convex Functions and Classical Inequalities
# Target: Theorem: Jensen's Generalized Convex Inequality
# Markdown Proof: [[Proof of Jensen's Generalized Convex Inequality]]
# Primary Source: J. L. W. V. Jensen, *Sur les fonctions convexes et les inégalités entre les
  valeurs moyennes*, Acta Mathematica 30 (1906), 175–193.
# Signature Fidelity Note: Formalizes Jensen's generalized finite-sum inequality for a convex
  function `f : ℝ → ℝ` on a convex set `s : Set ℝ` (generalizing an open interval `(a, b)`),
  indexed by an arbitrary `Finset ι`, together with the strict-convexity equality characterization:
  1. `jensens_generalized_inequality`: `f (∑ i ∈ t, w i * x i) ≤ ∑ i ∈ t, w i * f (x i)`.
  2. `jensens_generalized_eq_iff`: for `StrictConvexOn ℝ s f` and strictly positive weights
     `w i > 0`, equality holds if and only if all nodes `x i` (`i ∈ t`) agree.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4

-- Zone 3: Supporting Helper Lemmas (Internal Derivation)
private lemma smul_eq_mul_sum {ι : Type*} (t : Finset ι) (w x : ι → ℝ) :
    ∑ i ∈ t, w i • x i = ∑ i ∈ t, w i * x i :=
  Finset.sum_congr rfl fun _ _ => smul_eq_mul _ _

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Jensen's generalized convex inequality: for a convex function `f : ℝ → ℝ` on `s`,
nonnegative weights `w i ≥ 0` summing to `1` over `t`, and points `x i ∈ s`,
`f (∑ i ∈ t, w i * x i) ≤ ∑ i ∈ t, w i * f (x i)`.
-/
theorem jensens_generalized_inequality
    {ι : Type*}
    {s : Set ℝ}
    {f : ℝ → ℝ}
    (hf : ConvexOn ℝ s f)
    (t : Finset ι)
    (w x : ι → ℝ)
    (hw_nonneg : ∀ i ∈ t, 0 ≤ w i)
    (hw_sum : ∑ i ∈ t, w i = 1)
    (hx_mem : ∀ i ∈ t, x i ∈ s) :
    f (∑ i ∈ t, w i * x i) ≤ ∑ i ∈ t, w i * f (x i) := by
  have h := hf.map_sum_le hw_nonneg hw_sum hx_mem
  simpa only [smul_eq_mul] using h

/--
Equality characterization for Jensen's generalized convex inequality: if `f : ℝ → ℝ` is
strictly convex on `s` and all weights `w i` (`i ∈ t`) are strictly positive and sum to `1`,
then equality holds if and only if all nodes `x i` (`i ∈ t`) are equal.
-/
theorem jensens_generalized_eq_iff
    {ι : Type*}
    {s : Set ℝ}
    {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ s f)
    (t : Finset ι)
    (w x : ι → ℝ)
    (hw_pos : ∀ i ∈ t, 0 < w i)
    (hw_sum : ∑ i ∈ t, w i = 1)
    (hx_mem : ∀ i ∈ t, x i ∈ s) :
    f (∑ i ∈ t, w i * x i) = ∑ i ∈ t, w i * f (x i) ↔
      ∀ i ∈ t, ∀ j ∈ t, x i = x j := by
  have h_eq := hf.map_sum_eq_iff hw_pos hw_sum hx_mem
  simp only [smul_eq_mul] at h_eq
  rw [h_eq]
  constructor
  · intro h i hi j hj
    exact (h i hi).trans (h j hj).symm
  · intro h i hi
    have h_sum : ∑ j ∈ t, w j * x j = ∑ j ∈ t, w j * x i :=
      Finset.sum_congr rfl fun j hj => by rw [h j hj i hi]
    rw [h_sum, ← Finset.sum_mul, hw_sum, one_mul]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of both `jensens_generalized_inequality` and
`jensens_generalized_eq_iff` are jointly satisfiable on a non-trivial two-point example
with `f(x) = x ^ 2` on `Set.Ioo (0 : ℝ) 3`.
-/
lemma jensens_generalized_inequality_witness :
    ∃ (s : Set ℝ) (f : ℝ → ℝ) (t : Finset (Fin 2)) (w x : Fin 2 → ℝ),
      StrictConvexOn ℝ s f ∧
      (∀ i ∈ t, 0 < w i) ∧
      ∑ i ∈ t, w i = 1 ∧
      (∀ i ∈ t, x i ∈ s) ∧
      x 0 ≠ x 1 := by
  refine ⟨Set.Ioo (0 : ℝ) 3, fun y => y ^ 2, Finset.univ, ![1 / 2, 1 / 2], ![1, 2],
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨convex_Ioo 0 3, fun x _ y _ hxy a b ha hb hab => ?_⟩
    dsimp only
    simp only [smul_eq_mul]
    have h_id : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      rw [hb']
      ring
    nlinarith [mul_pos ha hb, sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)]
  · intro i _
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · intro i _
    fin_cases i <;> norm_num
  · norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.jensens_generalized_inequality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jensens_generalized_inequality

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.jensens_generalized_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jensens_generalized_eq_iff

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.jensens_generalized_inequality_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jensens_generalized_inequality_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4
