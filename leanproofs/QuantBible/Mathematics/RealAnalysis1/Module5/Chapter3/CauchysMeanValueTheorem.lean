-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 3 - Mean Value Theorems
# Target: Theorem: Cauchy's Mean Value Theorem (Generalized Finite-Increment Theorem)
# Markdown Proof: [[Proof of Cauchy's Generalized Finite-Increment Theorem]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
  Theorem 5.9 (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1:
  `f g : ℝ → ℝ` are real-valued functions on `ℝ`, `a b : ℝ` with `hab : a < b` define
  the closed interval `[a, b]`, `hfcont : ContinuousOn f (Set.Icc a b)` and
  `hgcont : ContinuousOn g (Set.Icc a b)` assert continuity on `[a, b]`, and
  `hfdiff : DifferentiableOn ℝ f (Set.Ioo a b)` and `hgdiff : DifferentiableOn ℝ g (Set.Ioo a b)`
  assert differentiability on `(a, b)`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Proves Cauchy's Mean Value Theorem (Generalized Finite-Increment Theorem): if `f g : ℝ → ℝ`
are continuous on `[a, b]` and differentiable on `(a, b)` with `a < b`, then there exists
`c ∈ (a, b)` such that `(f b - f a) * deriv g c = (g b - g a) * deriv f c`.
-/
theorem cauchys_mean_value_theorem
    (f g : ℝ → ℝ)
    (a b : ℝ)
    (hab : a < b)
    (hfcont : ContinuousOn f (Set.Icc a b))
    (hgcont : ContinuousOn g (Set.Icc a b))
    (hfdiff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hgdiff : DifferentiableOn ℝ g (Set.Ioo a b)) :
    ∃ c ∈ Set.Ioo a b, (f b - f a) * deriv g c = (g b - g a) * deriv f c := by
  let h : ℝ → ℝ := fun x => (f b - f a) * g x - (g b - g a) * f x
  have hhcont : ContinuousOn h (Set.Icc a b) :=
    (continuousOn_const.mul hgcont).sub (continuousOn_const.mul hfcont)
  have hheq : h a = h b := by
    dsimp [h]
    ring
  obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_zero hab hhcont hheq
  refine ⟨c, hc, ?_⟩
  have hfc : DifferentiableAt ℝ f c := hfdiff.differentiableAt (isOpen_Ioo.mem_nhds hc)
  have hgc : DifferentiableAt ℝ g c := hgdiff.differentiableAt (isOpen_Ioo.mem_nhds hc)
  have hhc : HasDerivAt h ((f b - f a) * deriv g c - (g b - g a) * deriv f c) c :=
    ((hgc.hasDerivAt).const_mul (f b - f a)).sub ((hfc.hasDerivAt).const_mul (g b - g a))
  have hzero : (f b - f a) * deriv g c - (g b - g a) * deriv f c = 0 := by
    rw [← hhc.deriv]
    exact hderiv
  linarith

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `cauchys_mean_value_theorem` are jointly satisfiable
by the concrete non-affine functions `f x = x ^ 2` and `g x = x ^ 3` on `[0, 1]`.
-/
lemma cauchys_mean_value_theorem_witness :
    ∃ (f g : ℝ → ℝ) (a b : ℝ),
      a < b ∧
      ContinuousOn f (Set.Icc a b) ∧
      ContinuousOn g (Set.Icc a b) ∧
      DifferentiableOn ℝ f (Set.Ioo a b) ∧
      DifferentiableOn ℝ g (Set.Ioo a b) ∧
      f b ≠ f a ∧
      g b ≠ g a := by
  refine ⟨fun x => x ^ 2, fun x => x ^ 3, 0, 1, by norm_num,
    ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · exact (continuous_pow 2).continuousOn
  · exact (continuous_pow 3).continuousOn
  · exact (differentiable_pow 2).differentiableOn
  · exact (differentiable_pow 3).differentiableOn

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.cauchys_mean_value_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchys_mean_value_theorem

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.cauchys_mean_value_theorem_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchys_mean_value_theorem_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3
