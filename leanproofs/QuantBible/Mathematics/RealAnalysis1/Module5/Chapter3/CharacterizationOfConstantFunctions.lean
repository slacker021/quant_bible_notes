-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 3 - The Mean Value Theorems and Applications
# Target: Characterization of Constant Functions
# Markdown Proof: [[Proof of the Characterization of Constant Functions]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
  Theorem 5.11(b) (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1:
  `s : Set ℝ` with `hs : Convex ℝ s` and `hnd : s.Nontrivial` represents a connected
  non-degenerate interval $I \subseteq \mathbb{R}$, and `f : ℝ → ℝ` with
  `hf : DifferentiableOn ℝ f s` represents a function differentiable at every point of $I$.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3

open Filter Topology

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Characterization of Constant Functions:
If `s ⊆ ℝ` is a convex non-degenerate interval and `f : ℝ → ℝ` is differentiable on `s`,
then `f` is constant on `s` if and only if `derivWithin f s x = 0` for all `x ∈ s`.
-/
theorem characterization_of_constant_functions
    (s : Set ℝ)
    (f : ℝ → ℝ)
    (hs : Convex ℝ s)
    (hnd : s.Nontrivial)
    (hf : DifferentiableOn ℝ f s) :
    (∃ C : ℝ, ∀ x ∈ s, f x = C) ↔ ∀ x ∈ s, derivWithin f s x = 0 := by
  constructor
  · -- Necessity
    intro ⟨C, hC⟩ x hx
    have hd : HasDerivWithinAt f 0 s x :=
      (hasDerivWithinAt_const x s C).congr hC (hC x hx)
    by_cases hu : UniqueDiffWithinAt ℝ s x
    · exact hd.derivWithin hu
    · exact derivWithin_zero_of_not_uniqueDiffWithinAt hu
  · -- Sufficiency
    intro hderiv
    obtain ⟨x₀, hx₀, _, _, _⟩ := hnd
    refine ⟨f x₀, fun x hx => ?_⟩
    rcases lt_trichotomy x x₀ with hlt | rfl | hgt
    · have hIcc : Set.Icc x x₀ ⊆ s := hs.ordConnected.out hx hx₀
      have hIoo : Set.Ioo x x₀ ⊆ s := Set.Ioo_subset_Icc_self.trans hIcc
      have hcont : ContinuousOn f (Set.Icc x x₀) := (hf.mono hIcc).continuousOn
      have hdiff_open : DifferentiableOn ℝ f (Set.Ioo x x₀) := hf.mono hIoo
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hlt hcont hdiff_open
      have hc_s : c ∈ s := hIoo hc
      have hdeq : deriv f c = derivWithin f s c :=
        ((hf c hc_s).hasDerivWithinAt.hasDerivAt
          (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hc) hIoo)).deriv
      have hc_zero : deriv f c = 0 := by
        rw [hdeq]
        exact hderiv c hc_s
      have hne : x₀ - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      rw [hc_zero] at hslope
      have hsub : f x₀ - f x = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right hne
      linarith
    · rfl
    · have hIcc : Set.Icc x₀ x ⊆ s := hs.ordConnected.out hx₀ hx
      have hIoo : Set.Ioo x₀ x ⊆ s := Set.Ioo_subset_Icc_self.trans hIcc
      have hcont : ContinuousOn f (Set.Icc x₀ x) := (hf.mono hIcc).continuousOn
      have hdiff_open : DifferentiableOn ℝ f (Set.Ioo x₀ x) := hf.mono hIoo
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hgt hcont hdiff_open
      have hc_s : c ∈ s := hIoo hc
      have hdeq : deriv f c = derivWithin f s c :=
        ((hf c hc_s).hasDerivWithinAt.hasDerivAt
          (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hc) hIoo)).deriv
      have hc_zero : deriv f c = 0 := by
        rw [hdeq]
        exact hderiv c hc_s
      have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
      rw [hc_zero] at hslope
      have hsub : f x - f x₀ = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right hne
      linarith

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `characterization_of_constant_functions` are jointly
satisfiable by a constant differentiable function on a non-degenerate convex interval.
-/
lemma characterization_of_constant_functions_witness :
    ∃ (s : Set ℝ) (f : ℝ → ℝ),
      Convex ℝ s ∧
      s.Nontrivial ∧
      DifferentiableOn ℝ f s ∧
      (∀ x ∈ s, derivWithin f s x = 0) ∧
      (∃ C : ℝ, ∀ x ∈ s, f x = C) := by
  refine ⟨Set.univ, fun _ => (7 : ℝ), convex_univ,
    ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, by norm_num⟩,
    differentiableOn_const 7, ?_, ⟨7, fun _ _ => rfl⟩⟩
  intro x _
  rw [derivWithin_univ, deriv_const]

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.characterization_of_constant_functions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms characterization_of_constant_functions

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.characterization_of_constant_functions_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms characterization_of_constant_functions_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3
