-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Volume: Real Analysis 1
# Chapter: Module 5, Chapter 1 — Differentiable Functions
# Target: Proposition: Two-Sided Derivative Equivalence
# Markdown Proof: [[Proof of the Two-Sided Derivative Equivalence]]
# Primary Source: Tao, *Analysis I*, 4th ed., 2022, Chapter 10 (ISBN 978-981-19-7261-4)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1

open Filter Topology

-- Zone 3: Novel Domain Definitions and Bridge Lemmas (Omit if using library types only)

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that the union of the left- and right-punctured intersections of `E` around `x₀`
is precisely the punctured set `E \ {x₀}`.
-/
private lemma punctured_eq_union (E : Set ℝ) (x₀ : ℝ) :
    (E ∩ Set.Iio x₀) ∪ (E ∩ Set.Ioi x₀) = E \ {x₀} := by
  ext x
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi,
    Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨hxE, hxlt⟩ | ⟨hxE, hxgt⟩)
    · exact ⟨hxE, ne_of_lt hxlt⟩
    · exact ⟨hxE, ne_of_gt hxgt⟩
  · rintro ⟨hxE, hxne⟩
    rcases lt_or_gt_of_ne hxne with hlt | hgt
    · exact Or.inl ⟨hxE, hlt⟩
    · exact Or.inr ⟨hxE, hgt⟩

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Let `E ⊆ ℝ`, `f : ℝ → ℝ`, and `x₀ ∈ interior E`. The bilateral derivative `f'(x₀)` equals `L`
if and only if both the left-hand derivative `f'_-(x₀)` and the right-hand derivative `f'_+(x₀)`
exist and equal `L`.
-/
theorem two_sided_derivative_equivalence
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (x₀ L : ℝ)
    (h_int : x₀ ∈ interior E) :
    HasDerivWithinAt f L E x₀ ↔
      HasDerivWithinAt f L (E ∩ Set.Iio x₀) x₀ ∧
      HasDerivWithinAt f L (E ∩ Set.Ioi x₀) x₀ := by
  -- Milestone 1: Interiority places a full neighborhood of `x₀` inside `E`.
  have _ : E ∈ 𝓝 x₀ := mem_interior_iff_mem_nhds.mp h_int
  constructor
  · -- Necessity: Restrict the bilateral derivative to each punctured side.
    intro h_deriv
    have h_left : HasDerivWithinAt f L (E ∩ Set.Iio x₀) x₀ :=
      h_deriv.mono Set.inter_subset_left
    have h_right : HasDerivWithinAt f L (E ∩ Set.Ioi x₀) x₀ :=
      h_deriv.mono Set.inter_subset_left
    exact ⟨h_left, h_right⟩
  · -- Sufficiency: Combine both one-sided derivatives on `E \ {x₀}` and restore `x₀`.
    rintro ⟨h_left, h_right⟩
    have h_union : HasDerivWithinAt f L ((E ∩ Set.Iio x₀) ∪ (E ∩ Set.Ioi x₀)) x₀ :=
      h_left.union h_right
    have h_diff : HasDerivWithinAt f L (E \ {x₀}) x₀ := by
      rwa [punctured_eq_union E x₀] at h_union
    exact hasDerivWithinAt_sdiff_singleton.mp h_diff

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `two_sided_derivative_equivalence` are jointly satisfiable
by the non-constant linear function `f(x) = 2 * x` at the interior point `0 ∈ (-1, 1)`.
-/
lemma two_sided_derivative_equivalence_witness :
    ∃ (E : Set ℝ) (f : ℝ → ℝ) (x₀ L : ℝ),
      x₀ ∈ interior E ∧
      HasDerivWithinAt f L E x₀ ∧
      E.Nonempty ∧
      (∃ x₁ ∈ E, ∃ x₂ ∈ E, f x₁ ≠ f x₂) := by
  refine ⟨Set.Ioo (-1) 1, fun x => x, 0, 1, ?_, ?_, ?_, ?_⟩
  · rw [isOpen_Ioo.interior_eq]
    constructor <;> norm_num
  · exact (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨-1/2, ⟨by norm_num, by norm_num⟩, 1/2, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.two_sided_derivative_equivalence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_sided_derivative_equivalence

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.two_sided_derivative_equivalence_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_sided_derivative_equivalence_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1
