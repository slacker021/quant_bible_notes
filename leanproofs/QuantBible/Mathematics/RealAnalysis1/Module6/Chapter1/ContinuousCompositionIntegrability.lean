-- Zone 1: Targeted Imports
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 1
# Target: Theorem: Continuous Composition Integrability Theorem
# Markdown Proof: [[Proof of the Continuous Composition Integrability Theorem]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Theorem 6.11
  (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The classical Riemann integrability predicate `f ∈ ℛ[a, b]` is expressed using
  Mathlib's canonical `IntervalIntegrable f MeasureTheory.volume a b`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1

open MeasureTheory Set

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that the composition `φ ∘ f` of an interval-integrable function
`f` mapping `[a, b]` into `[c, d]` with a continuous function `φ` on `[c, d]`
is interval-integrable on `[a, b]`.
-/
theorem continuous_composition_integrability
    (f φ : ℝ → ℝ)
    (a b c d : ℝ)
    (h_order : a < b)
    (h_f_int : IntervalIntegrable f volume a b)
    (h_range : ∀ x ∈ Set.Icc a b, f x ∈ Set.Icc c d)
    (h_phi_cont : ContinuousOn φ (Set.Icc c d)) :
    IntervalIntegrable (φ ∘ f) volume a b := by
  -- Milestone 1: Obtain a uniform bound on `φ` over the compact interval `[c, d]`.
  have h_compact : IsCompact (Set.Icc c d) := isCompact_Icc
  obtain ⟨K, h_bound⟩ := h_compact.exists_bound_of_continuousOn h_phi_cont
  -- Milestone 2: Reduce interval integrability on `[a, b]` to integrability on `Set.Ioc a b`.
  have h_le : a ≤ b := le_of_lt h_order
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h_le] at h_f_int ⊢
  -- Milestone 3: Establish a.e. strong measurability of `φ ∘ f` on `Set.Ioc a b`.
  have h_maps : ∀ x ∈ Set.Ioc a b, f x ∈ Set.Icc c d := by
    intro x hx
    exact h_range x (Set.Ioc_subset_Icc_self hx)
  have h_f_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)) :=
    h_f_int.aestronglyMeasurable
  have h_phi_meas : Measurable (Set.indicator (Set.Icc c d) φ) := by
    refine measurable_of_isOpen fun U hU => ?_
    have h_rel : MeasurableSet (Set.Icc c d ∩ φ ⁻¹' U) := by
      have h_open : IsOpen ((Set.Icc c d).domRestrict φ ⁻¹' U) :=
        hU.preimage h_phi_cont.domRestrict
      obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp h_open
      have h_set_eq : Set.Icc c d ∩ φ ⁻¹' U = Set.Icc c d ∩ V := by
        ext x
        constructor
        · intro ⟨hx, hxU⟩
          have : (⟨x, hx⟩ : Set.Icc c d) ∈ Subtype.val ⁻¹' V := by
            rw [hV_eq]; exact hxU
          exact ⟨hx, this⟩
        · intro ⟨hx, hxV⟩
          have : (⟨x, hx⟩ : Set.Icc c d) ∈ (Set.Icc c d).domRestrict φ ⁻¹' U := by
            rw [← hV_eq]; exact hxV
          exact ⟨hx, this⟩
      rw [h_set_eq]
      exact measurableSet_Icc.inter hV_open.measurableSet
    by_cases h0 : (0 : ℝ) ∈ U
    · have h_eq : Set.indicator (Set.Icc c d) φ ⁻¹' U =
          (Set.Icc c d ∩ φ ⁻¹' U) ∪ (Set.Icc c d)ᶜ := by
        ext x
        by_cases hx : x ∈ Set.Icc c d
        · simp [hx]
        · simp [hx, h0]
      rw [h_eq]
      exact h_rel.union measurableSet_Icc.compl
    · have h_eq : Set.indicator (Set.Icc c d) φ ⁻¹' U = Set.Icc c d ∩ φ ⁻¹' U := by
        ext x
        by_cases hx : x ∈ Set.Icc c d
        · simp [hx]
        · simp [hx, h0]
      rw [h_eq]
      exact h_rel
  have h_ind_meas : AEStronglyMeasurable (fun x => Set.indicator (Set.Icc c d) φ (f x))
      (volume.restrict (Set.Ioc a b)) :=
    h_phi_meas.comp_aemeasurable h_f_meas.aemeasurable |>.aestronglyMeasurable
  have h_comp_meas : AEStronglyMeasurable (φ ∘ f) (volume.restrict (Set.Ioc a b)) := by
    refine h_ind_meas.congr ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc ?_
    intro x hx
    exact Set.indicator_of_mem (h_maps x hx) φ
  -- Milestone 4: Establish the a.e. norm bound on `Set.Ioc a b` and conclude integrability.
  have h_comp_bound : ∀ᵐ x ∂(volume.restrict (Set.Ioc a b)), ‖(φ ∘ f) x‖ ≤ K := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc ?_
    intro x hx
    exact h_bound (f x) (h_maps x hx)
  exact IntegrableOn.of_bound measure_Ioc_lt_top h_comp_meas K h_comp_bound

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `continuous_composition_integrability` are jointly
satisfiable by non-constant functions over non-degenerate closed intervals.
-/
lemma continuous_composition_integrability_witness :
    ∃ (f φ : ℝ → ℝ) (a b c d : ℝ),
      a < b ∧
      IntervalIntegrable f volume a b ∧
      (∀ x ∈ Set.Icc a b, f x ∈ Set.Icc c d) ∧
      ContinuousOn φ (Set.Icc c d) ∧
      (Set.Icc a b).Nonempty ∧
      (∃ x₁ ∈ Set.Icc a b, ∃ x₂ ∈ Set.Icc a b, (φ ∘ f) x₁ ≠ (φ ∘ f) x₂) := by
  refine ⟨id, fun u => u ^ 2, 0, 1, 0, 1, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_id.intervalIntegrable 0 1
  · intro x hx
    exact hx
  · exact (continuous_pow 2).continuousOn
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.continuous_composition_integrability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_composition_integrability

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.continuous_composition_integrability_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_composition_integrability_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1
