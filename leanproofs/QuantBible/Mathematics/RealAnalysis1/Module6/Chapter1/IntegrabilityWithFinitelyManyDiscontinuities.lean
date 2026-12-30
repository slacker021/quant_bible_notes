import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousOn

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 1
# Target: Theorem: Integrability of Functions with Finitely Many Discontinuities
# Markdown Proof: [[Proof of the Integrability of Functions with Finitely Many Discontinuities]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
  Theorem 6.8 (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The boundedness constant `M > 0`, non-degeneracy `a < b`, and finiteness of the
  discontinuity set within `Set.Icc a b` are exposed atomically. Riemann integrability
  is certified via `IntervalIntegrable f MeasureTheory.volume a b`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
-- Imports placed at top of file per Lean 4.37 syntax requirements.

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1

open MeasureTheory Set

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes that a finite subset of the real line has Lebesgue measure zero.
-/
private lemma finite_measure_zero (D : Set ℝ) (h_fin : D.Finite) :
    volume D = 0 := by
  exact h_fin.measure_zero volume

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that every bounded real-valued function on a non-degenerate compact
interval `[a, b]` with only finitely many discontinuities within `[a, b]` is
integrable on `[a, b]`.
-/
theorem integrability_with_finitely_many_discontinuities
    (f : ℝ → ℝ)
    (a b M : ℝ)
    (h_order : a < b)
    (h_M_pos : 0 < M)
    (h_bdd : ∀ x ∈ Icc a b, |f x| ≤ M)
    (h_disc_fin : ({x ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) x}).Finite) :
    IntervalIntegrable f volume a b := by
  have _ : 0 < M := h_M_pos
  -- Milestone 1: Name the discontinuity set D and its continuous complement E.
  let D : Set ℝ := {x ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) x}
  let E : Set ℝ := Icc a b \ D
  have h_E_meas : MeasurableSet E :=
    measurableSet_Icc.diff h_disc_fin.measurableSet
  have h_D_null : volume D = 0 := finite_measure_zero D h_disc_fin
  -- Milestone 2: f is continuous on E, hence AE strongly measurable on Icc a b.
  have h_cont_E : ContinuousOn f E := by
    intro x hx
    have hx_cont : ContinuousWithinAt f (Icc a b) x := by
      by_contra h_not
      exact hx.2 ⟨hx.1, h_not⟩
    exact hx_cont.mono sdiff_subset
  have h_ae_E : AEStronglyMeasurable f (volume.restrict E) :=
    h_cont_E.aestronglyMeasurable h_E_meas
  have h_ae_Icc : AEStronglyMeasurable f (volume.restrict (Icc a b)) := by
    have h_eq : (E : Set ℝ) =ᵐ[volume] Icc a b := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨?_, ?_⟩
      · have h_sub : E \ Icc a b = ∅ := by
          ext x
          simp [E]
        simp [h_sub]
      · have h_sub : Icc a b \ E ⊆ D := by
          intro x hx
          by_contra hxD
          exact hx.2 ⟨hx.1, hxD⟩
        exact measure_mono_null h_sub h_D_null
    have h_res : volume.restrict (Icc a b) = volume.restrict E :=
      Measure.restrict_congr_set h_eq.symm
    rw [h_res]
    exact h_ae_E
  -- Milestone 3: Bound f by the constant M on the finite-measure set Icc a b.
  have h_const_int : IntegrableOn (fun _ : ℝ => M) (Icc a b) volume :=
    integrableOn_const (by exact measure_Icc_lt_top.ne)
  have h_bound_ae : ∀ᵐ x ∂(volume.restrict (Icc a b)), ‖f x‖ ≤ M := by
    refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
    exact Filter.Eventually.of_forall fun x hx => by
      simpa [Real.norm_eq_abs] using h_bdd x hx
  have h_int_Icc : IntegrableOn f (Icc a b) volume :=
    h_const_int.mono' h_ae_Icc h_bound_ae
  -- Milestone 4: Convert IntegrableOn on Icc a b to IntervalIntegrable on [a, b].
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt h_order)]
  exact h_int_Icc.mono_set Ioc_subset_Icc_self

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `integrability_with_finitely_many_discontinuities`
are jointly satisfiable by a bounded non-constant step function on `[0, 1]` with
one discontinuity at `1/2`.
-/
lemma integrability_with_finitely_many_discontinuities_witness :
    ∃ (f : ℝ → ℝ) (a b M : ℝ),
      a < b ∧
      0 < M ∧
      (∀ x ∈ Icc a b, |f x| ≤ M) ∧
      ({x ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) x}).Finite ∧
      (Icc a b).Nonempty ∧
      (∃ x₁ ∈ Icc a b, ∃ x₂ ∈ Icc a b, f x₁ ≠ f x₂) := by
  let f : ℝ → ℝ := fun x => if x < (1 : ℝ) / 2 then 0 else 1
  refine ⟨f, 0, 1, 1, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro x _
    dsimp [f]
    split_ifs <;> norm_num
  · refine Set.Finite.subset (Set.finite_singleton ((1 : ℝ) / 2)) ?_
    intro x hx
    by_contra h_ne
    have h_not_mem : x ≠ (1 : ℝ) / 2 := by
      simpa [Set.mem_singleton_iff] using h_ne
    apply hx.2
    rcases lt_or_gt_of_ne h_not_mem with hlt | hgt
    · have h_ev : f =ᶠ[nhdsWithin x (Icc 0 1)] fun _ => (0 : ℝ) := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)] with y hy
        have hy_lt : y < (1 : ℝ) / 2 := hy
        exact ite_eq_left hy_lt
      exact (continuousWithinAt_const).congr_of_eventuallyEq h_ev (ite_eq_left hlt)
    · have h_ev : f =ᶠ[nhdsWithin x (Icc 0 1)] fun _ => (1 : ℝ) := by
        have h_mem : Ioi ((1 : ℝ) / 2) ∈ nhds x := isOpen_Ioi.mem_nhds hgt
        filter_upwards [nhdsWithin_le_nhds h_mem] with y hy
        have h_nlt : ¬ y < (1 : ℝ) / 2 := not_lt.mpr (le_of_lt hy)
        exact ite_eq_right h_nlt
      have h_nlt_x : ¬ x < (1 : ℝ) / 2 := not_lt.mpr (le_of_lt hgt)
      exact (continuousWithinAt_const).congr_of_eventuallyEq h_ev (ite_eq_right h_nlt_x)
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num [f]

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.integrability_with_finitely_many_discontinuities' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrability_with_finitely_many_discontinuities

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.integrability_with_finitely_many_discontinuities_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrability_with_finitely_many_discontinuities_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1
