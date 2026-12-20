import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.UniquenessOfPrimitives

/-!
# Verification Checks for `UniquenessOfPrimitives`

1. Axiom checks via `#guard_msgs in #print axioms`.
2. Sensitivity counterexample showing connectedness is necessary on `(-1, 0) ∪ (0, 1)`.
3. `fail_if_success` smoke test rejecting the false global uniqueness claim on a disconnected domain.
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.Checks.UniquenessOfPrimitivesCheck

open QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.UniquenessOfPrimitives

/-! ### Axiom Checks -/

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.UniquenessOfPrimitives.uniqueness_of_primitives' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms uniqueness_of_primitives

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.UniquenessOfPrimitives.uniqueness_of_primitives_union' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms uniqueness_of_primitives_union

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.UniquenessOfPrimitives.uniqueness_of_primitives_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms uniqueness_of_primitives_witness

/-! ### Sensitivity Counterexample: Disconnected Domain `(-1, 0) ∪ (0, 1)` -/

/-- On the disconnected open set `E = (-1, 0) ∪ (0, 1)`, the step function
`F₁(x) = if x < 0 then 0 else 1` and `F₂(x) = 0` are both primitives of `f(x) = 0`,
yet there is no single constant `C : ℝ` with `F₁ x - F₂ x = C` for all `x ∈ E`. -/
theorem counterexample_disconnected_domain :
    let E : Set ℝ := Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1
    let f : ℝ → ℝ := fun _ => 0
    let F₁ : ℝ → ℝ := fun x => if x < 0 then 0 else 1
    let F₂ : ℝ → ℝ := fun _ => 0
    IsPrimitiveOn f F₁ E ∧ IsPrimitiveOn f F₂ E ∧
      ¬ ∃ C : ℝ, ∀ x ∈ E, F₁ x - F₂ x = C := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases hx with hxL | hxR
    · have hnhds : Set.Ioo (-1 : ℝ) 0 ∈ nhds x := IsOpen.mem_nhds isOpen_Ioo hxL
      have heq : (fun y : ℝ => if y < 0 then (0 : ℝ) else 1) =ᶠ[nhds x] fun _ => (0 : ℝ) :=
        Filter.mem_of_superset hnhds fun y hy => if_pos hy.2
      exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq).hasDerivWithinAt
    · have hnhds : Set.Ioo (0 : ℝ) 1 ∈ nhds x := IsOpen.mem_nhds isOpen_Ioo hxR
      have heq : (fun y : ℝ => if y < 0 then (0 : ℝ) else 1) =ᶠ[nhds x] fun _ => (1 : ℝ) :=
        Filter.mem_of_superset hnhds fun y hy => if_neg (not_lt.mpr (le_of_lt hy.1))
      exact ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq heq).hasDerivWithinAt
  · intro x _
    exact (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt
  · rintro ⟨C, hC⟩
    have hL : (if (-1 / 2 : ℝ) < 0 then (0 : ℝ) else 1) - 0 = C :=
      hC (-1 / 2) (Set.mem_union_left _ ⟨by norm_num, by norm_num⟩)
    have hR : (if (1 / 2 : ℝ) < 0 then (0 : ℝ) else 1) - 0 = C :=
      hC (1 / 2) (Set.mem_union_right _ ⟨by norm_num, by norm_num⟩)
    have hL' : (0 : ℝ) = C := by
      have : (if (-1 / 2 : ℝ) < 0 then (0 : ℝ) else 1) = 0 := if_pos (by norm_num)
      linarith
    have hR' : (1 : ℝ) = C := by
      have : (if (1 / 2 : ℝ) < 0 then (0 : ℝ) else 1) = 1 := if_neg (by norm_num)
      linarith
    linarith

/-! ### Smoke Test: False Uniqueness Without Connectedness -/

example :
    ¬ ∀ (E : Set ℝ) (f F₁ F₂ : ℝ → ℝ),
      E.Nonempty → IsPrimitiveOn f F₁ E → IsPrimitiveOn f F₂ E →
      ∃ C : ℝ, ∀ x ∈ E, F₁ x - F₂ x = C := by
  fail_if_success (have : (0 : ℝ) = 1 := by norm_num)
  intro h
  exact counterexample_disconnected_domain.2.2
    (h _ _ _ _ ⟨-1 / 2, Set.mem_union_left _ ⟨by norm_num, by norm_num⟩⟩
      counterexample_disconnected_domain.1 counterexample_disconnected_domain.2.1)

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.Checks.UniquenessOfPrimitivesCheck
