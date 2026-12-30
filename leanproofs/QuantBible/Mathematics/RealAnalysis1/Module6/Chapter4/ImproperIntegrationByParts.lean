-- Zone 1: Targeted Imports
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 4
# Target: Integration by Parts for Improper Integrals
# Markdown Proof: [[Proof of Integration by Parts for Improper Integrals]]
# Primary Source: Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Theorem 6.22
  (ISBN: 978-0-07-054235-8)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4

open Filter Topology MeasureTheory intervalIntegral

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes the proper integration by parts identity on a compact subinterval
`[a, B]` contained in `[a, ∞)`.
-/
private lemma proper_ibp_on_Icc
    (a B : ℝ)
    (u v u' v' : ℝ → ℝ)
    (h_aB : a ≤ B)
    (hu_deriv : ∀ x ∈ Set.Ici a, HasDerivAt u (u' x) x)
    (hv_deriv : ∀ x ∈ Set.Ici a, HasDerivAt v (v' x) x)
    (hu'_cont : ContinuousOn u' (Set.Ici a))
    (hv'_cont : ContinuousOn v' (Set.Ici a)) :
    (∫ x in a..B, u x * v' x) =
      (u B * v B - u a * v a) - ∫ x in a..B, u' x * v x := by
  have h_sub : Set.uIcc a B ⊆ Set.Ici a := by
    rw [Set.uIcc_of_le h_aB]
    intro x hx
    exact hx.1
  have hu_d : ∀ x ∈ Set.uIcc a B, HasDerivAt u (u' x) x :=
    fun x hx => hu_deriv x (h_sub hx)
  have hv_d : ∀ x ∈ Set.uIcc a B, HasDerivAt v (v' x) x :=
    fun x hx => hv_deriv x (h_sub hx)
  have hu'_int : IntervalIntegrable u' volume a B :=
    (hu'_cont.mono (Set.Icc_subset_Ici_self)).intervalIntegrable_of_Icc h_aB
  have hv'_int : IntervalIntegrable v' volume a B :=
    (hv'_cont.mono (Set.Icc_subset_Ici_self)).intervalIntegrable_of_Icc h_aB
  exact integral_mul_deriv_eq_deriv_mul hu_d hv_d hu'_int hv'_int

-- Zone 5: Primary Target Theorems
/--
Establishes integration by parts for improper integrals of the first kind on `[a, ∞)`.
If `u, v ∈ C¹[a, ∞)`, `u(x)v(x) → L`, and `∫_a^B u'(x)v(x) dx → I₁` as `B → ∞`, then
`∫_a^B u(x)v'(x) dx → (L - u(a)v(a)) - I₁` as `B → ∞`.
-/
theorem improper_integration_by_parts_infinite
    (a : ℝ)
    (u v u' v' : ℝ → ℝ)
    (L I₁ : ℝ)
    (hu_deriv : ∀ x ∈ Set.Ici a, HasDerivAt u (u' x) x)
    (hv_deriv : ∀ x ∈ Set.Ici a, HasDerivAt v (v' x) x)
    (hu'_cont : ContinuousOn u' (Set.Ici a))
    (hv'_cont : ContinuousOn v' (Set.Ici a))
    (h_prod_lim : Tendsto (fun x => u x * v x) atTop (𝓝 L))
    (h_int_lim : Tendsto (fun B => ∫ x in a..B, u' x * v x) atTop (𝓝 I₁)) :
    Tendsto (fun B => ∫ x in a..B, u x * v' x) atTop (𝓝 ((L - u a * v a) - I₁)) := by
  have h_bdry : Tendsto (fun B => u B * v B - u a * v a) atTop (𝓝 (L - u a * v a)) :=
    h_prod_lim.sub_const (u a * v a)
  have h_rhs :
      Tendsto (fun B => (u B * v B - u a * v a) - ∫ x in a..B, u' x * v x)
        atTop (𝓝 ((L - u a * v a) - I₁)) :=
    h_bdry.sub h_int_lim
  have h_ev :
      (fun B => (u B * v B - u a * v a) - ∫ x in a..B, u' x * v x) =ᶠ[atTop]
        (fun B => ∫ x in a..B, u x * v' x) := by
    filter_upwards [eventually_ge_atTop a] with B h_aB
    exact (proper_ibp_on_Icc a B u v u' v' h_aB hu_deriv hv_deriv hu'_cont hv'_cont).symm
  exact h_rhs.congr' h_ev

/--
Establishes the symmetric equivalence of convergence for improper integration by parts
on `[a, ∞)` whenever the asymptotic boundary limit `lim_{x → ∞} u(x)v(x) = L` exists.
-/
theorem improper_integration_by_parts_iff
    (a : ℝ)
    (u v u' v' : ℝ → ℝ)
    (L : ℝ)
    (hu_deriv : ∀ x ∈ Set.Ici a, HasDerivAt u (u' x) x)
    (hv_deriv : ∀ x ∈ Set.Ici a, HasDerivAt v (v' x) x)
    (hu'_cont : ContinuousOn u' (Set.Ici a))
    (hv'_cont : ContinuousOn v' (Set.Ici a))
    (h_prod_lim : Tendsto (fun x => u x * v x) atTop (𝓝 L)) :
    (∃ I₁ : ℝ, Tendsto (fun B => ∫ x in a..B, u' x * v x) atTop (𝓝 I₁)) ↔
      (∃ I₂ : ℝ, Tendsto (fun B => ∫ x in a..B, u x * v' x) atTop (𝓝 I₂)) := by
  constructor
  · rintro ⟨I₁, hI₁⟩
    exact ⟨(L - u a * v a) - I₁,
      improper_integration_by_parts_infinite a u v u' v' L I₁
        hu_deriv hv_deriv hu'_cont hv'_cont h_prod_lim hI₁⟩
  · rintro ⟨I₂, hI₂⟩
    refine ⟨(L - u a * v a) - I₂, ?_⟩
    have h_bdry : Tendsto (fun B => u B * v B - u a * v a) atTop (𝓝 (L - u a * v a)) :=
      h_prod_lim.sub_const (u a * v a)
    have h_rhs :
        Tendsto (fun B => (u B * v B - u a * v a) - ∫ x in a..B, u x * v' x)
          atTop (𝓝 ((L - u a * v a) - I₂)) :=
      h_bdry.sub hI₂
    have h_ev :
        (fun B => (u B * v B - u a * v a) - ∫ x in a..B, u x * v' x) =ᶠ[atTop]
          (fun B => ∫ x in a..B, u' x * v x) := by
      filter_upwards [eventually_ge_atTop a] with B h_aB
      have h_ibp := proper_ibp_on_Icc a B u v u' v' h_aB hu_deriv hv_deriv hu'_cont hv'_cont
      linarith
    exact h_rhs.congr' h_ev

/--
Establishes integration by parts for improper integrals with a right-endpoint singularity
on `[a, b)`.
-/
theorem improper_integration_by_parts_right
    (a b : ℝ)
    (h_ab : a < b)
    (u v u' v' : ℝ → ℝ)
    (L I₁ : ℝ)
    (hu_deriv : ∀ x ∈ Set.Ico a b, HasDerivAt u (u' x) x)
    (hv_deriv : ∀ x ∈ Set.Ico a b, HasDerivAt v (v' x) x)
    (hu'_cont : ContinuousOn u' (Set.Ico a b))
    (hv'_cont : ContinuousOn v' (Set.Ico a b))
    (h_prod_lim : Tendsto (fun ε => u (b - ε) * v (b - ε)) (𝓝[>] 0) (𝓝 L))
    (h_int_lim : Tendsto (fun ε => ∫ x in a..(b - ε), u' x * v x) (𝓝[>] 0) (𝓝 I₁)) :
    Tendsto (fun ε => ∫ x in a..(b - ε), u x * v' x) (𝓝[>] 0) (𝓝 ((L - u a * v a) - I₁)) := by
  have h_bdry : Tendsto (fun ε => u (b - ε) * v (b - ε) - u a * v a) (𝓝[>] 0)
      (𝓝 (L - u a * v a)) :=
    h_prod_lim.sub_const (u a * v a)
  have h_rhs :
      Tendsto (fun ε => (u (b - ε) * v (b - ε) - u a * v a) - ∫ x in a..(b - ε), u' x * v x)
        (𝓝[>] 0) (𝓝 ((L - u a * v a) - I₁)) :=
    h_bdry.sub h_int_lim
  have h_ev :
      (fun ε => (u (b - ε) * v (b - ε) - u a * v a) - ∫ x in a..(b - ε), u' x * v x) =ᶠ[𝓝[>] 0]
        (fun ε => ∫ x in a..(b - ε), u x * v' x) := by
    have h_lt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < b - a :=
      nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr h_ab))
    filter_upwards [self_mem_nhdsWithin, h_lt] with ε h_pos h_eps_lt
    have h_a_le : a ≤ b - ε := by linarith
    have h_sub_Ico : Set.Icc a (b - ε) ⊆ Set.Ico a b := by
      intro x hx
      exact ⟨hx.1, by linarith [hx.2, show (0 : ℝ) < ε from h_pos]⟩
    have h_sub : Set.uIcc a (b - ε) ⊆ Set.Ico a b := by
      rw [Set.uIcc_of_le h_a_le]
      exact h_sub_Ico
    have hu_d : ∀ x ∈ Set.uIcc a (b - ε), HasDerivAt u (u' x) x :=
      fun x hx => hu_deriv x (h_sub hx)
    have hv_d : ∀ x ∈ Set.uIcc a (b - ε), HasDerivAt v (v' x) x :=
      fun x hx => hv_deriv x (h_sub hx)
    have hu'_int : IntervalIntegrable u' volume a (b - ε) :=
      (hu'_cont.mono h_sub_Ico).intervalIntegrable_of_Icc h_a_le
    have hv'_int : IntervalIntegrable v' volume a (b - ε) :=
      (hv'_cont.mono h_sub_Ico).intervalIntegrable_of_Icc h_a_le
    exact (integral_mul_deriv_eq_deriv_mul hu_d hv_d hu'_int hv'_int).symm
  exact h_rhs.congr' h_ev

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `improper_integration_by_parts_infinite` are jointly
satisfiable by a non-constant pair of functions on `[0, ∞)`.
-/
lemma improper_integration_by_parts_infinite_witness :
    ∃ (a : ℝ) (u v u' v' : ℝ → ℝ) (L I₁ : ℝ),
      (∀ x ∈ Set.Ici a, HasDerivAt u (u' x) x) ∧
      (∀ x ∈ Set.Ici a, HasDerivAt v (v' x) x) ∧
      ContinuousOn u' (Set.Ici a) ∧
      ContinuousOn v' (Set.Ici a) ∧
      Tendsto (fun x => u x * v x) atTop (𝓝 L) ∧
      Tendsto (fun B => ∫ x in a..B, u' x * v x) atTop (𝓝 I₁) ∧
      (Set.Ici a).Nonempty ∧
      v a ≠ v (a + 1) := by
  refine ⟨0, fun _ => 1, fun x => -Real.exp (-x), fun _ => 0, fun x => Real.exp (-x), 0, 0,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    exact hasDerivAt_const x 1
  · intro x _
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      h1.exp
    convert h2.neg using 1
    ring
  · exact continuousOn_const
  · exact (Real.continuous_exp.comp continuous_neg).continuousOn
  · have h_neg : Tendsto (fun x : ℝ => -x) atTop atBot := tendsto_neg_atTop_atBot
    have h_exp : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h_neg
    simpa using h_exp.neg
  · simp
  · exact ⟨0, Set.mem_Ici.mpr le_rfl⟩
  · intro h_eq
    dsimp at h_eq
    have h1 : Real.exp (0 : ℝ) = Real.exp (-1) := by
      rw [Real.exp_zero]
      norm_num at h_eq
      exact h_eq
    have h2 : (0 : ℝ) = -1 := Real.exp_injective h1
    norm_num at h2

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.improper_integration_by_parts_infinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms improper_integration_by_parts_infinite

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.improper_integration_by_parts_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms improper_integration_by_parts_iff

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.improper_integration_by_parts_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms improper_integration_by_parts_right

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.improper_integration_by_parts_infinite_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms improper_integration_by_parts_infinite_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4
