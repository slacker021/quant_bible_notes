-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.DarbouxIntermediateValue

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation, Chapter 6 - Primitives
# Target: Darboux Obstruction to Antidifferentiation
# Markdown Proof: [[Proof of Darboux Obstruction and Intermediate Value Theorem for Derivatives]]
# Primary Source: Standard Real Analysis (Module 5, Ch. 6, Darboux Obstruction)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.DarbouxObstruction

open QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3

-- Zone 3: Definitions
/-- The Heaviside step function `H(x) = 0` for `x < 0` and `H(x) = 1` for `x ≥ 0`. -/
noncomputable def heaviside (x : ℝ) : ℝ :=
  if x < 0 then 0 else 1

/-- `F` is a primitive (antiderivative) of `f` on `I` if `HasDerivAt F (f x) x` for all `x ∈ I`. -/
def IsPrimitive (F f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x ∈ I, HasDerivAt F (f x) x

-- Zone 4: Helper Lemma (Order-Convexity of Derivative Images)
/--
If `F` is a primitive of `f` on `I` and `J ⊆ I` is an order-connected set (an interval),
then `f '' J` is order-connected (satisfies the intermediate value property).
-/
theorem darboux_obstruction_ordConnected
    {I J : Set ℝ} {F f : ℝ → ℝ}
    (hJ_sub : J ⊆ I)
    (hJ_ord : J.OrdConnected)
    (hprim : IsPrimitive F f I) :
    (f '' J).OrdConnected := by
  refine ⟨?_⟩
  rintro u ⟨a, haJ, rfl⟩ v ⟨b, hbJ, rfl⟩ c ⟨huc, hcv⟩
  by_cases hca : c = f a
  · exact ⟨a, haJ, hca.symm⟩
  by_cases hcb : c = f b
  · exact ⟨b, hbJ, hcb.symm⟩
  have hu_lt_c : f a < c := lt_of_le_of_ne huc (Ne.symm hca)
  have hc_lt_v : c < f b := lt_of_le_of_ne hcv hcb
  rcases lt_trichotomy a b with hab | hab | hba
  · have hsub_J : Set.Icc a b ⊆ J := hJ_ord.out haJ hbJ
    have hdiff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ F x :=
      fun x hx => (hprim x (hJ_sub (hsub_J hx))).differentiableAt
    have hderiv_a : deriv F a = f a := (hprim a (hJ_sub haJ)).deriv
    have hderiv_b : deriv F b = f b := (hprim b (hJ_sub hbJ)).deriv
    have hc_between : (deriv F a < c ∧ c < deriv F b) ∨ (deriv F b < c ∧ c < deriv F a) :=
      Or.inl ⟨hderiv_a ▸ hu_lt_c, hderiv_b ▸ hc_lt_v⟩
    obtain ⟨ξ, hξ_ioo, hξ_eq⟩ := darboux_intermediate_value F a b c hab hdiff hc_between
    have hξ_J : ξ ∈ J := hsub_J (Set.Ioo_subset_Icc_self hξ_ioo)
    exact ⟨ξ, hξ_J, by rw [← (hprim ξ (hJ_sub hξ_J)).deriv, hξ_eq]⟩
  · subst hab
    linarith
  · have hsub_J : Set.Icc b a ⊆ J := hJ_ord.out hbJ haJ
    have hdiff : ∀ x ∈ Set.Icc b a, DifferentiableAt ℝ F x :=
      fun x hx => (hprim x (hJ_sub (hsub_J hx))).differentiableAt
    have hderiv_a : deriv F a = f a := (hprim a (hJ_sub haJ)).deriv
    have hderiv_b : deriv F b = f b := (hprim b (hJ_sub hbJ)).deriv
    have hc_between : (deriv F b < c ∧ c < deriv F a) ∨ (deriv F a < c ∧ c < deriv F b) :=
      Or.inr ⟨hderiv_a ▸ hu_lt_c, hderiv_b ▸ hc_lt_v⟩
    obtain ⟨ξ, hξ_ioo, hξ_eq⟩ := darboux_intermediate_value F b a c hba hdiff hc_between
    have hξ_J : ξ ∈ J := hsub_J (Set.Ioo_subset_Icc_self hξ_ioo)
    exact ⟨ξ, hξ_J, by rw [← (hprim ξ (hJ_sub hξ_J)).deriv, hξ_eq]⟩

-- Zone 5: Primary Target Theorems
/--
**Darboux Obstruction to Antidifferentiation (Connectedness).**
If `f : ℝ → ℝ` admits a primitive `F` on `I`, then `f '' J` is a preconnected subset of `ℝ`
for every subinterval `J ⊆ I`.
-/
theorem darboux_obstruction_isPreconnected
    {I J : Set ℝ} {F f : ℝ → ℝ}
    (hJ_sub : J ⊆ I)
    (hJ_ord : J.OrdConnected)
    (hprim : IsPrimitive F f I) :
    IsPreconnected (f '' J) :=
  (darboux_obstruction_ordConnected hJ_sub hJ_ord hprim).isPreconnected

/--
If `J ⊆ I` is a nonempty subinterval and `f` admits a primitive on `I`, then `f '' J` is
connected in `ℝ`.
-/
theorem darboux_obstruction_isConnected
    {I J : Set ℝ} {F f : ℝ → ℝ}
    (hJ_sub : J ⊆ I)
    (hJ_ord : J.OrdConnected)
    (hJ_ne : J.Nonempty)
    (hprim : IsPrimitive F f I) :
    IsConnected (f '' J) :=
  ⟨hJ_ne.image f, darboux_obstruction_isPreconnected hJ_sub hJ_ord hprim⟩

/--
**Heaviside Obstruction Corollary.**
The Heaviside step function has no primitive on any interval `I` containing points `a < 0 < b`.
-/
theorem heaviside_no_primitive
    {I : Set ℝ} {a b : ℝ}
    (hI_ord : I.OrdConnected)
    (ha : a ∈ I) (hb : b ∈ I)
    (ha_neg : a < 0) (hb_pos : 0 < b) :
    ¬ ∃ F : ℝ → ℝ, IsPrimitive F heaviside I := by
  rintro ⟨F, hprim⟩
  have hord := darboux_obstruction_ordConnected (Set.Subset.refl I) hI_ord hprim
  have h0 : (0 : ℝ) ∈ heaviside '' I := ⟨a, ha, by simp [heaviside, ha_neg]⟩
  have h1 : (1 : ℝ) ∈ heaviside '' I := ⟨b, hb, by simp [heaviside, not_lt.mpr hb_pos.le]⟩
  have hhalf : (1 / 2 : ℝ) ∈ heaviside '' I :=
    hord.out h0 h1 ⟨by norm_num, by norm_num⟩
  rcases hhalf with ⟨x, _, hx⟩
  unfold heaviside at hx
  split_ifs at hx <;> norm_num at hx

-- Zone 6: Non-Vacuity Witness
/-- Concrete witness: `F(x) = x^2 / 2` is a primitive of `f(x) = x` on `Set.univ`,
so `f '' Set.Icc 0 1` is connected. -/
theorem non_vacuity_witness :
    IsPrimitive (fun x : ℝ => x ^ 2 / 2) (fun x : ℝ => x) Set.univ ∧
    IsConnected ((fun x : ℝ => x) '' Set.Icc (0 : ℝ) 1) := by
  have hprim : IsPrimitive (fun x : ℝ => x ^ 2 / 2) (fun x : ℝ => x) Set.univ := by
    intro x _
    have h := (hasDerivAt_pow 2 x).div_const 2
    simpa using h
  refine ⟨hprim, darboux_obstruction_isConnected (Set.subset_univ _)
    Set.ordConnected_Icc ⟨0, Set.left_mem_Icc.mpr (by norm_num)⟩ hprim⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.DarbouxObstruction.darboux_obstruction_isPreconnected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms darboux_obstruction_isPreconnected

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.DarbouxObstruction.heaviside_no_primitive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms heaviside_no_primitive

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.DarbouxObstruction
