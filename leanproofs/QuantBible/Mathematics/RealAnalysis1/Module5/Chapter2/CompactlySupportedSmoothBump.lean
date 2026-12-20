-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 2 - Derivatives and Algebraic Operations
# Target: Existence of Compactly Supported Smooth Bump Functions
# Markdown Proof: [[Proof of Existence of Compactly Supported Smooth Bump Functions]]
# Primary Source: Quant Bible Real Analysis 1, Module 5, Chapter 2
# Signature Fidelity Note:
  `smoothBump (x : ℝ) : ℝ := if |x| < 1 then Real.exp (-1 / (1 + x) ^ 2 - 1 / (1 - x) ^ 2) else 0`
  directly mirrors the Markdown definition $\Psi(x) = \exp(-1/(1+x)^2 - 1/(1-x)^2)$ for $|x| < 1$
  and $0$ otherwise. We prove `ContDiff ℝ ⊤ smoothBump` and `tsupport smoothBump = Set.Icc (-1) 1`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2

-- Zone 3: Definitions
/--
The compactly supported smooth bump function on `[-1, 1]`:
`Ψ(x) = exp (-1/(1+x)^2 - 1/(1-x)^2)` for `|x| < 1`, and `0` otherwise.
-/
noncomputable def smoothBump (x : ℝ) : ℝ :=
  if |x| < 1 then Real.exp (-1 / (1 + x) ^ 2 - 1 / (1 - x) ^ 2) else 0

-- Zone 4: Auxiliary Smoothness Lemma for `t ↦ if 0 < t then exp (-t⁻²) else 0`
private noncomputable def expNegInvSqGlue (t : ℝ) : ℝ :=
  if 0 < t then Real.exp (-(t ^ 2)⁻¹) else 0

private lemma expNegInvSqGlue_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    expNegInvSqGlue t = 0 := by
  simp [expNegInvSqGlue, not_lt.mpr ht]

private lemma expNegInvSqGlue_eq_exp_of_pos {t : ℝ} (ht : 0 < t) :
    expNegInvSqGlue t = Real.exp (-(t ^ 2)⁻¹) := by
  simp [expNegInvSqGlue, ht]

private lemma smoothBump_eq_mul (x : ℝ) :
    smoothBump x = expNegInvSqGlue (1 + x) * expNegInvSqGlue (1 - x) := by
  by_cases hx : |x| < 1
  · have h1 : 0 < 1 + x := by linarith [(abs_lt.mp hx).1]
    have h2 : 0 < 1 - x := by linarith [(abs_lt.mp hx).2]
    simp only [smoothBump, hx, ↓reduceIte,
      expNegInvSqGlue_eq_exp_of_pos h1, expNegInvSqGlue_eq_exp_of_pos h2, ← Real.exp_add]
    congr 1
    ring
  · have hle : 1 ≤ |x| := le_of_not_gt hx
    have h_or : 1 + x ≤ 0 ∨ 1 - x ≤ 0 := by
      rcases le_abs.mp hle with h | h
      · right; linarith
      · left; linarith
    simp only [smoothBump, hx, ↓reduceIte]
    rcases h_or with h1 | h2
    · rw [expNegInvSqGlue_eq_zero_of_nonpos h1, zero_mul]
    · rw [expNegInvSqGlue_eq_zero_of_nonpos h2, mul_zero]

/--
For every `n : ℕ`, `t ↦ (t⁻¹)^n * exp (-t⁻²)` tends to `0` as `t → 0⁺`.
-/
private lemma tendsto_inv_pow_mul_exp_neg_inv_sq (n : ℕ) :
    Filter.Tendsto (fun t : ℝ => t⁻¹ ^ n * Real.exp (-(t ^ 2)⁻¹))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h1 : Filter.Tendsto (fun u : ℝ => u ^ n * Real.exp (-u)) Filter.atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  have h2 : Filter.Tendsto (fun t : ℝ => (t ^ 2)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have hsq : Filter.Tendsto (fun t : ℝ => t ^ 2) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using (continuous_pow 2).tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sq_pos_of_pos (show 0 < t from ht)
    exact tendsto_inv_nhdsGT_zero.comp hsq
  have h3 : Filter.Tendsto (fun t : ℝ => ((t ^ 2)⁻¹) ^ n * Real.exp (-(t ^ 2)⁻¹))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := h1.comp h2
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (show (0 : ℝ) ∈ Set.Iio 1 by norm_num))] with t ht ht1
  have ht_pos : 0 < t := ht
  have h_inv_ge : 1 ≤ t⁻¹ := one_le_inv₀ ht_pos |>.mpr (le_of_lt ht1)
  have h_sq_ge : t⁻¹ ≤ (t ^ 2)⁻¹ := by
    rw [← inv_pow]
    nlinarith [sq_nonneg t⁻¹]
  have h_pow_le : t⁻¹ ^ n ≤ ((t ^ 2)⁻¹) ^ n :=
    pow_le_pow_left₀ (by positivity) h_sq_ge n
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right h_pow_le (Real.exp_pos _).le

/--
For any polynomial `p`, `t ↦ p.eval t⁻¹ * exp (-t⁻²)` tends to `0` as `t → 0⁺`.
-/
private lemma tendsto_poly_inv_mul_exp_neg_inv_sq (p : Polynomial ℝ) :
    Filter.Tendsto (fun t : ℝ => p.eval t⁻¹ * Real.exp (-(t ^ 2)⁻¹))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : (fun t : ℝ => (p + q).eval t⁻¹ * Real.exp (-(t ^ 2)⁻¹)) =
        (fun t : ℝ => p.eval t⁻¹ * Real.exp (-(t ^ 2)⁻¹) + q.eval t⁻¹ * Real.exp (-(t ^ 2)⁻¹)) := by
      funext t; simp [Polynomial.eval_add, add_mul]
    rw [h]
    simpa using hp.add hq
  | monomial k a =>
    have h : (fun t : ℝ => (Polynomial.monomial k a).eval t⁻¹ * Real.exp (-(t ^ 2)⁻¹)) =
        (fun t : ℝ => a * (t⁻¹ ^ k * Real.exp (-(t ^ 2)⁻¹))) := by
      funext t; simp [Polynomial.eval_monomial, mul_assoc]
    rw [h]
    simpa using (tendsto_inv_pow_mul_exp_neg_inv_sq k).const_mul a

/--
For any polynomial `p`, `t ↦ if 0 < t then p.eval t⁻¹ * exp (-t⁻²) else 0` is `C^∞` on `ℝ`.
-/
private lemma contDiff_poly_expNegInvSqGlue :
    ∀ (n : ℕ) (p : Polynomial ℝ),
      ContDiff ℝ n (fun t : ℝ => if 0 < t then p.eval t⁻¹ * Real.exp (-(t ^ 2)⁻¹) else 0) := by
  intro n
  induction n with
  | zero =>
    intro p
    rw [Nat.cast_zero, contDiff_zero]
    rw [continuous_iff_continuousAt]
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have h_ev : (fun x : ℝ => if 0 < x then p.eval x⁻¹ * Real.exp (-(x ^ 2)⁻¹) else 0)
          =ᶠ[nhds t] (fun _ => (0 : ℝ)) := by
        filter_upwards [isOpen_Iio.mem_nhds (show t ∈ Set.Iio 0 from ht)] with x hx
        have hlt : x < 0 := hx
        simp [not_lt.mpr (le_of_lt hlt)]
      exact continuousAt_const.congr h_ev.symm
    · rw [ContinuousAt]
      simp only [lt_self_iff_false, ↓reduceIte]
      have h_left : Filter.Tendsto
          (fun x : ℝ => if 0 < x then p.eval x⁻¹ * Real.exp (-(x ^ 2)⁻¹) else 0)
          (nhdsWithin 0 (Set.Iic 0)) (nhds 0) := by
        have h_ev : (fun x : ℝ => if 0 < x then p.eval x⁻¹ * Real.exp (-(x ^ 2)⁻¹) else 0)
            =ᶠ[nhdsWithin 0 (Set.Iic 0)] (fun _ => (0 : ℝ)) := by
          filter_upwards [self_mem_nhdsWithin] with x hx
          have hle : x ≤ 0 := hx
          simp [not_lt.mpr hle]
        exact tendsto_const_nhds.congr' h_ev.symm
      have h_right : Filter.Tendsto
          (fun x : ℝ => if 0 < x then p.eval x⁻¹ * Real.exp (-(x ^ 2)⁻¹) else 0)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h_ev : (fun x : ℝ => if 0 < x then p.eval x⁻¹ * Real.exp (-(x ^ 2)⁻¹) else 0)
            =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
            (fun x : ℝ => p.eval x⁻¹ * Real.exp (-(x ^ 2)⁻¹)) := by
          filter_upwards [self_mem_nhdsWithin] with x hx
          have hpos : 0 < x := hx
          simp [hpos]
        exact (tendsto_poly_inv_mul_exp_neg_inv_sq p).congr' h_ev.symm
      have h_union : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 := by
        ext x; exact ⟨fun _ => le_or_gt x 0, fun _ => trivial⟩
      have h_sup : Filter.Tendsto
          (fun x : ℝ => if 0 < x then p.eval x⁻¹ * Real.exp (-(x ^ 2)⁻¹) else 0)
          (nhdsWithin 0 (Set.Iic 0) ⊔ nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        Filter.tendsto_sup.mpr ⟨h_left, h_right⟩
      have h_eq : nhdsWithin (0 : ℝ) (Set.Iic 0) ⊔ nhdsWithin 0 (Set.Ioi 0) = nhds 0 := by
        rw [← nhdsWithin_union, ← h_union, nhdsWithin_univ]
      exact h_eq ▸ h_sup
    · have h_ev : (fun x : ℝ => if 0 < x then p.eval x⁻¹ * Real.exp (-(x ^ 2)⁻¹) else 0)
          =ᶠ[nhds t] (fun x : ℝ => p.eval x⁻¹ * Real.exp (-(x ^ 2)⁻¹)) := by
        filter_upwards [isOpen_Ioi.mem_nhds (show t ∈ Set.Ioi 0 from ht)] with x hx
        have hpos : 0 < x := hx
        simp [hpos]
      have ht_ne : t ≠ 0 := ne_of_gt ht
      have h_cont : ContinuousAt (fun x : ℝ => p.eval x⁻¹ * Real.exp (-(x ^ 2)⁻¹)) t :=
        ((p.hasDerivAt t⁻¹).continuousAt.comp (continuousAt_inv₀ ht_ne)).mul
          (Real.continuous_exp.continuousAt.comp
            (((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 ht_ne)).neg))
      exact h_cont.congr h_ev.symm
  | succ n ih =>
    intro p
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    let q : Polynomial ℝ := -(Polynomial.X ^ 2 * p.derivative) + 2 * Polynomial.X ^ 3 * p
    have h_deriv : ∀ t : ℝ,
        HasDerivAt (fun x : ℝ => if 0 < x then p.eval x⁻¹ * Real.exp (-(x ^ 2)⁻¹) else 0)
          (if 0 < t then q.eval t⁻¹ * Real.exp (-(t ^ 2)⁻¹) else 0) t := by
      intro t
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · have h_ev : (fun x : ℝ => if 0 < x then p.eval x⁻¹ * Real.exp (-(x ^ 2)⁻¹) else 0)
            =ᶠ[nhds t] (fun _ => (0 : ℝ)) := by
          filter_upwards [isOpen_Iio.mem_nhds (show t ∈ Set.Iio 0 from ht)] with x hx
          have hlt : x < 0 := hx
          simp [not_lt.mpr (le_of_lt hlt)]
        simp only [not_lt.mpr (le_of_lt ht), ↓reduceIte]
        exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h_ev
      · simp only [lt_self_iff_false, ↓reduceIte]
        rw [hasDerivAt_iff_tendsto_slope]
        have h_left : Filter.Tendsto
            (slope (fun x : ℝ => if 0 < x then p.eval x⁻¹ * Real.exp (-(x ^ 2)⁻¹) else 0) 0)
            (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
          have h_ev : slope (fun x : ℝ => if 0 < x then p.eval x⁻¹ * Real.exp (-(x ^ 2)⁻¹) else 0) 0
              =ᶠ[nhdsWithin 0 (Set.Iio 0)] (fun _ => (0 : ℝ)) := by
            filter_upwards [self_mem_nhdsWithin] with x hx
            have hlt : x < 0 := hx
            simp [slope_def_field, not_lt.mpr (le_of_lt hlt)]
          exact tendsto_const_nhds.congr' h_ev.symm
        have h_right : Filter.Tendsto
            (slope (fun x : ℝ => if 0 < x then p.eval x⁻¹ * Real.exp (-(x ^ 2)⁻¹) else 0) 0)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have h_ev : slope (fun x : ℝ => if 0 < x then p.eval x⁻¹ * Real.exp (-(x ^ 2)⁻¹) else 0) 0
              =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
              (fun x : ℝ => (Polynomial.X * p).eval x⁻¹ * Real.exp (-(x ^ 2)⁻¹)) := by
            filter_upwards [self_mem_nhdsWithin] with x hx
            have hpos : 0 < x := hx
            simp only [slope_def_field, hpos, ↓reduceIte, lt_self_iff_false, sub_zero,
              Polynomial.eval_mul, Polynomial.eval_X]
            ring
          exact (tendsto_poly_inv_mul_exp_neg_inv_sq (Polynomial.X * p)).congr' h_ev.symm
        have h_union : ({(0 : ℝ)}ᶜ : Set ℝ) = Set.Iio 0 ∪ Set.Ioi 0 := by
          ext x
          exact ⟨fun hx => lt_or_gt_of_ne hx, fun hx => by
            rcases hx with h | h
            · exact ne_of_lt h
            · exact ne_of_gt h⟩
        rw [h_union, nhdsWithin_union, Filter.tendsto_sup]
        exact ⟨h_left, h_right⟩
      · have h_ev : (fun x : ℝ => if 0 < x then p.eval x⁻¹ * Real.exp (-(x ^ 2)⁻¹) else 0)
            =ᶠ[nhds t] (fun x : ℝ => p.eval x⁻¹ * Real.exp (-(x ^ 2)⁻¹)) := by
          filter_upwards [isOpen_Ioi.mem_nhds (show t ∈ Set.Ioi 0 from ht)] with x hx
          have hpos : 0 < x := hx
          simp [hpos]
        have ht_ne : t ≠ 0 := ne_of_gt ht
        have h_inv : HasDerivAt (fun x : ℝ => x⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht_ne
        have h_p : HasDerivAt (fun x : ℝ => p.eval x⁻¹)
            (p.derivative.eval t⁻¹ * (-(t ^ 2)⁻¹)) t :=
          p.hasDerivAt t⁻¹ |>.comp t h_inv
        have h_exp : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2)⁻¹))
            (Real.exp (-(t ^ 2)⁻¹) * (2 * (t ^ 3)⁻¹)) t := by
          have h_sq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
            simpa using hasDerivAt_pow 2 t
          have h_neg_inv : HasDerivAt (fun x : ℝ => -(x ^ 2)⁻¹) (2 * (t ^ 3)⁻¹) t := by
            have := (h_sq.inv (pow_ne_zero 2 ht_ne)).neg
            convert this using 1
            field_simp [ht_ne]
          exact h_neg_inv.exp
        have h_prod := h_p.mul h_exp
        simp only [ht, ↓reduceIte]
        have h_eq_val :
            p.derivative.eval t⁻¹ * -(t ^ 2)⁻¹ * Real.exp (-(t ^ 2)⁻¹) +
            p.eval t⁻¹ * (Real.exp (-(t ^ 2)⁻¹) * (2 * (t ^ 3)⁻¹)) =
            q.eval t⁻¹ * Real.exp (-(t ^ 2)⁻¹) := by
          simp only [q, Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
          field_simp [ht_ne]
        rw [h_eq_val] at h_prod
        exact h_prod.congr_of_eventuallyEq h_ev
    refine ⟨fun t => (h_deriv t).differentiableAt, by simp, ?_⟩
    have h_deriv_eq :
        deriv (fun x : ℝ => if 0 < x then p.eval x⁻¹ * Real.exp (-(x ^ 2)⁻¹) else 0) =
        (fun t : ℝ => if 0 < t then q.eval t⁻¹ * Real.exp (-(t ^ 2)⁻¹) else 0) :=
      funext fun t => (h_deriv t).deriv
    rw [h_deriv_eq]
    exact ih q

/--
`expNegInvSqGlue` is infinitely differentiable (`C^∞`) on `ℝ`.
-/
private lemma contDiff_expNegInvSqGlue : ContDiff ℝ (⊤ : ℕ∞) expNegInvSqGlue := by
  rw [contDiff_infty]
  intro n
  have h := contDiff_poly_expNegInvSqGlue n 1
  simp only [Polynomial.eval_one, one_mul] at h
  exact h

-- Zone 5: Primary Target Theorems
/--
The compactly supported bump function `smoothBump` is infinitely differentiable (`C^∞`) on `ℝ`.
-/
theorem smoothBump_contDiff : ContDiff ℝ (⊤ : ℕ∞) smoothBump := by
  have h_eq : smoothBump = fun x => expNegInvSqGlue (1 + x) * expNegInvSqGlue (1 - x) :=
    funext smoothBump_eq_mul
  rw [h_eq]
  exact (contDiff_expNegInvSqGlue.comp (contDiff_const.add contDiff_id)).mul
    (contDiff_expNegInvSqGlue.comp (contDiff_const.sub contDiff_id))

/--
The open support `{x | smoothBump x ≠ 0}` is the open interval `(-1, 1)`.
-/
theorem smoothBump_support : Function.support smoothBump = Set.Ioo (-1) 1 := by
  ext x
  simp only [Function.mem_support, smoothBump, Set.mem_Ioo]
  by_cases hx : |x| < 1
  · simp only [hx, ↓reduceIte, ne_eq, Real.exp_ne_zero, not_false_eq_true, true_iff]
    exact abs_lt.mp hx
  · simp only [hx, ↓reduceIte, ne_eq, not_true_eq_false, false_iff]
    intro h
    exact hx (abs_lt.mpr h)

/--
The topological support `tsupport smoothBump` is the closed interval `[-1, 1]`.
-/
theorem smoothBump_tsupport : tsupport smoothBump = Set.Icc (-1) 1 := by
  unfold tsupport
  rw [smoothBump_support, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that `smoothBump` is genuinely nontrivial: strictly positive at `0`,
smooth everywhere, and vanishes outside `(-1, 1)`.
-/
lemma smoothBump_witness :
    ContDiff ℝ (⊤ : ℕ∞) smoothBump ∧
    tsupport smoothBump = Set.Icc (-1) 1 ∧
    0 < smoothBump 0 ∧
    smoothBump 1 = 0 ∧
    smoothBump (-1) = 0 := by
  refine ⟨smoothBump_contDiff, smoothBump_tsupport, ?_, ?_, ?_⟩
  · simp [smoothBump, Real.exp_pos]
  · simp [smoothBump]
  · simp [smoothBump]

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.smoothBump_contDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smoothBump_contDiff

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.smoothBump_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smoothBump_support

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.smoothBump_tsupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smoothBump_tsupport

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.smoothBump_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smoothBump_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2
