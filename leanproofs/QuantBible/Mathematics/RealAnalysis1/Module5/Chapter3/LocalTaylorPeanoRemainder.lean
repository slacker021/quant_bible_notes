-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.Basic
import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.TaylorCauchyRemainder

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation, Chapter 3 - Mean Value Theorems
# Target: Local Taylor Formula with Peano Remainder
# Markdown Proof: [[Proof of the Local Taylor Formula with Peano Remainder]]
# Primary Source: Standard Real Analysis (Module 5, Ch. 3, Local Taylor Formula, Peano Remainder)
# Signature Fidelity Note: Formalizes the theorem on a non-degenerate open interval `(a, b)`
  containing `x₀`, using `Filter.Tendsto` on `nhdsWithin x₀ {x₀}ᶜ` for the Peano little-`o`
  remainder relation. Reuses `taylorPoly` from `TaylorCauchyRemainder`.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

open scoped BigOperators
open Filter Topology

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3

-- Zone 3: Supporting Definitions
-- Reuses `taylorPoly` from `QuantBible...Chapter3.TaylorCauchyRemainder`.

-- Zone 4: Helper Lemmas
private lemma hasDerivAt_taylorPoly_right (f : ℝ → ℝ) (n : ℕ) (x₀ t : ℝ) :
    HasDerivAt
      (fun u => taylorPoly f (n + 1) x₀ u)
      (taylorPoly (deriv f) n x₀ t)
      t := by
  unfold taylorPoly
  have hsum : HasDerivAt
      (fun u => ∑ k ∈ Finset.range (n + 2),
        (iteratedDeriv k f x₀ / (Nat.factorial k : ℝ)) * (u - x₀) ^ k)
      (∑ k ∈ Finset.range (n + 2),
        if k = 0 then 0 else
          (iteratedDeriv k f x₀ / (Nat.factorial (k - 1) : ℝ)) * (t - x₀) ^ (k - 1))
      t := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    cases k with
    | zero =>
      simp only [pow_zero, mul_one, ↓reduceIte]
      exact hasDerivAt_const t _
    | succ m =>
      have hsub : HasDerivAt (fun u => u - x₀) 1 t := by
        simpa using (hasDerivAt_id t).sub_const x₀
      have hpow : HasDerivAt (fun u => (u - x₀) ^ (m + 1)) ((m + 1 : ℝ) * (t - x₀) ^ m) t := by
        simpa [Nat.cast_add, Nat.cast_one] using hsub.fun_pow (m + 1)
      have hmul := hpow.const_mul (iteratedDeriv (m + 1) f x₀ / (Nat.factorial (m + 1) : ℝ))
      convert hmul using 1
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hfac : (Nat.factorial (m + 1) : ℝ) = (m + 1 : ℝ) * (Nat.factorial m : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hm_pos : (m + 1 : ℝ) ≠ 0 := by positivity
      rw [hfac]
      field_simp [hm_pos]
  convert hsum using 1
  simp [Finset.sum_range_succ', iteratedDeriv_succ']

private lemma iteratedDeriv_deriv_eq (f : ℝ → ℝ) (k : ℕ) :
    iteratedDeriv k (deriv f) = iteratedDeriv (k + 1) f := by
  exact (iteratedDeriv_succ' (n := k) (f := f)).symm

private lemma taylorPoly_self_peano (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    taylorPoly f n x x = f x := by
  unfold taylorPoly
  rw [Finset.sum_eq_single 0]
  · simp [iteratedDeriv_zero]
  · intro k _ hk
    simp [zero_pow hk]
  · intro h
    simp at h

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
**Local Taylor Formula with Peano Remainder.** Let `f : ℝ → ℝ` be defined on a non-degenerate
open interval `(a, b)` containing `x₀`. For every `n ≥ 1`, if for all `k < n`,
`iteratedDeriv k f` is differentiable on `(a, b)`, then the Taylor remainder satisfies
`(f x - taylorPoly f n x₀ x) / (x - x₀)^n → 0` as `x → x₀` (`x ≠ x₀`).
-/
theorem local_taylor_peano_remainder
    (n : ℕ)
    (hn : 1 ≤ n)
    (f : ℝ → ℝ)
    (a b x₀ : ℝ)
    (hx₀ : x₀ ∈ Set.Ioo a b)
    (h_diff : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo a b)) :
    Tendsto
      (fun x => (f x - taylorPoly f n x₀ x) / (x - x₀) ^ n)
      (nhdsWithin x₀ {x₀}ᶜ)
      (nhds 0) := by
  induction n generalizing f with
  | zero =>
    omega
  | succ m ih =>
    cases m with
    | zero =>
      have hf_diff : DifferentiableAt ℝ f x₀ := by
        have h0 := h_diff 0 (by omega)
        rw [iteratedDeriv_zero] at h0
        exact h0.differentiableAt (isOpen_Ioo.mem_nhds hx₀)
      have h_slope : Tendsto (fun x => (f x - f x₀) / (x - x₀)) (nhdsWithin x₀ {x₀}ᶜ)
          (nhds (deriv f x₀)) := by
        have h_sub_tend : Tendsto (fun x => x - x₀) (nhdsWithin x₀ {x₀}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have h_id : Tendsto (fun x : ℝ => x - x₀) (nhds x₀) (nhds 0) := by
              simpa [sub_self] using (tendsto_id.sub (tendsto_const_nhds (x := x₀)) :
                Tendsto (fun x : ℝ => x - x₀) (nhds x₀) (nhds (x₀ - x₀)))
            exact h_id.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with x hx
            exact sub_ne_zero.mpr hx
        simpa [Function.comp_def, add_sub_cancel, div_eq_inv_mul] using
          hf_diff.hasDerivAt.tendsto_slope_zero.comp h_sub_tend
      have h_sub := h_slope.sub_const (deriv f x₀)
      rw [sub_self] at h_sub
      refine h_sub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hdx : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
      simp only [taylorPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, pow_one, mul_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one,
        iteratedDeriv_zero, iteratedDeriv_one]
      field_simp [hdx]
      ring
    | succ k =>
      set m : ℕ := k + 1 with hm_def
      have hm_pos : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h_ih : Tendsto
          (fun x => (deriv f x - taylorPoly (deriv f) m x₀ x) / (x - x₀) ^ m)
          (nhdsWithin x₀ {x₀}ᶜ)
          (nhds 0) := by
        refine ih (by omega) (deriv f) ?_
        intro j hj
        rw [iteratedDeriv_deriv_eq]
        exact h_diff (j + 1) (by omega)
      let r : ℝ → ℝ := fun t => f t - taylorPoly f (m + 1) x₀ t
      let v : ℝ → ℝ := fun t => (t - x₀) ^ (m + 1)
      have hr_x₀ : r x₀ = 0 := by
        dsimp [r]
        rw [taylorPoly_self_peano, sub_self]
      have hv_x₀ : v x₀ = 0 := by
        dsimp [v]
        simp [zero_pow (Nat.succ_ne_zero m)]
      have h_r_deriv : ∀ t ∈ Set.Ioo a b,
          HasDerivAt r (deriv f t - taylorPoly (deriv f) m x₀ t) t := by
        intro t ht
        have hft : DifferentiableAt ℝ f t := by
          have h0 := h_diff 0 (by omega)
          rw [iteratedDeriv_zero] at h0
          exact h0.differentiableAt (isOpen_Ioo.mem_nhds ht)
        exact hft.hasDerivAt.sub (hasDerivAt_taylorPoly_right f m x₀ t)
      have h_v_deriv : ∀ t : ℝ, HasDerivAt v ((m + 1 : ℝ) * (t - x₀) ^ m) t := by
        intro t
        have hsub : HasDerivAt (fun u => u - x₀) 1 t := by
          simpa using (hasDerivAt_id t).sub_const x₀
        simpa [Nat.cast_add, Nat.cast_one] using hsub.fun_pow (m + 1)
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hε' : 0 < (m + 1 : ℝ) * ε := mul_pos (by positivity) hε
      have h_ih_ev : ∀ᶠ t in nhdsWithin x₀ {x₀}ᶜ,
          ‖(deriv f t - taylorPoly (deriv f) m x₀ t) / (t - x₀) ^ m‖ < (m + 1 : ℝ) * ε := by
        have h := Metric.tendsto_nhds.mp h_ih ((m + 1 : ℝ) * ε) hε'
        simpa [dist_zero_right] using h
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ih_ev ⊢
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := h_ih_ev
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.isOpen_iff.mp isOpen_Ioo x₀ hx₀
      refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x hx_dist hx_ne => ?_⟩
      have hx_in : x ∈ Set.Ioo a b := hδ₂ (lt_of_lt_of_le hx_dist (min_le_right _ _))
      have hx_d1 : dist x x₀ < δ₁ := lt_of_lt_of_le hx_dist (min_le_left _ _)
      have h_ratio : ∃ ξ, min x₀ x < ξ ∧ ξ < max x₀ x ∧
          (deriv f ξ - taylorPoly (deriv f) m x₀ ξ) * (v x - v x₀) =
            ((m + 1 : ℝ) * (ξ - x₀) ^ m) * (r x - r x₀) := by
        let G : ℝ → ℝ := fun t => (r x - r x₀) * v t - (v x - v x₀) * r t
        have hG_deriv : ∀ t ∈ Set.Ioo a b,
            HasDerivAt G
              ((r x - r x₀) * ((m + 1 : ℝ) * (t - x₀) ^ m) -
                (v x - v x₀) * (deriv f t - taylorPoly (deriv f) m x₀ t)) t := by
          intro t ht
          exact ((h_v_deriv t).const_mul (r x - r x₀)).sub
            ((h_r_deriv t ht).const_mul (v x - v x₀))
        rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hx_ne) with hlt | hgt
        · have hsub_Ioo : Set.Ioo x x₀ ⊆ Set.Ioo a b := fun t ht =>
            ⟨lt_trans hx_in.1 ht.1, lt_trans ht.2 hx₀.2⟩
          have hsub_Icc : Set.Icc x x₀ ⊆ Set.Ioo a b := fun t ht =>
            ⟨lt_of_lt_of_le hx_in.1 ht.1, lt_of_le_of_lt ht.2 hx₀.2⟩
          have hGc : ContinuousOn G (Set.Icc x x₀) := fun t ht =>
            (hG_deriv t (hsub_Icc ht)).continuousAt.continuousWithinAt
          have hGd : DifferentiableOn ℝ G (Set.Ioo x x₀) := fun t ht =>
            (hG_deriv t (hsub_Ioo ht)).differentiableAt.differentiableWithinAt
          have hGeq : G x = G x₀ := by dsimp [G]; ring
          obtain ⟨ξ, hξ, hξd⟩ := rolles_theorem G x x₀ hlt hGc hGd hGeq
          have hzero := (hG_deriv ξ (hsub_Ioo hξ)).deriv
          rw [hξd] at hzero
          refine ⟨ξ, ?_, ?_, by linarith⟩
          · rw [min_eq_right (le_of_lt hlt)]; exact hξ.1
          · rw [max_eq_left (le_of_lt hlt)]; exact hξ.2
        · have hsub_Ioo : Set.Ioo x₀ x ⊆ Set.Ioo a b := fun t ht =>
            ⟨lt_trans hx₀.1 ht.1, lt_trans ht.2 hx_in.2⟩
          have hsub_Icc : Set.Icc x₀ x ⊆ Set.Ioo a b := fun t ht =>
            ⟨lt_of_lt_of_le hx₀.1 ht.1, lt_of_le_of_lt ht.2 hx_in.2⟩
          have hGc : ContinuousOn G (Set.Icc x₀ x) := fun t ht =>
            (hG_deriv t (hsub_Icc ht)).continuousAt.continuousWithinAt
          have hGd : DifferentiableOn ℝ G (Set.Ioo x₀ x) := fun t ht =>
            (hG_deriv t (hsub_Ioo ht)).differentiableAt.differentiableWithinAt
          have hGeq : G x₀ = G x := by dsimp [G]; ring
          obtain ⟨ξ, hξ, hξd⟩ := rolles_theorem G x₀ x hgt hGc hGd hGeq
          have hzero := (hG_deriv ξ (hsub_Ioo hξ)).deriv
          rw [hξd] at hzero
          refine ⟨ξ, ?_, ?_, by linarith⟩
          · rw [min_eq_left (le_of_lt hgt)]; exact hξ.1
          · rw [max_eq_right (le_of_lt hgt)]; exact hξ.2
      obtain ⟨ξ, hξ_lo, hξ_hi, hξ_eq⟩ := h_ratio
      rw [hr_x₀, hv_x₀, sub_zero, sub_zero] at hξ_eq
      have hξ_ne : ξ ≠ x₀ := by
        intro h
        subst h
        rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hx_ne) with hlt | hgt
        · rw [max_eq_left (le_of_lt hlt)] at hξ_hi; linarith
        · rw [min_eq_left (le_of_lt hgt)] at hξ_lo; linarith
      have hξ_dist : dist ξ x₀ < δ₁ := by
        have hlt_abs : |ξ - x₀| < |x - x₀| := by
          rw [abs_lt]
          rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hx_ne) with hlt | hgt
          · rw [min_eq_right (le_of_lt hlt)] at hξ_lo
            rw [max_eq_left (le_of_lt hlt)] at hξ_hi
            rw [abs_of_neg (sub_neg.mpr hlt)]
            constructor <;> linarith
          · rw [min_eq_left (le_of_lt hgt)] at hξ_lo
            rw [max_eq_right (le_of_lt hgt)] at hξ_hi
            rw [abs_of_pos (sub_pos.mpr hgt)]
            constructor <;> linarith
        calc dist ξ x₀ = |ξ - x₀| := Real.dist_eq ξ x₀
          _ < |x - x₀| := hlt_abs
          _ = dist x x₀ := (Real.dist_eq x x₀).symm
          _ < δ₁ := hx_d1
      have h_bound := hδ₁ hξ_dist (Set.mem_compl_singleton_iff.mpr hξ_ne)
      have hvx_ne : (x - x₀) ^ (m + 1) ≠ 0 :=
        pow_ne_zero _ (sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hx_ne))
      have hvξ_ne : (ξ - x₀) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hξ_ne)
      have h_quot : r x / (x - x₀) ^ (m + 1) =
          ((deriv f ξ - taylorPoly (deriv f) m x₀ ξ) / (ξ - x₀) ^ m) / (m + 1 : ℝ) := by
        dsimp [v] at hξ_eq
        field_simp [hvx_ne, hvξ_ne, hm_ne]
        linarith
      rw [dist_zero_right]
      change ‖r x / (x - x₀) ^ (m + 1)‖ < ε
      rw [h_quot, norm_div, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (m + 1 : ℝ))]
      have h_m1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      exact (div_lt_iff₀ h_m1_pos).mpr (by linarith)

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `local_taylor_peano_remainder` are jointly satisfiable on `(-1, 1)`
with `x₀ = 0`, `n = 2`, and the non-constant cubic function `f x = x ^ 3`.
-/
lemma local_taylor_peano_remainder_witness :
    ∃ (n : ℕ) (f : ℝ → ℝ) (a b x₀ : ℝ),
      1 ≤ n ∧
      x₀ ∈ Set.Ioo a b ∧
      (∀ k < n, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo a b)) := by
  refine ⟨2, fun x => x ^ 3, -1, 1, 0, by omega, by norm_num, ?_⟩
  intro k _
  have hcd : ContDiff ℝ ⊤ (fun x : ℝ => x ^ 3) := contDiff_id.pow 3
  exact (hcd.differentiable_iteratedDeriv k (by simp)).differentiableOn

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.local_taylor_peano_remainder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms local_taylor_peano_remainder

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.local_taylor_peano_remainder_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms local_taylor_peano_remainder_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3
