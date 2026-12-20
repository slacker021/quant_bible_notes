-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.Order.Basic
import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.TaylorCauchyRemainder

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation, Chapter 3 - Mean Value Theorems
# Target: Asymptotic Limit of the Taylor Intermediate Fraction
# Markdown Proof: [[Proof of the Asymptotic Limit of the Taylor Intermediate Fraction]]
# Primary Source: Standard Real Analysis (Module 5, Ch. 3, Asymptotic Limit of the Taylor Intermediate Fraction)
# Signature Fidelity Note: Mirrors the Markdown statement block for `f ∈ C^{n+2}(x₀ - δ, x₀ + δ)`
  with `f^{(n+2)}(x₀) ≠ 0` and any intermediate fraction function `θ : ℝ → ℝ` satisfying the
  `n`-th order Lagrange remainder identity on `(x₀ - δ, x₀ + δ) \ {x₀}` with `θ x ∈ (0, 1)`.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

open scoped Topology
open Filter

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3

-- Zone 3: Supporting Definitions
-- Reuses `taylorPoly` from `QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.TaylorCauchyRemainder`.

-- Zone 4: Helper Lemmas
private lemma taylorPoly_succ (f : ℝ → ℝ) (n : ℕ) (x₀ x : ℝ) :
    taylorPoly f (n + 1) x₀ x =
      taylorPoly f n x₀ x +
        (iteratedDeriv (n + 1) f x₀ / (Nat.factorial (n + 1) : ℝ)) * (x - x₀) ^ (n + 1) := by
  unfold taylorPoly
  exact Finset.sum_range_succ _ (n + 1)

private lemma hasDerivAt_taylor_term' (f : ℝ → ℝ) (x t : ℝ) (k : ℕ)
    (hd : DifferentiableAt ℝ (iteratedDeriv k f) t) :
    HasDerivAt
      (fun u => (iteratedDeriv k f u / (Nat.factorial k : ℝ)) * (x - u) ^ k)
      ((iteratedDeriv (k + 1) f t / (Nat.factorial k : ℝ)) * (x - t) ^ k -
        if k = 0 then 0 else
          (iteratedDeriv k f t / (Nat.factorial (k - 1) : ℝ)) * (x - t) ^ (k - 1))
      t := by
  have hf_k : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
    rw [iteratedDeriv_succ]
    exact hd.hasDerivAt
  have h1 : HasDerivAt (fun u => iteratedDeriv k f u / (Nat.factorial k : ℝ))
      (iteratedDeriv (k + 1) f t / (Nat.factorial k : ℝ)) t :=
    hf_k.div_const (Nat.factorial k : ℝ)
  have hsub : HasDerivAt (fun u => x - u) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub x
  cases k with
  | zero =>
    simpa using h1
  | succ m =>
    have hpow : HasDerivAt (fun u => (x - u) ^ (m + 1))
        ((m + 1 : ℝ) * (x - t) ^ m * (-1)) t := by
      simpa [Nat.cast_add, Nat.cast_one] using hsub.fun_pow (m + 1)
    have hmul := h1.mul hpow
    convert hmul using 1
    have hfac : (Nat.factorial (m + 1) : ℝ) = (m + 1 : ℝ) * (Nat.factorial m : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hm_pos : (m + 1 : ℝ) ≠ 0 := by positivity
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [hfac]
    field_simp [hm_pos]
    ring

private lemma hasDerivAt_taylorPoly_left' (f : ℝ → ℝ) (n : ℕ) (x t : ℝ)
    (hd : ∀ k ≤ n, DifferentiableAt ℝ (iteratedDeriv k f) t) :
    HasDerivAt
      (fun u => taylorPoly f n u x)
      ((iteratedDeriv (n + 1) f t / (Nat.factorial n : ℝ)) * (x - t) ^ n)
      t := by
  unfold taylorPoly
  have hsum : HasDerivAt
      (fun u => ∑ k ∈ Finset.range (n + 1),
        (iteratedDeriv k f u / (Nat.factorial k : ℝ)) * (x - u) ^ k)
      (∑ k ∈ Finset.range (n + 1),
        ((iteratedDeriv (k + 1) f t / (Nat.factorial k : ℝ)) * (x - t) ^ k -
          if k = 0 then 0 else
            (iteratedDeriv k f t / (Nat.factorial (k - 1) : ℝ)) * (x - t) ^ (k - 1)))
      t :=
    HasDerivAt.fun_sum fun k hk =>
      hasDerivAt_taylor_term' f x t k (hd k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  convert hsum using 1
  clear hsum hd
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    ring

private lemma taylorPoly_self' (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    taylorPoly f n x x = f x := by
  unfold taylorPoly
  rw [Finset.sum_eq_single 0]
  · simp [iteratedDeriv_zero]
  · intro k _ hk
    simp [zero_pow hk]
  · intro h
    simp at h

private lemma continuousAt_iteratedDeriv_of_contDiffOn
    {f : ℝ → ℝ} {s : Set ℝ} {m k : ℕ} {t : ℝ}
    (hs : IsOpen s) (ht : t ∈ s)
    (hcd : ContDiffOn ℝ (m : ℕ) f s) (hk : k ≤ m) :
    ContinuousAt (iteratedDeriv k f) t := by
  have h1 : ContinuousOn (iteratedDerivWithin k f s) s :=
    hcd.continuousOn_iteratedDerivWithin (by exact_mod_cast hk) hs.uniqueDiffOn
  have h2 : ContinuousOn (iteratedDeriv k f) s := by
    refine h1.congr fun u hu => ?_
    exact (iteratedDerivWithin_of_isOpen hs hu).symm
  exact h2.continuousAt (hs.mem_nhds ht)

private lemma differentiableAt_iteratedDeriv_of_contDiffOn
    {f : ℝ → ℝ} {s : Set ℝ} {m k : ℕ} {t : ℝ}
    (hs : IsOpen s) (ht : t ∈ s)
    (hcd : ContDiffOn ℝ (m : ℕ) f s) (hk : k < m) :
    DifferentiableAt ℝ (iteratedDeriv k f) t := by
  have h1 : DifferentiableOn ℝ (iteratedDerivWithin k f s) s :=
    hcd.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk) hs.uniqueDiffOn
  have h2 : DifferentiableOn ℝ (iteratedDeriv k f) s := by
    refine h1.congr fun u hu => ?_
    exact (iteratedDerivWithin_of_isOpen hs hu).symm
  exact h2.differentiableAt (hs.mem_nhds ht)

private lemma exists_lagrange_remainder_Ioo
    (f : ℝ → ℝ) (m : ℕ) (x₀ x δ : ℝ)
    (hx₀ : x₀ ∈ Set.Ioo (x₀ - δ) (x₀ + δ))
    (hx : x ∈ Set.Ioo (x₀ - δ) (x₀ + δ))
    (h_ne : x ≠ x₀)
    (h_cont : ContDiffOn ℝ (m + 1 : ℕ) f (Set.Ioo (x₀ - δ) (x₀ + δ))) :
    ∃ η ∈ Set.Ioo (0 : ℝ) 1,
      f x - taylorPoly f m x₀ x =
        (iteratedDeriv (m + 1) f (x₀ + η * (x - x₀)) / (Nat.factorial (m + 1) : ℝ)) *
          (x - x₀) ^ (m + 1) := by
  have hdx_ne : x - x₀ ≠ 0 := sub_ne_zero.mpr h_ne
  set R : ℝ := f x - taylorPoly f m x₀ x with hR_def
  let F : ℝ → ℝ := fun t => f x - taylorPoly f m t x - ((x - t) / (x - x₀)) ^ (m + 1) * R
  have h_sub_Ioo : Set.Icc (min x₀ x) (max x₀ x) ⊆ Set.Ioo (x₀ - δ) (x₀ + δ) := by
    intro t ht
    exact ⟨by linarith [ht.1, lt_min hx₀.1 hx.1], by linarith [ht.2, max_lt hx₀.2 hx.2]⟩
  have hF_cont : ContinuousOn F (Set.Icc (min x₀ x) (max x₀ x)) := by
    dsimp [F]
    refine (continuousOn_const.sub ?_).sub ?_
    · have hsum_cont : ∀ j ≤ m,
          ContinuousOn (fun t => ∑ k ∈ Finset.range (j + 1),
            (iteratedDeriv k f t / (Nat.factorial k : ℝ)) * (x - t) ^ k)
            (Set.Icc (min x₀ x) (max x₀ x)) := by
        intro j
        induction j with
        | zero =>
          intro _
          have h0 : ContinuousOn (iteratedDeriv 0 f) (Set.Ioo (x₀ - δ) (x₀ + δ)) :=
            fun t ht => (continuousAt_iteratedDeriv_of_contDiffOn isOpen_Ioo ht h_cont
              (Nat.zero_le _)).continuousWithinAt
          simpa using h0.mono h_sub_Ioo
        | succ j ih =>
          intro hj
          have h1 := ih (Nat.le_of_succ_le hj)
          have hkj : ContinuousOn (iteratedDeriv (j + 1) f) (Set.Ioo (x₀ - δ) (x₀ + δ)) :=
            fun t ht => (continuousAt_iteratedDeriv_of_contDiffOn isOpen_Ioo ht h_cont
              (Nat.le_succ_of_le hj)).continuousWithinAt
          have h2 : ContinuousOn
              (fun t => (iteratedDeriv (j + 1) f t / (Nat.factorial (j + 1) : ℝ)) *
                (x - t) ^ (j + 1)) (Set.Icc (min x₀ x) (max x₀ x)) :=
            ((hkj.mono h_sub_Ioo).div_const _).mul
              ((continuousOn_const.sub continuousOn_id).pow (j + 1))
          convert h1.add h2 using 1
          ext t
          rw [Finset.sum_range_succ]
          rfl
      exact hsum_cont m le_rfl
    · exact (((continuousOn_const.sub continuousOn_id).div_const _).pow (m + 1)).mul
        continuousOn_const
  have hF_deriv : ∀ t ∈ Set.Ioo (min x₀ x) (max x₀ x),
      HasDerivAt F
        (-(iteratedDeriv (m + 1) f t / (Nat.factorial m : ℝ)) * (x - t) ^ m +
          ((m + 1 : ℝ) * (x - t) ^ m / (x - x₀) ^ (m + 1)) * R) t := by
    intro t ht
    have ht_Ioo : t ∈ Set.Ioo (x₀ - δ) (x₀ + δ) := h_sub_Ioo ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hdt : ∀ k ≤ m, DifferentiableAt ℝ (iteratedDeriv k f) t := fun k hk =>
      differentiableAt_iteratedDeriv_of_contDiffOn isOpen_Ioo ht_Ioo h_cont (Nat.lt_succ_of_le hk)
    have hT := hasDerivAt_taylorPoly_left' f m x t hdt
    have hlin : HasDerivAt (fun u => ((x - u) / (x - x₀)) ^ (m + 1) * R)
        (-(((m + 1 : ℝ) * (x - t) ^ m / (x - x₀) ^ (m + 1)) * R)) t := by
      have h1 : HasDerivAt (fun u => (x - u) / (x - x₀)) (-1 / (x - x₀)) t :=
        ((hasDerivAt_id t).const_sub x).div_const (x - x₀)
      have h2 := (h1.fun_pow (m + 1)).mul_const R
      convert h2 using 1
      rw [Nat.add_sub_cancel, div_pow]
      field_simp [hdx_ne]
      push_cast
      ring
    have hfull := ((hasDerivAt_const t (f x)).sub hT).sub hlin
    convert hfull using 1
    ring
  have hF_diff : DifferentiableOn ℝ F (Set.Ioo (min x₀ x) (max x₀ x)) := fun t ht =>
    (hF_deriv t ht).differentiableAt.differentiableWithinAt
  have hF_eq : F (min x₀ x) = F (max x₀ x) := by
    have hFx₀ : F x₀ = 0 := by
      dsimp [F]
      rw [div_self hdx_ne, one_pow, one_mul, ← hR_def, sub_self]
    have hFx : F x = 0 := by
      dsimp [F]
      rw [taylorPoly_self', sub_self, sub_self, zero_div, zero_pow (Nat.succ_ne_zero m),
        zero_mul, sub_zero]
    rcases lt_or_gt_of_ne h_ne with hlt | hgt
    · rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt), hFx, hFx₀]
    · rw [min_eq_left (le_of_lt hgt), max_eq_right (le_of_lt hgt), hFx₀, hFx]
  have h_min_lt_max : min x₀ x < max x₀ x := by
    rcases lt_or_gt_of_ne h_ne with hlt | hgt
    · simpa [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)] using hlt
    · simpa [min_eq_left (le_of_lt hgt), max_eq_right (le_of_lt hgt)] using hgt
  obtain ⟨ξ, hξ_mem, hξ_deriv⟩ :=
    rolles_theorem F (min x₀ x) (max x₀ x) h_min_lt_max hF_cont hF_diff hF_eq
  have hξ_ne_x : x - ξ ≠ 0 := by
    rcases lt_or_gt_of_ne h_ne with hlt | hgt
    · rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)] at hξ_mem
      linarith [hξ_mem.1]
    · rw [min_eq_left (le_of_lt hgt), max_eq_right (le_of_lt hgt)] at hξ_mem
      linarith [hξ_mem.2]
  have hR_eq : R = (iteratedDeriv (m + 1) f ξ / (Nat.factorial (m + 1) : ℝ)) * (x - x₀) ^ (m + 1) := by
    have hdξ := (hF_deriv ξ hξ_mem).deriv
    rw [hξ_deriv] at hdξ
    have hpow_ne : (x - ξ) ^ m ≠ 0 := pow_ne_zero m hξ_ne_x
    have hdx_pow_ne : (x - x₀) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hdx_ne
    have hfac_ne : (Nat.factorial m : ℝ) ≠ 0 := by positivity
    have hm1_ne : (m + 1 : ℝ) ≠ 0 := by positivity
    have hfac_succ : (Nat.factorial (m + 1) : ℝ) = (m + 1 : ℝ) * (Nat.factorial m : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hfac_succ]
    field_simp [hpow_ne, hdx_pow_ne, hfac_ne, hm1_ne] at hdξ ⊢
    have hzero : (x - ξ) ^ m *
        (-(iteratedDeriv (m + 1) f ξ * (x - x₀) ^ (m + 1)) +
          (Nat.factorial m : ℝ) * ((m : ℝ) + 1) * R) = 0 := by
      linarith
    have hinner := (mul_eq_zero.mp hzero).resolve_left hpow_ne
    linarith
  let η : ℝ := (ξ - x₀) / (x - x₀)
  have hη_mem : η ∈ Set.Ioo (0 : ℝ) 1 := by
    rcases lt_or_gt_of_ne h_ne with hlt | hgt
    · rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)] at hξ_mem
      have hdx_neg : x - x₀ < 0 := sub_neg.mpr hlt
      constructor
      · exact div_pos_of_neg_of_neg (sub_neg.mpr hξ_mem.2) hdx_neg
      · rw [div_lt_one_of_neg hdx_neg]
        linarith [hξ_mem.1]
    · rw [min_eq_left (le_of_lt hgt), max_eq_right (le_of_lt hgt)] at hξ_mem
      have hdx_pos : 0 < x - x₀ := sub_pos.mpr hgt
      constructor
      · exact div_pos (sub_pos.mpr hξ_mem.1) hdx_pos
      · rw [div_lt_one hdx_pos]
        linarith [hξ_mem.2]
  have hξ_eq : x₀ + η * (x - x₀) = ξ := by
    dsimp [η]
    field_simp [hdx_ne]
    ring
  exact ⟨η, hη_mem, by rw [hξ_eq]; exact hR_eq⟩

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
**Asymptotic Limit of the Taylor Intermediate Fraction.** Let `f : ℝ → ℝ` be `C^{n+2}` on the open
interval `I = (x₀ - δ, x₀ + δ)` with `δ > 0`, and suppose `iteratedDeriv (n + 2) f x₀ ≠ 0`. If
`θ : ℝ → ℝ` satisfies, for every `x ∈ I \ {x₀}`, `θ x ∈ (0, 1)` and
`f x - taylorPoly f n x₀ x = (iteratedDeriv (n + 1) f (x₀ + θ x * (x - x₀)) / (n + 1)!) * (x - x₀) ^ (n + 1)`,
then `θ x → 1 / (n + 2)` as `x → x₀` (`x ≠ x₀`).
-/
theorem taylor_intermediate_fraction_limit
    (f : ℝ → ℝ)
    (n : ℕ)
    (x₀ δ : ℝ)
    (hδ : 0 < δ)
    (hcd : ContDiffOn ℝ (n + 2 : ℕ) f (Set.Ioo (x₀ - δ) (x₀ + δ)))
    (h_ne : iteratedDeriv (n + 2) f x₀ ≠ 0)
    (θ : ℝ → ℝ)
    (hθ_mem : ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀}, θ x ∈ Set.Ioo (0 : ℝ) 1)
    (hθ_eq : ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀},
      f x - taylorPoly f n x₀ x =
        (iteratedDeriv (n + 1) f (x₀ + θ x * (x - x₀)) / (Nat.factorial (n + 1) : ℝ)) *
          (x - x₀) ^ (n + 1)) :
    Tendsto θ (nhdsWithin x₀ {x₀}ᶜ) (nhds (1 / ((n : ℝ) + 2))) := by
  have hI_open : IsOpen (Set.Ioo (x₀ - δ) (x₀ + δ)) := isOpen_Ioo
  have hx₀_mem : x₀ ∈ Set.Ioo (x₀ - δ) (x₀ + δ) := ⟨by linarith, by linarith⟩
  have hI_nhds : Set.Ioo (x₀ - δ) (x₀ + δ) ∈ nhds x₀ := hI_open.mem_nhds hx₀_mem
  -- `g := f^{(n+1)}` has derivative `L := f^{(n+2)}(x₀)` at `x₀`
  let g : ℝ → ℝ := iteratedDeriv (n + 1) f
  let L : ℝ := iteratedDeriv (n + 2) f x₀
  have hg_diff : HasDerivAt g L x₀ := by
    have hdiff : DifferentiableAt ℝ g x₀ :=
      differentiableAt_iteratedDeriv_of_contDiffOn hI_open hx₀_mem hcd (by omega)
    have hderiv : deriv g x₀ = L := by
      dsimp [g, L]
      rw [← iteratedDeriv_succ]
    rw [← hderiv]
    exact hdiff.hasDerivAt
  -- `f^{(n+2)}` is continuous at `x₀`
  have hL_cont : ContinuousAt (iteratedDeriv (n + 2) f) x₀ :=
    continuousAt_iteratedDeriv_of_contDiffOn hI_open hx₀_mem hcd le_rfl
  -- Define the slope quotient `s(t) = (g(t) - g(x₀)) / (t - x₀)`
  let s : ℝ → ℝ := fun t => (g t - g x₀) / (t - x₀)
  have hs_tendsto : Tendsto s (nhdsWithin x₀ {x₀}ᶜ) (nhds L) := by
    exact (hasDerivAt_iff_tendsto_slope.mp hg_diff).congr fun t => by
      simp [s, slope_def_field]
  -- Show `x₀ + θ x * (x - x₀) → x₀` along `nhdsWithin x₀ {x₀}ᶜ`
  have hξ_tendsto : Tendsto (fun x => x₀ + θ x * (x - x₀)) (nhdsWithin x₀ {x₀}ᶜ)
      (nhdsWithin x₀ {x₀}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨min ε δ, lt_min hε hδ, ?_⟩
      intro x hx_ne hx_dist
      rw [Real.dist_eq] at hx_dist ⊢
      have hx_mem : x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀} := by
        refine ⟨⟨?_, ?_⟩, hx_ne⟩
        · linarith [(abs_lt.mp (lt_of_lt_of_le hx_dist (min_le_right ε δ))).1]
        · linarith [(abs_lt.mp (lt_of_lt_of_le hx_dist (min_le_right ε δ))).2]
      have hθ := hθ_mem x hx_mem
      have hcalc : x₀ + θ x * (x - x₀) - x₀ = θ x * (x - x₀) := by ring
      rw [hcalc, abs_mul, abs_of_pos hθ.1]
      calc θ x * |x - x₀| < 1 * |x - x₀| :=
            mul_lt_mul_of_pos_right hθ.2 (abs_pos.mpr (sub_ne_zero.mpr hx_ne))
        _ = |x - x₀| := one_mul _
        _ < ε := lt_of_lt_of_le hx_dist (min_le_left ε δ)
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hI_nhds] with x hx_ne hx_I
      have hθ := hθ_mem x ⟨hx_I, hx_ne⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro heq
      have hmul : θ x * (x - x₀) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h1 | h2
      · linarith [hθ.1]
      · exact hx_ne (sub_eq_zero.mp h2)
  have hsξ_tendsto : Tendsto (fun x => s (x₀ + θ x * (x - x₀))) (nhdsWithin x₀ {x₀}ᶜ) (nhds L) :=
    hs_tendsto.comp hξ_tendsto
  -- For each `x ∈ I \ {x₀}`, obtain `η x ∈ (0, 1)` from the `(n+1)`-st order Lagrange remainder
  have hη_exists : ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀},
      ∃ η ∈ Set.Ioo (0 : ℝ) 1,
        s (x₀ + θ x * (x - x₀)) * θ x =
          iteratedDeriv (n + 2) f (x₀ + η * (x - x₀)) / ((n : ℝ) + 2) := by
    intro x hx
    obtain ⟨η, hη_mem, hη_eq⟩ := exists_lagrange_remainder_Ioo f (n + 1) x₀ x δ hx₀_mem hx.1 hx.2 hcd
    refine ⟨η, hη_mem, ?_⟩
    have hθ_x := hθ_eq x hx
    have hθ_m := hθ_mem x hx
    have h_succ := taylorPoly_succ f n x₀ x
    have h_sub_ne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx.2
    have h_pow_ne : (x - x₀) ^ (n + 1) ≠ 0 := pow_ne_zero _ h_sub_ne
    have hfac_ne : (Nat.factorial (n + 1) : ℝ) ≠ 0 := by positivity
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    have hfac_succ : (Nat.factorial (n + 2) : ℝ) = ((n : ℝ) + 2) * (Nat.factorial (n + 1) : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hdiff_eq :
        (g (x₀ + θ x * (x - x₀)) - g x₀) / (Nat.factorial (n + 1) : ℝ) * (x - x₀) ^ (n + 1) =
          iteratedDeriv (n + 2) f (x₀ + η * (x - x₀)) / (Nat.factorial (n + 2) : ℝ) *
            (x - x₀) ^ (n + 2) := by
      dsimp [g]
      have : f x - taylorPoly f (n + 1) x₀ x =
          (f x - taylorPoly f n x₀ x) -
            (iteratedDeriv (n + 1) f x₀ / (Nat.factorial (n + 1) : ℝ)) * (x - x₀) ^ (n + 1) := by
        rw [h_succ]
        ring
      rw [this, hθ_x] at hη_eq
      rw [← hη_eq]
      ring
    have hs_eq : s (x₀ + θ x * (x - x₀)) * θ x = (g (x₀ + θ x * (x - x₀)) - g x₀) / (x - x₀) := by
      dsimp [s]
      have hθ_ne : θ x ≠ 0 := ne_of_gt hθ_m.1
      have h_denom : x₀ + θ x * (x - x₀) - x₀ = θ x * (x - x₀) := by ring
      rw [h_denom]
      field_simp [hθ_ne, h_sub_ne]
    rw [hs_eq]
    rw [hfac_succ] at hdiff_eq
    have hpow_succ : (x - x₀) ^ (n + 2) = (x - x₀) ^ (n + 1) * (x - x₀) := by ring
    rw [hpow_succ] at hdiff_eq
    field_simp [h_sub_ne, h_pow_ne, hfac_ne, hn2_ne] at hdiff_eq ⊢
    linarith
  -- Choose `η : ℝ → ℝ` globally via classical choice
  classical
  let η : ℝ → ℝ := fun x =>
    if hx : x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀} then (hη_exists x hx).choose else 0
  have hη_prop : ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀},
      η x ∈ Set.Ioo (0 : ℝ) 1 ∧
      s (x₀ + θ x * (x - x₀)) * θ x =
        iteratedDeriv (n + 2) f (x₀ + η x * (x - x₀)) / ((n : ℝ) + 2) := by
    intro x hx
    simp only [η, dite_eq_left hx]
    exact (hη_exists x hx).choose_spec
  -- Show `x₀ + η x * (x - x₀) → x₀` along `nhdsWithin x₀ {x₀}ᶜ`
  have hζ_tendsto : Tendsto (fun x => x₀ + η x * (x - x₀)) (nhdsWithin x₀ {x₀}ᶜ) (nhds x₀) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨min ε δ, lt_min hε hδ, ?_⟩
    intro x hx_ne hx_dist
    rw [Real.dist_eq] at hx_dist ⊢
    have hx_mem : x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀} := by
      refine ⟨⟨?_, ?_⟩, hx_ne⟩
      · linarith [(abs_lt.mp (lt_of_lt_of_le hx_dist (min_le_right ε δ))).1]
      · linarith [(abs_lt.mp (lt_of_lt_of_le hx_dist (min_le_right ε δ))).2]
    have hη := (hη_prop x hx_mem).1
    have hcalc : x₀ + η x * (x - x₀) - x₀ = η x * (x - x₀) := by ring
    rw [hcalc, abs_mul, abs_of_pos hη.1]
    calc η x * |x - x₀| < 1 * |x - x₀| :=
          mul_lt_mul_of_pos_right hη.2 (abs_pos.mpr (sub_ne_zero.mpr hx_ne))
      _ = |x - x₀| := one_mul _
      _ < ε := lt_of_lt_of_le hx_dist (min_le_left ε δ)
  have hrhs_tendsto :
      Tendsto (fun x => (iteratedDeriv (n + 2) f (x₀ + η x * (x - x₀)) / ((n : ℝ) + 2)) /
        s (x₀ + θ x * (x - x₀)))
        (nhdsWithin x₀ {x₀}ᶜ)
        (nhds ((L / ((n : ℝ) + 2)) / L)) :=
    ((hL_cont.tendsto.comp hζ_tendsto).div_const _).div hsξ_tendsto h_ne
  have hlim_eq : (L / ((n : ℝ) + 2)) / L = 1 / ((n : ℝ) + 2) := by
    have hL_ne : L ≠ 0 := h_ne
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hL_ne, hn2_ne]
  rw [hlim_eq] at hrhs_tendsto
  refine hrhs_tendsto.congr' ?_
  have hsξ_ne : ∀ᶠ x in nhdsWithin x₀ {x₀}ᶜ, s (x₀ + θ x * (x - x₀)) ≠ 0 :=
    hsξ_tendsto.eventually_ne h_ne
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hI_nhds, hsξ_ne] with x hx_ne hx_I hs_ne
  have heq := (hη_prop x ⟨hx_I, hx_ne⟩).2
  rw [← heq]
  field_simp [hs_ne]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `taylor_intermediate_fraction_limit` are jointly satisfiable for
`n = 0`, `x₀ = 0`, `δ = 1`, with `f x = x ^ 2` and `θ x = 1 / 2`.
-/
lemma taylor_intermediate_fraction_limit_witness :
    ∃ (f : ℝ → ℝ) (n : ℕ) (x₀ δ : ℝ) (θ : ℝ → ℝ),
      0 < δ ∧
      ContDiffOn ℝ (n + 2 : ℕ) f (Set.Ioo (x₀ - δ) (x₀ + δ)) ∧
      iteratedDeriv (n + 2) f x₀ ≠ 0 ∧
      (∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀}, θ x ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀},
        f x - taylorPoly f n x₀ x =
          (iteratedDeriv (n + 1) f (x₀ + θ x * (x - x₀)) / (Nat.factorial (n + 1) : ℝ)) *
            (x - x₀) ^ (n + 1)) := by
  refine ⟨fun x => x ^ 2, 0, 0, 1, fun _ => (1 : ℝ) / 2, by norm_num, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_id.pow 2).contDiffOn
  · have h1 : iteratedDeriv 1 (fun x : ℝ => x ^ 2) = fun x => 2 * x := by
      ext x
      rw [iteratedDeriv_one]
      simp
    have h2 : iteratedDeriv 2 (fun x : ℝ => x ^ 2) 0 = 2 := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, h1]
      simp
    simp [h2]
  · intro x _
    norm_num
  · intro x _
    have h1 : iteratedDeriv 1 (fun t : ℝ => t ^ 2) = fun t => 2 * t := by
      ext t
      rw [iteratedDeriv_one]
      have hd := (hasDerivAt_pow 2 t).deriv
      simp [hd]
    simp [taylorPoly]
    ring

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.taylor_intermediate_fraction_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms taylor_intermediate_fraction_limit

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.taylor_intermediate_fraction_limit_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms taylor_intermediate_fraction_limit_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3
