-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 3
# Target: Theorem: Taylor's Formula with Integral Remainder
# Markdown Proof: [[Proof of Taylor's Formula with Integral Remainder]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Theorem 5.15
  (adapted to integral remainder via integration by parts) (ISBN 978-0-07-054235-8)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The notation `f^{(k)}` on the closed interval `[a, b]` is formalized via
  `iteratedDerivWithin k f (Set.Icc a b)`, and `f ∈ C^{n+1}[a, b]` is formalized via
  `ContDiffOn ℝ (n + 1) f (Set.Icc a b)`.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes that the shifted power function `t ↦ -((x - t) ^ (n + 1) / (n + 1))`
is an antiderivative of `t ↦ (x - t) ^ n`.
-/
private lemma hasDerivAt_neg_sub_pow_div (x t : ℝ) (n : ℕ) :
    HasDerivAt (fun s => -((x - s) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) ((x - t) ^ n) t := by
  have h_sub : HasDerivAt (fun s : ℝ => x - s) (0 - 1) t :=
    (hasDerivAt_const t x).sub (hasDerivAt_id t)
  have h_pow : HasDerivAt (fun s : ℝ => (x - s) ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) * (x - t) ^ n * (0 - 1)) t :=
    (hasDerivAt_pow (n + 1) (x - t)).comp t h_sub
  have h_div :
      HasDerivAt (fun s : ℝ => (x - s) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
        ((((n + 1 : ℕ) : ℝ) * (x - t) ^ n * (0 - 1)) / ((n + 1 : ℕ) : ℝ)) t :=
    h_pow.div_const ((n + 1 : ℕ) : ℝ)
  have h_neg := h_div.neg
  have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  convert h_neg using 1
  field_simp [hn_ne]
  ring

/--
Establishes that the closed interval connecting two points in `[a, b]`
is contained in `[a, b]`.
-/
private lemma uIcc_subset_Icc_of_mem {a b x₀ x : ℝ}
    (hx₀ : x₀ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) :
    Set.uIcc x₀ x ⊆ Set.Icc a b :=
  Set.uIcc_subset_Icc hx₀ hx

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes Taylor's formula with integral remainder for every function
`f ∈ C^{n+1}[a, b]` on a non-degenerate compact interval `[a, b]`:
`f(x) = ∑_{k=0}^n (f^{(k)}(x₀) / k!) (x - x₀)^k + (1 / n!) ∫_{x₀}^x f^{(n+1)}(t) (x - t)^n dt`.
-/
theorem taylor_formula_integral_remainder
    (a b : ℝ)
    (h_order : a < b)
    (n : ℕ)
    (f : ℝ → ℝ)
    (h_reg : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f (Set.Icc a b))
    (x₀ x : ℝ)
    (hx₀ : x₀ ∈ Set.Icc a b)
    (hx : x ∈ Set.Icc a b) :
    f x =
      (∑ k ∈ Finset.range (n + 1),
        iteratedDerivWithin k f (Set.Icc a b) x₀ / (k.factorial : ℝ) * (x - x₀) ^ k) +
      (1 / (n.factorial : ℝ)) *
        ∫ t in x₀..x, iteratedDerivWithin (n + 1) f (Set.Icc a b) t * (x - t) ^ n := by
  have h_uniq : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc h_order
  have h_sub : Set.uIcc x₀ x ⊆ Set.Icc a b := uIcc_subset_Icc_of_mem hx₀ hx
  induction n with
  | zero =>
    -- Base case (n = 0): apply the Newton-Leibniz formula to f' on the interval [x₀, x].
    have h_deriv : ∀ t ∈ Set.uIcc x₀ x,
        HasDerivWithinAt f (iteratedDerivWithin 1 f (Set.Icc a b) t) (Set.uIcc x₀ x) t := by
      intro t ht
      have ht_Icc : t ∈ Set.Icc a b := h_sub ht
      have h_dw : HasDerivWithinAt f (derivWithin f (Set.Icc a b) t) (Set.Icc a b) t :=
        ((h_reg.differentiableOn (by norm_num)) t ht_Icc).hasDerivWithinAt
      have h_iter1 : iteratedDerivWithin 1 f (Set.Icc a b) t = derivWithin f (Set.Icc a b) t := by
        simp [iteratedDerivWithin_one]
      rw [h_iter1]
      exact h_dw.mono h_sub
    have h_cont_deriv :
        ContinuousOn (iteratedDerivWithin 1 f (Set.Icc a b)) (Set.uIcc x₀ x) :=
      ((h_reg.continuousOn_iteratedDerivWithin (by norm_num) h_uniq).mono h_sub)
    have h_ftc :
        ∫ t in x₀..x, iteratedDerivWithin 1 f (Set.Icc a b) t = f x - f x₀ := by
      have h_one_deriv : ∀ t ∈ Set.uIcc x₀ x, HasDerivWithinAt (fun _ : ℝ => (1 : ℝ)) 0
          (Set.uIcc x₀ x) t := fun t _ => hasDerivWithinAt_const t (Set.uIcc x₀ x) 1
      have h_ibp0 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
        h_deriv h_one_deriv h_cont_deriv.intervalIntegrable (intervalIntegrable_const)
      simp only [mul_zero, intervalIntegral.integral_zero, mul_one] at h_ibp0
      linarith
    calc
      f x = f x₀ + (f x - f x₀) := by ring
      _ = f x₀ + ∫ t in x₀..x, iteratedDerivWithin 1 f (Set.Icc a b) t := by rw [h_ftc]
      _ = (∑ k ∈ Finset.range 1,
            iteratedDerivWithin k f (Set.Icc a b) x₀ / (k.factorial : ℝ) * (x - x₀) ^ k) +
          (1 / ((0 : ℕ).factorial : ℝ)) *
            ∫ t in x₀..x, iteratedDerivWithin 1 f (Set.Icc a b) t * (x - t) ^ 0 := by
          simp [iteratedDerivWithin_zero]
  | succ n ih =>
    -- Inductive step: weaken C^{n+2} to C^{n+1} and apply integration by parts to R_n(x).
    have h_reg_prev : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f (Set.Icc a b) :=
      h_reg.of_le (by exact_mod_cast Nat.le_succ (n + 1))
    have h_ih := ih h_reg_prev
    let u : ℝ → ℝ := fun t => iteratedDerivWithin (n + 1) f (Set.Icc a b) t
    let u' : ℝ → ℝ := fun t => iteratedDerivWithin (n + 2) f (Set.Icc a b) t
    let v : ℝ → ℝ := fun t => -((x - t) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
    let v' : ℝ → ℝ := fun t => (x - t) ^ n
    have h_u_deriv : ∀ t ∈ Set.uIcc x₀ x, HasDerivWithinAt u (u' t) (Set.uIcc x₀ x) t := by
      intro t ht
      have ht_Icc : t ∈ Set.Icc a b := h_sub ht
      have h_le : ((n + 1 : ℕ) : WithTop ℕ∞) < ((n + 2 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast Nat.lt_succ_self (n + 1)
      have h_diff_u : DifferentiableWithinAt ℝ u (Set.Icc a b) t :=
        (h_reg.differentiableOn_iteratedDerivWithin h_le h_uniq) t ht_Icc
      have h_dw : HasDerivWithinAt u (derivWithin u (Set.Icc a b) t) (Set.Icc a b) t :=
        h_diff_u.hasDerivWithinAt
      have h_iter : u' t = derivWithin u (Set.Icc a b) t := by
        simp [u, u', iteratedDerivWithin_succ]
      rw [h_iter]
      exact h_dw.mono h_sub
    have h_v_deriv : ∀ t ∈ Set.uIcc x₀ x, HasDerivWithinAt v (v' t) (Set.uIcc x₀ x) t := by
      intro t _
      exact (hasDerivAt_neg_sub_pow_div x t n).hasDerivWithinAt
    have h_u'_int : IntervalIntegrable u' MeasureTheory.volume x₀ x :=
      ((h_reg.continuousOn_iteratedDerivWithin (by exact_mod_cast (show n + 2 ≤ n + 1 + 1 by omega))
        h_uniq).mono h_sub).intervalIntegrable
    have h_v'_int : IntervalIntegrable v' MeasureTheory.volume x₀ x :=
      ((continuous_const.sub continuous_id).pow n).intervalIntegrable x₀ x
    have h_ibp :
        ∫ t in x₀..x, u t * v' t =
          u x * v x - u x₀ * v x₀ - ∫ t in x₀..x, u' t * v t :=
      intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
        h_u_deriv h_v_deriv h_u'_int h_v'_int
    have h_vx_zero : v x = 0 := by
      simp [v]
    have h_neg_int :
        -∫ t in x₀..x, u' t * v t =
          (1 / ((n + 1 : ℕ) : ℝ)) * ∫ t in x₀..x, u' t * (x - t) ^ (n + 1) := by
      have h_eq :
          (fun t => u' t * v t) =
            fun t => -((1 / ((n + 1 : ℕ) : ℝ)) * (u' t * (x - t) ^ (n + 1))) := by
        funext t
        simp only [v]
        ring
      rw [h_eq, intervalIntegral.integral_neg, neg_neg, intervalIntegral.integral_const_mul]
    have h_I_eq :
        ∫ t in x₀..x, u t * v' t =
          u x₀ * ((x - x₀) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) +
          (1 / ((n + 1 : ℕ) : ℝ)) * ∫ t in x₀..x, u' t * (x - t) ^ (n + 1) := by
      rw [h_ibp, h_vx_zero]
      have h_bound : u x * 0 - u x₀ * v x₀ = u x₀ * ((x - x₀) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
        simp only [v]
        ring
      linarith [h_bound, h_neg_int]
    have h_fac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ n
    have hn_fac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn_succ_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have h_rem_step :
        (1 / (n.factorial : ℝ)) * ∫ t in x₀..x, u t * v' t =
          u x₀ / ((n + 1).factorial : ℝ) * (x - x₀) ^ (n + 1) +
          (1 / ((n + 1).factorial : ℝ)) * ∫ t in x₀..x, u' t * (x - t) ^ (n + 1) := by
      rw [h_I_eq, h_fac]
      field_simp [hn_fac_ne, hn_succ_ne]
    calc
      f x
          = (∑ k ∈ Finset.range (n + 1),
              iteratedDerivWithin k f (Set.Icc a b) x₀ / (k.factorial : ℝ) * (x - x₀) ^ k) +
            (1 / (n.factorial : ℝ)) * ∫ t in x₀..x, u t * v' t := h_ih
      _ = (∑ k ∈ Finset.range (n + 1),
              iteratedDerivWithin k f (Set.Icc a b) x₀ / (k.factorial : ℝ) * (x - x₀) ^ k) +
            (u x₀ / ((n + 1).factorial : ℝ) * (x - x₀) ^ (n + 1) +
              (1 / ((n + 1).factorial : ℝ)) * ∫ t in x₀..x, u' t * (x - t) ^ (n + 1)) := by
          rw [h_rem_step]
      _ = (∑ k ∈ Finset.range (n + 2),
              iteratedDerivWithin k f (Set.Icc a b) x₀ / (k.factorial : ℝ) * (x - x₀) ^ k) +
            (1 / ((n + 1).factorial : ℝ)) *
              ∫ t in x₀..x, iteratedDerivWithin (n + 2) f (Set.Icc a b) t * (x - t) ^ (n + 1) := by
          rw [Finset.sum_range_succ
            (fun k => iteratedDerivWithin k f (Set.Icc a b) x₀ / (k.factorial : ℝ) * (x - x₀) ^ k)
            (n + 1)]
          simp only [u, u']
          ring

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `taylor_formula_integral_remainder` are jointly
satisfiable by a non-constant smooth function over a non-empty closed interval
with distinct expansion and evaluation points.
-/
lemma taylor_formula_integral_remainder_witness :
    ∃ (a b : ℝ) (n : ℕ) (f : ℝ → ℝ) (x₀ x : ℝ),
      a < b ∧
      ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f (Set.Icc a b) ∧
      x₀ ∈ Set.Icc a b ∧
      x ∈ Set.Icc a b ∧
      x ≠ x₀ ∧
      (Set.Icc a b).Nonempty ∧
      (∃ t₁ ∈ Set.Icc a b, ∃ t₂ ∈ Set.Icc a b, f t₁ ≠ f t₂) := by
  refine ⟨0, 1, 1, fun t => t ^ 2, 0, 1, by norm_num, ?_, ?_, ?_, by norm_num, ?_, ?_⟩
  · exact ((contDiff_id (𝕜 := ℝ) (n := ((1 + 1 : ℕ) : WithTop ℕ∞))).pow 2).contDiffOn
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.taylor_formula_integral_remainder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms taylor_formula_integral_remainder

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.taylor_formula_integral_remainder_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms taylor_formula_integral_remainder_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3
