-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.Basic
import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.RollesTheorem

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation, Chapter 3 - Mean Value Theorems
# Target: Cauchy's Form of the Taylor Remainder
# Markdown Proof: [[Proof of Cauchy's Form of the Taylor Remainder]]
# Primary Source: Standard Real Analysis (Module 5, Ch. 3, Cauchy's Form of the Taylor Remainder)
# Signature Fidelity Note: Mirrors the Markdown statement block for an ordered interval `x₀ < x`,
  yielding both the intermediate-point form with `ξ ∈ (x₀, x)` and the parametric form with
  `θ ∈ (0, 1)`. Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

open scoped BigOperators

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3

-- Zone 3: Supporting Definitions
/--
The `n`-th order Taylor polynomial of `f` expanded about `x₀`, evaluated at `x`:
`T_n(x₀; x) = ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f x₀ / k! * (x - x₀)^k`.
-/
noncomputable def taylorPoly (f : ℝ → ℝ) (n : ℕ) (x₀ x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (iteratedDeriv k f x₀ / (Nat.factorial k : ℝ)) * (x - x₀) ^ k

-- Zone 4: Helper Lemmas
private lemma hasDerivAt_taylor_term (f : ℝ → ℝ) (x t : ℝ) (k : ℕ)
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

private lemma hasDerivAt_taylorPoly_left (f : ℝ → ℝ) (n : ℕ) (x t : ℝ)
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
      t := by
    exact HasDerivAt.fun_sum fun k hk =>
      hasDerivAt_taylor_term f x t k (hd k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  convert hsum using 1
  clear hsum hd
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    ring

private lemma taylorPoly_self (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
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
**Cauchy's Form of the Taylor Remainder.** Let `f : ℝ → ℝ` be defined on a non-degenerate
closed interval `[x₀, x]` with `x₀ < x`. If for every `k ≤ n`, `iteratedDeriv k f` is
continuous on `[x₀, x]` and differentiable on `(x₀, x)`, then:
1. There exists `ξ ∈ (x₀, x)` such that
   `f x - taylorPoly f n x₀ x = (iteratedDeriv (n + 1) f ξ / n!) * (x - ξ)^n * (x - x₀)`.
2. Equivalently, there exists `θ ∈ (0, 1)` such that
   `f x - taylorPoly f n x₀ x = (iteratedDeriv (n + 1) f (x₀ + θ * (x - x₀)) / n!) * (1 - θ)^n * (x - x₀)^(n + 1)`.
-/
theorem taylor_cauchy_remainder
    (f : ℝ → ℝ)
    (n : ℕ)
    (x₀ x : ℝ)
    (h_lt : x₀ < x)
    (h_cont : ∀ k ≤ n, ContinuousOn (iteratedDeriv k f) (Set.Icc x₀ x))
    (h_diff : ∀ k ≤ n, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo x₀ x)) :
    (∃ ξ ∈ Set.Ioo x₀ x,
      f x - taylorPoly f n x₀ x =
        (iteratedDeriv (n + 1) f ξ / (Nat.factorial n : ℝ)) * (x - ξ) ^ n * (x - x₀)) ∧
    (∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      f x - taylorPoly f n x₀ x =
        (iteratedDeriv (n + 1) f (x₀ + θ * (x - x₀)) / (Nat.factorial n : ℝ)) *
          (1 - θ) ^ n * (x - x₀) ^ (n + 1)) := by
  have hdx_ne : x - x₀ ≠ 0 := sub_ne_zero.mpr (ne_of_gt h_lt)
  set R : ℝ := f x - taylorPoly f n x₀ x with hR_def
  let F : ℝ → ℝ := fun t => f x - taylorPoly f n t x - ((x - t) / (x - x₀)) * R
  have hF_cont : ContinuousOn F (Set.Icc x₀ x) := by
    dsimp [F]
    refine ((continuousOn_const.sub ?_).sub ?_)
    · have h_sum_cont : ∀ m ≤ n,
          ContinuousOn (fun t => ∑ k ∈ Finset.range (m + 1),
            (iteratedDeriv k f t / (Nat.factorial k : ℝ)) * (x - t) ^ k) (Set.Icc x₀ x) := by
        intro m
        induction m with
        | zero =>
          intro hm
          simpa [iteratedDeriv_zero] using h_cont 0 hm
        | succ m ih =>
          intro hm
          have h1 := ih (Nat.le_of_succ_le hm)
          have h2 : ContinuousOn
              (fun t => (iteratedDeriv (m + 1) f t / (Nat.factorial (m + 1) : ℝ)) *
                (x - t) ^ (m + 1)) (Set.Icc x₀ x) :=
            ((h_cont (m + 1) hm).div_const _).mul
              ((continuousOn_const.sub continuousOn_id).pow (m + 1))
          convert h1.add h2 using 1
          ext t
          rw [Finset.sum_range_succ]
          rfl
      exact h_sum_cont n le_rfl
    · exact ((continuousOn_const.sub continuousOn_id).div_const _).mul continuousOn_const
  have hF_deriv : ∀ t ∈ Set.Ioo x₀ x,
      HasDerivAt F
        (-(iteratedDeriv (n + 1) f t / (Nat.factorial n : ℝ)) * (x - t) ^ n + R / (x - x₀)) t := by
    intro t ht
    have hdt : ∀ k ≤ n, DifferentiableAt ℝ (iteratedDeriv k f) t := fun k hk =>
      (h_diff k hk).differentiableAt (isOpen_Ioo.mem_nhds ht)
    have hT := hasDerivAt_taylorPoly_left f n x t hdt
    have hlin : HasDerivAt (fun u => ((x - u) / (x - x₀)) * R) (-(R / (x - x₀))) t := by
      have h1 : HasDerivAt (fun u => x - u) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub x
      have h2 := (h1.div_const (x - x₀)).mul_const R
      convert h2 using 1
      ring
    have hfull := ((hasDerivAt_const t (f x)).sub hT).sub hlin
    convert hfull using 1
    ring
  have hF_diff : DifferentiableOn ℝ F (Set.Ioo x₀ x) := fun t ht =>
    (hF_deriv t ht).differentiableAt.differentiableWithinAt
  have hF_eq : F x₀ = F x := by
    dsimp [F]
    rw [taylorPoly_self, sub_self, sub_self, zero_div, zero_mul, sub_zero, div_self hdx_ne, one_mul,
      ← hR_def, sub_self]
  obtain ⟨ξ, hξ_mem, hξ_deriv⟩ := rolles_theorem F x₀ x h_lt hF_cont hF_diff hF_eq
  have hR_eq : R = (iteratedDeriv (n + 1) f ξ / (Nat.factorial n : ℝ)) * (x - ξ) ^ n * (x - x₀) := by
    have hdξ := (hF_deriv ξ hξ_mem).deriv
    rw [hξ_deriv] at hdξ
    have h1 : R / (x - x₀) = (iteratedDeriv (n + 1) f ξ / (Nat.factorial n : ℝ)) * (x - ξ) ^ n := by
      linarith
    have h2 := congr_arg (fun z => z * (x - x₀)) h1
    simpa [div_mul_cancel₀ _ hdx_ne] using h2
  refine ⟨⟨ξ, hξ_mem, hR_eq⟩, ?_⟩
  let θ : ℝ := (ξ - x₀) / (x - x₀)
  have hdx_pos : 0 < x - x₀ := sub_pos.mpr h_lt
  have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · exact div_pos (sub_pos.mpr hξ_mem.1) hdx_pos
    · rw [div_lt_one hdx_pos]
      linarith [hξ_mem.2]
  have hξ_eq : ξ = x₀ + θ * (x - x₀) := by
    dsimp [θ]
    field_simp [hdx_ne]
    ring
  have h_sub_eq : x - ξ = (1 - θ) * (x - x₀) := by
    rw [hξ_eq]
    ring
  refine ⟨θ, hθ_mem, ?_⟩
  rw [hR_eq, ← hξ_eq, h_sub_eq, mul_pow]
  ring

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `taylor_cauchy_remainder` are jointly satisfiable on `[0, 1]`
for `n = 1` with the non-constant quadratic function `f x = x ^ 2`.
-/
lemma taylor_cauchy_remainder_witness :
    ∃ (f : ℝ → ℝ) (n : ℕ) (x₀ x : ℝ),
      x₀ < x ∧
      (∀ k ≤ n, ContinuousOn (iteratedDeriv k f) (Set.Icc x₀ x)) ∧
      (∀ k ≤ n, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo x₀ x)) := by
  refine ⟨fun x => x ^ 2, 1, 0, 1, by norm_num, ?_, ?_⟩
  · intro k _
    exact (contDiff_id.pow 2).continuous_iteratedDeriv k le_top |>.continuousOn
  · intro k _
    have hcd : ContDiff ℝ ⊤ (fun x : ℝ => x ^ 2) := contDiff_id.pow 2
    exact (hcd.differentiable_iteratedDeriv k (by simp)).differentiableOn

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.taylor_cauchy_remainder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms taylor_cauchy_remainder

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.taylor_cauchy_remainder_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms taylor_cauchy_remainder_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3
