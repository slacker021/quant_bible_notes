-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.RollesTheorem

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 3 - Mean Value Theorems
# Target: Theorem: Taylor's Formula with General Remainder (Schlömilch / Cauchy-MVT Form)
# Markdown Proof: [[Proof of Taylor's Formula with General Remainder]]
# Primary Source: Standard Real Analysis (Module 5, Ch. 3, Taylor's Formula with General Remainder)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1:
  `n : ℕ` is the order of the Taylor polynomial, `f φ : ℝ → ℝ` are real-valued functions,
  `x₀ x : ℝ` with `hne : x₀ ≠ x` are distinct endpoints of the compact interval
  `J = Set.Icc (min x₀ x) (max x₀ x)` with interior `Set.Ioo (min x₀ x) (max x₀ x)`.
  `hf_cont` states continuity of `iteratedDeriv k f` on `J` for all `k ≤ n`,
  `hf_diff` states differentiability of `iteratedDeriv k f` on `int J` for all `k ≤ n`,
  `hφ_cont` and `hφ_diff` state continuity of `φ` on `J` and differentiability on `int J`,
  and `hφ_ne` states `deriv φ t ≠ 0` for all `t ∈ int J`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3

-- Zone 4: Auxiliary Definitions and Telescoping Derivative Lemma
/--
The auxiliary displacement function
`F(t) = f(x) - ∑_{k=0}^n (f^{(k)}(t) / k!) * (x - t)^k`.
-/
noncomputable def taylorRemainderAux (n : ℕ) (f : ℝ → ℝ) (x t : ℝ) : ℝ :=
  f x - ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f t / (k.factorial : ℝ) * (x - t) ^ k

private lemma hasDerivAt_taylorTerm
    (f : ℝ → ℝ) (x t : ℝ) (k : ℕ)
    (hdiff : DifferentiableAt ℝ (iteratedDeriv k f) t) :
    HasDerivAt (fun s => iteratedDeriv k f s / (k.factorial : ℝ) * (x - s) ^ k)
      (iteratedDeriv (k + 1) f t / (k.factorial : ℝ) * (x - t) ^ k -
        if k = 0 then 0 else
          iteratedDeriv k f t / ((k - 1).factorial : ℝ) * (x - t) ^ (k - 1)) t := by
  have h1 : HasDerivAt (fun s => iteratedDeriv k f s / (k.factorial : ℝ))
      (iteratedDeriv (k + 1) f t / (k.factorial : ℝ)) t := by
    have hd : HasDerivAt (iteratedDeriv k f) (deriv (iteratedDeriv k f) t) t := hdiff.hasDerivAt
    rw [← iteratedDeriv_succ] at hd
    exact hd.div_const (k.factorial : ℝ)
  have h2 : HasDerivAt (fun s => (x - s) ^ k) (-(k : ℝ) * (x - t) ^ (k - 1)) t := by
    have hsub : HasDerivAt (fun s => x - s) (-1) t := by
      exact (hasDerivAt_id t).const_sub x
    have hpow := hsub.pow k
    have hpow' : HasDerivAt (fun s => (x - s) ^ k) ((k : ℝ) * (x - t) ^ (k - 1) * (-1)) t := hpow
    exact hpow'.congr_deriv (by ring)
  have hmul := h1.mul h2
  convert hmul using 1
  cases k with
  | zero =>
    simp
  | succ m =>
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ m
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hfac]
    field_simp [hm1]
    ring

private lemma hasDerivAt_taylorRemainderAux
    (n : ℕ) (f : ℝ → ℝ) (x t : ℝ)
    (hdiff : ∀ k ≤ n, DifferentiableAt ℝ (iteratedDeriv k f) t) :
    HasDerivAt (taylorRemainderAux n f x)
      (-(iteratedDeriv (n + 1) f t / (n.factorial : ℝ) * (x - t) ^ n)) t := by
  unfold taylorRemainderAux
  have hsum :
      HasDerivAt
        (fun s => ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f s / (k.factorial : ℝ) * (x - s) ^ k)
        (∑ k ∈ Finset.range (n + 1),
          (iteratedDeriv (k + 1) f t / (k.factorial : ℝ) * (x - t) ^ k -
            if k = 0 then 0 else
              iteratedDeriv k f t / ((k - 1).factorial : ℝ) * (x - t) ^ (k - 1))) t := by
    refine HasDerivAt.fun_sum fun k hk => ?_
    exact hasDerivAt_taylorTerm f x t k (hdiff k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  have htelescope : ∀ m : ℕ,
      (∑ k ∈ Finset.range (m + 1),
        (iteratedDeriv (k + 1) f t / (k.factorial : ℝ) * (x - t) ^ k -
          if k = 0 then 0 else iteratedDeriv k f t / ((k - 1).factorial : ℝ) * (x - t) ^ (k - 1))) =
      iteratedDeriv (m + 1) f t / (m.factorial : ℝ) * (x - t) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      simp
  rw [htelescope n] at hsum
  exact HasDerivAt.const_sub (f x) hsum

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
**Taylor's Formula with General Remainder.**
Let `x₀ ≠ x` be distinct real numbers and let `J = [min x₀ x, max x₀ x]`.
If `f^{(k)}` is continuous on `J` and differentiable on `int J` for all `k ≤ n`,
and `φ` is continuous on `J` and differentiable on `int J` with `deriv φ t ≠ 0`
for all `t ∈ int J`, then there exists `ξ ∈ (min x₀ x, max x₀ x)` such that
`f x - ∑_{k=0}^n (f^{(k)}(x₀) / k!) (x - x₀)^k = (1 / n!) * ((φ x - φ x₀) / φ'(ξ)) * f^{(n+1)}(ξ) * (x - ξ)^n`.
-/
theorem taylor_general_remainder
    (n : ℕ)
    (f φ : ℝ → ℝ)
    (x₀ x : ℝ)
    (hne : x₀ ≠ x)
    (hf_cont : ∀ k ≤ n, ContinuousOn (iteratedDeriv k f) (Set.Icc (min x₀ x) (max x₀ x)))
    (hf_diff : ∀ k ≤ n, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo (min x₀ x) (max x₀ x)))
    (hφ_cont : ContinuousOn φ (Set.Icc (min x₀ x) (max x₀ x)))
    (hφ_diff : DifferentiableOn ℝ φ (Set.Ioo (min x₀ x) (max x₀ x)))
    (hφ_ne : ∀ t ∈ Set.Ioo (min x₀ x) (max x₀ x), deriv φ t ≠ 0) :
    ∃ ξ ∈ Set.Ioo (min x₀ x) (max x₀ x),
      f x - ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f x₀ / (k.factorial : ℝ) * (x - x₀) ^ k =
        (1 / (n.factorial : ℝ)) * ((φ x - φ x₀) / deriv φ ξ) *
          iteratedDeriv (n + 1) f ξ * (x - ξ) ^ n := by
  set a := min x₀ x
  set b := max x₀ x
  have hab : a < b := min_lt_max.mpr hne
  -- Auxiliary function F(t) = f(x) - ∑_{k=0}^n (f^{(k)}(t)/k!) (x - t)^k
  let F : ℝ → ℝ := taylorRemainderAux n f x
  have hF_x : F x = 0 := by
    dsimp [F, taylorRemainderAux]
    rw [Finset.sum_range_succ']
    simp
  have hF_cont : ContinuousOn F (Set.Icc a b) := by
    dsimp [F, taylorRemainderAux]
    refine continuousOn_const.sub ?_
    have hsum_cont : ∀ m : ℕ, m ≤ n + 1 →
        ContinuousOn (fun t => ∑ k ∈ Finset.range m,
          iteratedDeriv k f t / (k.factorial : ℝ) * (x - t) ^ k) (Set.Icc a b) := by
      intro m hm
      induction m with
      | zero => simpa using continuousOn_const
      | succ m ih =>
        have hterm : ContinuousOn
            (fun t => iteratedDeriv m f t / (m.factorial : ℝ) * (x - t) ^ m) (Set.Icc a b) :=
          ((hf_cont m (Nat.le_of_lt_succ hm)).div_const _).mul
            ((continuousOn_const.sub continuousOn_id).pow m)
        have hadd := ContinuousOn.add (ih (Nat.le_of_succ_le hm)) hterm
        simp_rw [Finset.sum_range_succ]
        exact hadd
    exact hsum_cont (n + 1) le_rfl
  have hF_hasDeriv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt F (-(iteratedDeriv (n + 1) f t / (n.factorial : ℝ) * (x - t) ^ n)) t := by
    intro t ht
    refine hasDerivAt_taylorRemainderAux n f x t fun k hk => ?_
    exact (hf_diff k hk).differentiableAt (isOpen_Ioo.mem_nhds ht)
  have hF_diff : DifferentiableOn ℝ F (Set.Ioo a b) :=
    fun t ht => (hF_hasDeriv t ht).differentiableAt.differentiableWithinAt
  -- Apply Cauchy's Mean Value Theorem on [a, b] via Rolle's theorem on the auxiliary function G
  let G : ℝ → ℝ := fun t => (φ b - φ a) * (F t - F a) - (F b - F a) * (φ t - φ a)
  have hG_cont : ContinuousOn G (Set.Icc a b) :=
    (continuousOn_const.mul (hF_cont.sub continuousOn_const)).sub
      (continuousOn_const.mul (hφ_cont.sub continuousOn_const))
  have hG_hasDeriv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt G ((φ b - φ a) * deriv F t - (F b - F a) * deriv φ t) t := by
    intro t ht
    have hFt : HasDerivAt F (deriv F t) t :=
      (hF_diff.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
    have hφt : HasDerivAt φ (deriv φ t) t :=
      (hφ_diff.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
    exact ((hFt.sub_const (F a)).const_mul (φ b - φ a)).sub
      ((hφt.sub_const (φ a)).const_mul (F b - F a))
  have hG_diff : DifferentiableOn ℝ G (Set.Ioo a b) :=
    fun t ht => (hG_hasDeriv t ht).differentiableAt.differentiableWithinAt
  have hG_eq : G a = G b := by dsimp [G]; ring
  obtain ⟨ξ, hξ_mem, hG_deriv⟩ := rolles_theorem G a b hab hG_cont hG_diff hG_eq
  rw [(hG_hasDeriv ξ hξ_mem).deriv] at hG_deriv
  have hcmvt : (φ b - φ a) * deriv F ξ = (F b - F a) * deriv φ ξ := by linarith
  have hφ_ξ_ne : deriv φ ξ ≠ 0 := hφ_ne ξ hξ_mem
  have hF_deriv_ξ : deriv F ξ = -(iteratedDeriv (n + 1) f ξ / (n.factorial : ℝ) * (x - ξ) ^ n) :=
    (hF_hasDeriv ξ hξ_mem).deriv
  -- Rewrite the endpoint ratio equation in terms of x₀ and x regardless of order
  have hratio : (φ x - φ x₀) * deriv F ξ = (F x - F x₀) * deriv φ ξ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ha : a = x₀ := min_eq_left hlt.le
      have hb : b = x := max_eq_right hlt.le
      rw [ha, hb] at hcmvt
      linarith
    · have ha : a = x := min_eq_right hgt.le
      have hb : b = x₀ := max_eq_left hgt.le
      rw [ha, hb] at hcmvt
      linarith
  rw [hF_x, hF_deriv_ξ] at hratio
  refine ⟨ξ, hξ_mem, ?_⟩
  change F x₀ = (1 / (n.factorial : ℝ)) * ((φ x - φ x₀) / deriv φ ξ) *
    iteratedDeriv (n + 1) f ξ * (x - ξ) ^ n
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hφ_ξ_ne, hfac_ne] at hratio ⊢
  linarith

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `taylor_general_remainder` are jointly satisfiable
for `n = 0`, `f x = x ^ 2`, `φ = id`, `x₀ = 0`, `x = 1`.
-/
lemma taylor_general_remainder_witness :
    ∃ (n : ℕ) (f φ : ℝ → ℝ) (x₀ x : ℝ),
      x₀ ≠ x ∧
      (∀ k ≤ n, ContinuousOn (iteratedDeriv k f) (Set.Icc (min x₀ x) (max x₀ x))) ∧
      (∀ k ≤ n, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo (min x₀ x) (max x₀ x))) ∧
      ContinuousOn φ (Set.Icc (min x₀ x) (max x₀ x)) ∧
      DifferentiableOn ℝ φ (Set.Ioo (min x₀ x) (max x₀ x)) ∧
      (∀ t ∈ Set.Ioo (min x₀ x) (max x₀ x), deriv φ t ≠ 0) := by
  refine ⟨0, fun x => x ^ 2, id, 0, 1, by norm_num, ?_, ?_,
    continuous_id.continuousOn, differentiable_id.differentiableOn, ?_⟩
  · intro k hk
    have : k = 0 := Nat.le_zero.mp hk
    subst this
    simpa [iteratedDeriv_zero] using (continuous_pow 2).continuousOn
  · intro k hk
    have : k = 0 := Nat.le_zero.mp hk
    subst this
    simpa [iteratedDeriv_zero] using (differentiable_pow 2).differentiableOn
  · intro t _
    simp [deriv_id]

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.taylor_general_remainder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms taylor_general_remainder

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.taylor_general_remainder_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms taylor_general_remainder_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3
