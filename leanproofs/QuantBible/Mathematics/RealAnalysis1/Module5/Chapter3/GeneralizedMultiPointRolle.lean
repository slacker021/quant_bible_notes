-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation, Chapter 3 - Mean Value Theorems
# Target: Theorem: Generalized Multi-Point Rolle Theorem
# Markdown Proof: [[Proof of the Generalized Multi-Point Rolle Theorem]]
# Primary Source: Standard Real Analysis (Module 5, Ch. 3, Generalized Multi-Point Rolle Theorem)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3

-- Zone 4: Internal Helper Lemma
/--
Auxiliary form of the generalized multi-point Rolle theorem indexed by `m : ℕ` where `n = m + 1`,
making the induction on the number of intervals direct.
-/
private lemma generalized_multi_point_rolle_succ
    (m : ℕ)
    (a b : ℝ)
    (x : Fin (m + 2) → ℝ)
    (f : ℝ → ℝ)
    (hx_mono : StrictMono x)
    (hx_mem : ∀ i, x i ∈ Set.Icc a b)
    (h_cont : ∀ k : ℕ, k ≤ m → ContinuousOn (iteratedDeriv k f) (Set.Icc a b))
    (h_zero : ∀ i, f (x i) = 0) :
    ∃ ξ ∈ Set.Ioo (x 0) (x (Fin.last (m + 1))), iteratedDeriv (m + 1) f ξ = 0 := by
  induction m generalizing f with
  | zero =>
    have hlt : x 0 < x (Fin.last 1) := hx_mono (by decide)
    have hsub : Set.Icc (x 0) (x (Fin.last 1)) ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (hx_mem 0).1 (hx_mem (Fin.last 1)).2
    have hcf : ContinuousOn f (Set.Icc (x 0) (x (Fin.last 1))) := by
      have h0 : ContinuousOn (iteratedDeriv 0 f) (Set.Icc a b) := h_cont 0 (le_refl 0)
      rw [iteratedDeriv_zero] at h0
      exact h0.mono hsub
    have heq : f (x 0) = f (x (Fin.last 1)) := by
      rw [h_zero 0, h_zero (Fin.last 1)]
    obtain ⟨ξ, hξ, hderiv⟩ := exists_deriv_eq_zero hlt hcf heq
    refine ⟨ξ, hξ, ?_⟩
    rw [iteratedDeriv_one]
    exact hderiv
  | succ m ih =>
    have h_step : ∀ i : Fin (m + 2),
        ∃ y ∈ Set.Ioo (x i.castSucc) (x i.succ), deriv f y = 0 := by
      intro i
      have hlt : x i.castSucc < x i.succ := hx_mono i.castSucc_lt_succ
      have hsub : Set.Icc (x i.castSucc) (x i.succ) ⊆ Set.Icc a b :=
        Set.Icc_subset_Icc (hx_mem i.castSucc).1 (hx_mem i.succ).2
      have hcf : ContinuousOn f (Set.Icc (x i.castSucc) (x i.succ)) := by
        have h0 : ContinuousOn (iteratedDeriv 0 f) (Set.Icc a b) := h_cont 0 (Nat.zero_le _)
        rw [iteratedDeriv_zero] at h0
        exact h0.mono hsub
      have heq : f (x i.castSucc) = f (x i.succ) := by
        rw [h_zero i.castSucc, h_zero i.succ]
      exact exists_deriv_eq_zero hlt hcf heq
    choose y hy_mem hy_zero using h_step
    have hy_mono : StrictMono y := by
      intro i j hij
      have h_le : x i.succ ≤ x j.castSucc := hx_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij)
      exact lt_of_lt_of_le (hy_mem i).2 (le_trans h_le (le_of_lt (hy_mem j).1))
    have hy_Icc : ∀ i : Fin (m + 2), y i ∈ Set.Icc a b := by
      intro i
      exact ⟨le_trans (hx_mem i.castSucc).1 (le_of_lt (hy_mem i).1),
             le_trans (le_of_lt (hy_mem i).2) (hx_mem i.succ).2⟩
    have h_cont_deriv :
        ∀ k : ℕ, k ≤ m → ContinuousOn (iteratedDeriv k (deriv f)) (Set.Icc a b) := by
      intro k hk
      have h_eq : iteratedDeriv k (deriv f) = iteratedDeriv (k + 1) f :=
        (iteratedDeriv_succ' (n := k) (f := f)).symm
      rw [h_eq]
      exact h_cont (k + 1) (Nat.succ_le_succ hk)
    obtain ⟨ξ, hξ_y, hξ_zero⟩ := ih y (deriv f) hy_mono hy_Icc h_cont_deriv hy_zero
    refine ⟨ξ, ?_, ?_⟩
    · constructor
      · exact lt_trans (hy_mem 0).1 hξ_y.1
      · have h_last : (Fin.last (m + 1)).succ = Fin.last (m + 2) := rfl
        exact lt_trans hξ_y.2 (by rw [← h_last]; exact (hy_mem (Fin.last (m + 1))).2)
    · rw [iteratedDeriv_succ']
      exact hξ_zero

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
**Generalized Multi-Point Rolle Theorem**: Given `n ≥ 1` and strictly increasing nodes
`x 0 < x 1 < ... < x n` in `[a, b]`, if `f` has continuous iterated derivatives of order
`0, 1, ..., n - 1` on `[a, b]`, `f` is `n`-times differentiable on `(a, b)`, and `f (x i) = 0`
for all `i`, then there exists `ξ ∈ (x 0, x n)` such that `iteratedDeriv n f ξ = 0`.
-/
theorem generalized_multi_point_rolle
    (a b : ℝ)
    (n : ℕ)
    (hn : 1 ≤ n)
    (x : Fin (n + 1) → ℝ)
    (f : ℝ → ℝ)
    (hx_mono : StrictMono x)
    (hx_mem : ∀ i : Fin (n + 1), x i ∈ Set.Icc a b)
    (h_cont : ∀ k : ℕ, k ≤ n - 1 → ContinuousOn (iteratedDeriv k f) (Set.Icc a b))
    (h_diff : ∀ k : ℕ, k ≤ n - 1 → DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo a b))
    (h_zero : ∀ i : Fin (n + 1), f (x i) = 0) :
    ∃ ξ ∈ Set.Ioo (x 0) (x ⟨n, Nat.lt_succ_self n⟩), iteratedDeriv n f ξ = 0 := by
  have _ := h_diff
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m =>
    exact generalized_multi_point_rolle_succ m a b x f hx_mono hx_mem h_cont h_zero

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `generalized_multi_point_rolle` are jointly satisfiable on
`[0, 1]` with `n = 1`, nodes `x = ![0, 1]`, and the non-constant quadratic `f(t) = t * (t - 1)`.
-/
lemma generalized_multi_point_rolle_witness :
    ∃ (a b : ℝ) (n : ℕ) (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ),
      1 ≤ n ∧
      StrictMono x ∧
      (∀ i : Fin (n + 1), x i ∈ Set.Icc a b) ∧
      (∀ k : ℕ, k ≤ n - 1 → ContinuousOn (iteratedDeriv k f) (Set.Icc a b)) ∧
      (∀ k : ℕ, k ≤ n - 1 → DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo a b)) ∧
      (∀ i : Fin (n + 1), f (x i) = 0) := by
  refine ⟨0, 1, 1, ![0, 1], fun t => t * (t - 1), le_refl 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> norm_num
  · intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    rw [iteratedDeriv_zero]
    exact (continuous_id.mul (continuous_id.sub continuous_const)).continuousOn
  · intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    rw [iteratedDeriv_zero]
    exact (differentiable_id.mul (differentiable_id.sub_const 1)).differentiableOn
  · intro i
    fin_cases i <;> norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.generalized_multi_point_rolle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms generalized_multi_point_rolle

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.generalized_multi_point_rolle_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms generalized_multi_point_rolle_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3
