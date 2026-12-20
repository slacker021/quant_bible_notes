-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 3 - Mean Value Theorems
# Target: Proposition 1: Finite Difference Mean Value Representation
# Markdown Proof: [[Proof of the Finite Difference Mean Value Representation]]
# Primary Source: Standard real analysis / finite-difference theory (inductive application of
  Lagrange's Mean Value Theorem)
# Signature Fidelity Note: Every premise mirrors Proposition 1 of the Markdown statement:
  `n : ℕ` with `hn : 1 ≤ n`, `f : ℝ → ℝ`, `x₀ h : ℝ` with `hh : h ≠ 0`, continuity of
  `iteratedDeriv k f` on `Set.Icc (min x₀ (x₀ + n * h)) (max x₀ (x₀ + n * h))` for all `k < n`,
  and differentiability of `iteratedDeriv k f` on
  `Set.Ioo (min x₀ (x₀ + n * h)) (max x₀ (x₀ + n * h))` for all `k < n`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3

-- Zone 3: Local Definitions
/--
The `n`-th order forward finite difference operator:
`Δⁿ f(x₀; hⁿ) = ∑_{j=0}^{n} (-1)^(n - j) * C(n, j) * f(x₀ + j * h)`.
-/
noncomputable def fwdDiff (n : ℕ) (f : ℝ → ℝ) (x₀ h : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ (n - j) * (Nat.choose n j : ℝ) * f (x₀ + (j : ℝ) * h)

-- Zone 4: Supporting Helper Lemmas
/--
Recurrence relation for the forward finite difference operator:
`fwdDiff (m + 1) f x₀ h = fwdDiff m f (x₀ + h) h - fwdDiff m f x₀ h`.
-/
lemma fwdDiff_succ (m : ℕ) (f : ℝ → ℝ) (x₀ h : ℝ) :
    fwdDiff (m + 1) f x₀ h = fwdDiff m f (x₀ + h) h - fwdDiff m f x₀ h := by
  unfold fwdDiff
  rw [Finset.sum_range_succ']
  have h1 :
      ∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ) * f (x₀ + h + (j : ℝ) * h) =
        ∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ) * f (x₀ + ((j + 1 : ℕ) : ℝ) * h) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    push_cast
    ring
  rw [h1]
  rw [Finset.sum_range_succ (fun j => (-1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ) *
      f (x₀ + ((j + 1 : ℕ) : ℝ) * h)) m]
  rw [Finset.sum_range_succ' (fun j => (-1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ) *
      f (x₀ + (j : ℝ) * h)) m]
  rw [Finset.sum_range_succ (fun j =>
      (-1 : ℝ) ^ (m + 1 - (j + 1)) * (Nat.choose (m + 1) (j + 1) : ℝ) *
      f (x₀ + ((j + 1 : ℕ) : ℝ) * h)) m]
  have hmid :
      ∑ j ∈ Finset.range m,
          (-1 : ℝ) ^ (m + 1 - (j + 1)) * (Nat.choose (m + 1) (j + 1) : ℝ) *
            f (x₀ + ((j + 1 : ℕ) : ℝ) * h) =
        ∑ j ∈ Finset.range m,
          (-1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ) * f (x₀ + ((j + 1 : ℕ) : ℝ) * h) -
        ∑ j ∈ Finset.range m,
          (-1 : ℝ) ^ (m - (j + 1)) * (Nat.choose m (j + 1) : ℝ) *
            f (x₀ + ((j + 1 : ℕ) : ℝ) * h) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j < m := Finset.mem_range.mp hj
    have hsub : m - j = m - (j + 1) + 1 := by omega
    have hchoose : (Nat.choose (m + 1) (j + 1) : ℝ) =
        (Nat.choose m j : ℝ) + (Nat.choose m (j + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ m j
    rw [Nat.succ_sub_succ, hchoose, hsub, pow_succ]
    ring
  rw [hmid]
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one,
    Nat.sub_zero, Nat.choose_zero_right, Nat.cast_zero, zero_mul, add_zero]
  rw [pow_succ]
  ring

private lemma exists_deriv_eq_mul_step (F : ℝ → ℝ) (x₀ h : ℝ) (hh : h ≠ 0)
    (hcont : ContinuousOn F (Set.Icc (min x₀ (x₀ + h)) (max x₀ (x₀ + h))))
    (hdiff : DifferentiableOn ℝ F (Set.Ioo (min x₀ (x₀ + h)) (max x₀ (x₀ + h)))) :
    ∃ ξ ∈ Set.Ioo (min x₀ (x₀ + h)) (max x₀ (x₀ + h)),
      F (x₀ + h) - F x₀ = deriv F ξ * h := by
  rcases lt_or_gt_of_ne hh with hneg | hpos
  · have hlt : x₀ + h < x₀ := by linarith
    have hmin : min x₀ (x₀ + h) = x₀ + h := min_eq_right hlt.le
    have hmax : max x₀ (x₀ + h) = x₀ := max_eq_left hlt.le
    rw [hmin, hmax] at hcont hdiff ⊢
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope F hlt hcont hdiff
    refine ⟨ξ, hξ, ?_⟩
    rw [hslope]
    have hne : x₀ - (x₀ + h) ≠ 0 := by linarith
    field_simp [hne]
    ring
  · have hlt : x₀ < x₀ + h := by linarith
    have hmin : min x₀ (x₀ + h) = x₀ := min_eq_left hlt.le
    have hmax : max x₀ (x₀ + h) = x₀ + h := max_eq_right hlt.le
    rw [hmin, hmax] at hcont hdiff ⊢
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope F hlt hcont hdiff
    refine ⟨ξ, hξ, ?_⟩
    rw [hslope]
    have hne : x₀ + h - x₀ ≠ 0 := by linarith
    field_simp [hne]
    ring

-- Zone 5: Primary Target Theorem
/--
Proposition 1 (Finite Difference Mean Value Representation):
For `n ≥ 1`, `h ≠ 0`, and `f : ℝ → ℝ` whose iterated derivatives of order `k < n` are
continuous on `[min x₀ (x₀ + n * h), max x₀ (x₀ + n * h)]` and differentiable on
`(min x₀ (x₀ + n * h), max x₀ (x₀ + n * h))`, there exists
`ξ ∈ (min x₀ (x₀ + n * h), max x₀ (x₀ + n * h))` such that
`fwdDiff n f x₀ h = iteratedDeriv n f ξ * h ^ n`.
-/
theorem finite_difference_mean_value
    (n : ℕ) (hn : 1 ≤ n)
    (f : ℝ → ℝ) (x₀ h : ℝ) (hh : h ≠ 0)
    (hcont : ∀ k < n, ContinuousOn (iteratedDeriv k f)
      (Set.Icc (min x₀ (x₀ + (n : ℝ) * h)) (max x₀ (x₀ + (n : ℝ) * h))))
    (hdiff : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k f)
      (Set.Ioo (min x₀ (x₀ + (n : ℝ) * h)) (max x₀ (x₀ + (n : ℝ) * h)))) :
    ∃ ξ ∈ Set.Ioo (min x₀ (x₀ + (n : ℝ) * h)) (max x₀ (x₀ + (n : ℝ) * h)),
      fwdDiff n f x₀ h = iteratedDeriv n f ξ * h ^ n := by
  induction n generalizing f x₀ with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hc0 : ContinuousOn f (Set.Icc (min x₀ (x₀ + h)) (max x₀ (x₀ + h))) := by
        simpa using hcont 0 (by omega)
      have hd0 : DifferentiableOn ℝ f (Set.Ioo (min x₀ (x₀ + h)) (max x₀ (x₀ + h))) := by
        simpa using hdiff 0 (by omega)
      obtain ⟨ξ, hξ, hval⟩ := exists_deriv_eq_mul_step f x₀ h hh hc0 hd0
      refine ⟨ξ, ?_, ?_⟩
      · simpa using hξ
      · rw [fwdDiff_succ, iteratedDeriv_one, pow_one]
        simpa [fwdDiff] using hval
    | succ k =>
      set m' := k + 1 with hm'_def
      set A := min x₀ (x₀ + ((m' + 1 : ℕ) : ℝ) * h) with hA_def
      set B := max x₀ (x₀ + ((m' + 1 : ℕ) : ℝ) * h) with hB_def
      have hAB_step : ∀ t ∈ Set.Icc (min x₀ (x₀ + h)) (max x₀ (x₀ + h)),
          ∀ j ∈ Finset.range (m' + 1), t + (j : ℝ) * h ∈ Set.Icc A B := by
        intro t ht j hj
        have hj_le : (j : ℝ) ≤ (m' : ℝ) := by
          exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        rcases lt_or_gt_of_ne hh with hneg | hpos
        · have hA : A = x₀ + ((m' + 1 : ℕ) : ℝ) * h := by
            rw [hA_def, min_eq_right]
            have : (0 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            nlinarith
          have hB : B = x₀ := by
            rw [hB_def, max_eq_left]
            have : (0 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            nlinarith
          rw [min_eq_right (by linarith), max_eq_left (by linarith)] at ht
          rw [hA, hB]
          constructor <;> push_cast <;> nlinarith [ht.1, ht.2]
        · have hA : A = x₀ := by
            rw [hA_def, min_eq_left]
            have : (0 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            nlinarith
          have hB : B = x₀ + ((m' + 1 : ℕ) : ℝ) * h := by
            rw [hB_def, max_eq_right]
            have : (0 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            nlinarith
          rw [min_eq_left (by linarith), max_eq_right (by linarith)] at ht
          rw [hA, hB]
          constructor <;> push_cast <;> nlinarith [ht.1, ht.2]
      have hAB_open : ∀ t ∈ Set.Ioo (min x₀ (x₀ + h)) (max x₀ (x₀ + h)),
          ∀ j ∈ Finset.range (m' + 1), t + (j : ℝ) * h ∈ Set.Ioo A B := by
        intro t ht j hj
        have hj_le : (j : ℝ) ≤ (m' : ℝ) := by
          exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        rcases lt_or_gt_of_ne hh with hneg | hpos
        · have hA : A = x₀ + ((m' + 1 : ℕ) : ℝ) * h := by
            rw [hA_def, min_eq_right]
            have : (0 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            nlinarith
          have hB : B = x₀ := by
            rw [hB_def, max_eq_left]
            have : (0 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            nlinarith
          rw [min_eq_right (by linarith), max_eq_left (by linarith)] at ht
          rw [hA, hB]
          constructor <;> push_cast <;> nlinarith [ht.1, ht.2]
        · have hA : A = x₀ := by
            rw [hA_def, min_eq_left]
            have : (0 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            nlinarith
          have hB : B = x₀ + ((m' + 1 : ℕ) : ℝ) * h := by
            rw [hB_def, max_eq_right]
            have : (0 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            nlinarith
          rw [min_eq_left (by linarith), max_eq_right (by linarith)] at ht
          rw [hA, hB]
          constructor <;> push_cast <;> nlinarith [ht.1, ht.2]
      let F : ℝ → ℝ := fun t => fwdDiff m' f t h
      have hF_cont : ContinuousOn F (Set.Icc (min x₀ (x₀ + h)) (max x₀ (x₀ + h))) := by
        unfold F fwdDiff
        suffices ∀ s : Finset ℕ,
            (∀ j ∈ s, ∀ t ∈ Set.Icc (min x₀ (x₀ + h)) (max x₀ (x₀ + h)),
              t + (j : ℝ) * h ∈ Set.Icc A B) →
            ContinuousOn (fun t => ∑ j ∈ s,
              (-1 : ℝ) ^ (m' - j) * (Nat.choose m' j : ℝ) * f (t + (j : ℝ) * h))
              (Set.Icc (min x₀ (x₀ + h)) (max x₀ (x₀ + h))) from
          this _ (fun j hj t ht => hAB_step t ht j hj)
        intro s hs
        induction s using Finset.cons_induction with
        | empty => simpa using continuousOn_const
        | cons a s ha ihs =>
          simp only [Finset.sum_cons]
          refine ContinuousOn.add ?_ (ihs fun j hj => hs j (Finset.mem_cons_of_mem hj))
          refine continuousOn_const.mul ?_
          exact (by simpa using hcont 0 (by omega) : ContinuousOn f (Set.Icc A B)).comp
            (continuous_id.add continuous_const).continuousOn
            fun t ht => hs a (Finset.mem_cons_self a s) t ht
      have hF_derivAt : ∀ t ∈ Set.Ioo (min x₀ (x₀ + h)) (max x₀ (x₀ + h)),
          HasDerivAt F (fwdDiff m' (deriv f) t h) t := by
        intro t ht
        unfold F fwdDiff
        refine HasDerivAt.fun_sum fun j hj => ?_
        have hmem : t + (j : ℝ) * h ∈ Set.Ioo A B := hAB_open t ht j hj
        have hdf : DifferentiableAt ℝ f (t + (j : ℝ) * h) :=
          ((by simpa using hdiff 0 (by omega) : DifferentiableOn ℝ f (Set.Ioo A B)).differentiableAt
            (isOpen_Ioo.mem_nhds hmem))
        have hlin : HasDerivAt (fun s : ℝ => s + (j : ℝ) * h) 1 t :=
          (hasDerivAt_id t).add_const ((j : ℝ) * h)
        have hcomp : HasDerivAt (fun s : ℝ => f (s + (j : ℝ) * h))
            (deriv f (t + (j : ℝ) * h)) t := by
          convert (hdf.hasDerivAt.comp t hlin) using 1
          · ext s; simp
          · ring
        exact hcomp.const_mul ((-1 : ℝ) ^ (m' - j) * (Nat.choose m' j : ℝ))
      have hF_diff : DifferentiableOn ℝ F (Set.Ioo (min x₀ (x₀ + h)) (max x₀ (x₀ + h))) :=
        fun t ht => (hF_derivAt t ht).differentiableAt.differentiableWithinAt
      obtain ⟨ξ₁, hξ₁, hF_mvt⟩ := exists_deriv_eq_mul_step F x₀ h hh hF_cont hF_diff
      have hF_deriv_eq : deriv F ξ₁ = fwdDiff m' (deriv f) ξ₁ h := (hF_derivAt ξ₁ hξ₁).deriv
      have hsub_Ioo : Set.Icc (min ξ₁ (ξ₁ + (m' : ℝ) * h)) (max ξ₁ (ξ₁ + (m' : ℝ) * h)) ⊆
          Set.Ioo A B := by
        intro y hy
        have hm'_nn : (0 : ℝ) ≤ (m' : ℝ) := Nat.cast_nonneg m'
        rcases lt_or_gt_of_ne hh with hneg | hpos
        · have hA : A = x₀ + ((m' + 1 : ℕ) : ℝ) * h := by
            rw [hA_def, min_eq_right]; nlinarith
          have hB : B = x₀ := by
            rw [hB_def, max_eq_left]; nlinarith
          rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hξ₁
          rw [min_eq_right (by nlinarith), max_eq_left (by nlinarith)] at hy
          rw [hA, hB]
          constructor <;> push_cast <;> nlinarith [hξ₁.1, hξ₁.2, hy.1, hy.2]
        · have hA : A = x₀ := by
            rw [hA_def, min_eq_left]; nlinarith
          have hB : B = x₀ + ((m' + 1 : ℕ) : ℝ) * h := by
            rw [hB_def, max_eq_right]; nlinarith
          rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hξ₁
          rw [min_eq_left (by nlinarith), max_eq_right (by nlinarith)] at hy
          rw [hA, hB]
          constructor <;> push_cast <;> nlinarith [hξ₁.1, hξ₁.2, hy.1, hy.2]
      have hcont_g : ∀ j < m', ContinuousOn (iteratedDeriv j (deriv f))
          (Set.Icc (min ξ₁ (ξ₁ + (m' : ℝ) * h)) (max ξ₁ (ξ₁ + (m' : ℝ) * h))) := by
        intro j hj
        have hEq : iteratedDeriv j (deriv f) = iteratedDeriv (j + 1) f :=
          (iteratedDeriv_succ' (n := j) (f := f)).symm
        rw [hEq]
        exact (hcont (j + 1) (by omega)).mono (hsub_Ioo.trans Set.Ioo_subset_Icc_self)
      have hdiff_g : ∀ j < m', DifferentiableOn ℝ (iteratedDeriv j (deriv f))
          (Set.Ioo (min ξ₁ (ξ₁ + (m' : ℝ) * h)) (max ξ₁ (ξ₁ + (m' : ℝ) * h))) := by
        intro j hj
        have hEq : iteratedDeriv j (deriv f) = iteratedDeriv (j + 1) f :=
          (iteratedDeriv_succ' (n := j) (f := f)).symm
        rw [hEq]
        exact (hdiff (j + 1) (by omega)).mono (Set.Ioo_subset_Icc_self.trans hsub_Ioo)
      obtain ⟨ξ, hξ, hξ_val⟩ := ih (by omega) (deriv f) ξ₁ hcont_g hdiff_g
      refine ⟨ξ, hsub_Ioo (Set.Ioo_subset_Icc_self hξ), ?_⟩
      rw [fwdDiff_succ]
      change F (x₀ + h) - F x₀ = _
      rw [hF_mvt, hF_deriv_eq, hξ_val]
      have hEq : iteratedDeriv m' (deriv f) = iteratedDeriv (m' + 1) f :=
        (iteratedDeriv_succ' (n := m') (f := f)).symm
      rw [hEq, pow_succ]
      ring

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `finite_difference_mean_value` are jointly satisfiable
by `f x = x ^ 2`, `n = 2`, `x₀ = 0`, `h = 1`.
-/
lemma finite_difference_mean_value_witness :
    ∃ (n : ℕ) (f : ℝ → ℝ) (x₀ h : ℝ),
      1 ≤ n ∧
      h ≠ 0 ∧
      (∀ k < n, ContinuousOn (iteratedDeriv k f)
        (Set.Icc (min x₀ (x₀ + (n : ℝ) * h)) (max x₀ (x₀ + (n : ℝ) * h)))) ∧
      (∀ k < n, DifferentiableOn ℝ (iteratedDeriv k f)
        (Set.Ioo (min x₀ (x₀ + (n : ℝ) * h)) (max x₀ (x₀ + (n : ℝ) * h)))) ∧
      fwdDiff n f x₀ h ≠ 0 := by
  refine ⟨2, fun x => x ^ 2, 0, 1, by omega, by norm_num, ?_, ?_, ?_⟩
  · intro k hk
    match k with
    | 0 => simpa using (continuous_pow 2).continuousOn
    | 1 =>
      have hd : deriv (fun x : ℝ => x ^ 2) = fun x : ℝ => 2 * x := by
        ext x; simp
      simpa [iteratedDeriv_one, hd] using (continuous_id.const_mul (2 : ℝ)).continuousOn
    | k + 2 => omega
  · intro k hk
    match k with
    | 0 => simpa using (differentiable_pow 2).differentiableOn
    | 1 =>
      have hd : deriv (fun x : ℝ => x ^ 2) = fun x : ℝ => 2 * x := by
        ext x; simp
      simpa [iteratedDeriv_one, hd] using (differentiable_id.const_mul (2 : ℝ)).differentiableOn
    | k + 2 => omega
  · simp [fwdDiff, Finset.sum_range_succ]
    norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.fwdDiff_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fwdDiff_succ

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.finite_difference_mean_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finite_difference_mean_value

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.finite_difference_mean_value_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finite_difference_mean_value_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3
