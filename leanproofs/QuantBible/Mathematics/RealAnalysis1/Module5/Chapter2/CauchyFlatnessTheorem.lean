-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 2 - Derivatives and Algebraic Operations
# Target: The Cauchy Flatness Theorem
# Markdown Proof: [[Proof of The Cauchy Flatness Theorem]]
# Primary Source: Quant Bible Real Analysis 1, Module 5, Chapter 2
# Signature Fidelity Note: Every premise mirrors the Markdown statement block:
  `cauchyFlat : ℝ → ℝ` represents $f(x) = e^{-1/x^2}$ for $x \neq 0$ and $f(0) = 0$.
  The theorem proves `ContDiff ℝ (⊤ : ℕ∞) cauchyFlat` ($f \in C^\infty(\mathbb{R})$) and
  `∀ n : ℕ, iteratedDeriv n cauchyFlat 0 = 0` ($f^{(n)}(0) = 0$ for all $n \in \mathbb{N}$).
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2

-- Zone 3: Definitions
/-- Cauchy's flat function $f(x) = e^{-1/x^2}$ for $x \neq 0$, and $f(0) = 0$. -/
noncomputable def cauchyFlat (x : ℝ) : ℝ :=
  if x = 0 then 0 else Real.exp (-1 / x ^ 2)

-- Zone 4: Helper Lemmas
/-- `cauchyFlat` agrees everywhere with `expNegInvGlue (x ^ 2)`. -/
private lemma cauchyFlat_eq_expNegInvGlue_sq (x : ℝ) :
    cauchyFlat x = expNegInvGlue (x ^ 2) := by
  by_cases hx : x = 0
  · subst hx
    simp [cauchyFlat, expNegInvGlue.zero_of_nonpos]
  · have hpos : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    simp only [cauchyFlat, ite_eq_right hx, expNegInvGlue, ite_eq_right (not_le.mpr hpos)]
    congr 1
    field_simp

/-- Every iterated derivative of `expNegInvGlue` vanishes at `0`. -/
private lemma iteratedDeriv_expNegInvGlue_zero (n : ℕ) :
    iteratedDeriv n expNegInvGlue 0 = 0 := by
  have h_cont : Continuous (iteratedDeriv n expNegInvGlue) :=
    (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).continuous_iteratedDeriv n (by simp)
  have h_zero_neg : ∀ x < 0, iteratedDeriv n expNegInvGlue x = 0 := by
    intro x hx
    have h_ev : expNegInvGlue =ᶠ[nhds x] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
      exact expNegInvGlue.zero_of_nonpos (le_of_lt hy)
    rw [h_ev.iteratedDeriv_eq]
    cases n with
    | zero => simp
    | succ k => simp
  have h_tendsto : Filter.Tendsto (iteratedDeriv n expNegInvGlue) (nhdsWithin 0 (Set.Iio 0))
      (nhds (iteratedDeriv n expNegInvGlue 0)) :=
    h_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h_tendsto_zero : Filter.Tendsto (iteratedDeriv n expNegInvGlue)
      (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (h_zero_neg x hx).symm
  exact tendsto_nhds_unique h_tendsto h_tendsto_zero

/-- For any `C^∞` function `g : ℝ → ℝ` with all derivatives vanishing at `0` and any `k : ℕ`,
all iterated derivatives of `fun x => x ^ k * g (x ^ 2)` vanish at `0`. -/
private lemma iteratedDeriv_pow_mul_comp_sq_zero :
    ∀ n : ℕ, ∀ (g : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) g → (∀ m : ℕ, iteratedDeriv m g 0 = 0) →
    ∀ k : ℕ, iteratedDeriv n (fun x : ℝ => x ^ k * g (x ^ 2)) 0 = 0 := by
  intro n
  induction n with
  | zero =>
    intro g _ h0 k
    cases k with
    | zero =>
      simp only [iteratedDeriv_zero, pow_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      exact h0 0
    | succ k' =>
      simp
  | succ n ih =>
    intro g hg h0 k
    let f1 : ℝ → ℝ := fun x =>
      match k with
      | 0 => 0
      | k' + 1 => ((k' + 1 : ℕ) : ℝ) * (x ^ k' * g (x ^ 2))
    let f2 : ℝ → ℝ := fun x => 2 * (x ^ (k + 1) * deriv g (x ^ 2))
    have h_deriv_eq : deriv (fun x : ℝ => x ^ k * g (x ^ 2)) = f1 + f2 := by
      funext x
      have h_pow : HasDerivAt (fun y : ℝ => y ^ k) (k * x ^ (k - 1)) x :=
        hasDerivAt_pow k x
      have h_sq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have h_g : HasDerivAt g (deriv g (x ^ 2)) (x ^ 2) :=
        (hg.differentiable (by simp) (x ^ 2)).hasDerivAt
      have h_comp : HasDerivAt (fun y : ℝ => g (y ^ 2)) (deriv g (x ^ 2) * (2 * x)) x :=
        h_g.comp x h_sq
      have h_mul := h_pow.mul h_comp
      have h_d : deriv (fun y : ℝ => y ^ k * g (y ^ 2)) x =
          ↑k * x ^ (k - 1) * g (x ^ 2) + x ^ k * (deriv g (x ^ 2) * (2 * x)) := h_mul.deriv
      rw [h_d]
      dsimp only [Pi.add_apply, f1, f2]
      cases k with
      | zero => simp; ring
      | succ k' => simp [pow_succ]; ring
    rw [iteratedDeriv_succ', h_deriv_eq]
    have h_term1_smooth : ContDiff ℝ (⊤ : ℕ∞) f1 := by
      dsimp only [f1]
      cases k with
      | zero => exact contDiff_const
      | succ k' =>
        exact contDiff_const.mul ((contDiff_id.pow k').mul (hg.comp (contDiff_id.pow 2)))
    have h_dg_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv g) :=
      (contDiff_infty_iff_deriv.mp hg).2
    have h_term2_smooth : ContDiff ℝ (⊤ : ℕ∞) f2 :=
      contDiff_const.mul ((contDiff_id.pow (k + 1)).mul (h_dg_smooth.comp (contDiff_id.pow 2)))
    rw [iteratedDeriv_add (h_term1_smooth.contDiffAt.of_le (by simp))
        (h_term2_smooth.contDiffAt.of_le (by simp))]
    have h1 : iteratedDeriv n f1 0 = 0 := by
      dsimp only [f1]
      cases k with
      | zero =>
        cases n with
        | zero => simp
        | succ m => simp
      | succ k' =>
        dsimp only
        rw [iteratedDeriv_const_mul]
        · rw [ih g hg h0 k']
          ring
        · exact ((contDiff_id.pow k').mul (hg.comp (contDiff_id.pow 2))).contDiffAt.of_le (by simp)
    have h2 : iteratedDeriv n f2 0 = 0 := by
      dsimp only [f2]
      rw [iteratedDeriv_const_mul]
      · have h_dg_zero : ∀ m : ℕ, iteratedDeriv m (deriv g) 0 = 0 := by
          intro m
          rw [← iteratedDeriv_succ']
          exact h0 (m + 1)
        have := ih (deriv g) h_dg_smooth h_dg_zero (k + 1)
        rw [this]
        ring
      · exact ((contDiff_id.pow (k + 1)).mul
          (h_dg_smooth.comp (contDiff_id.pow 2))).contDiffAt.of_le (by simp)
    rw [h1, h2, add_zero]

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/-- Cauchy's flat function is infinitely differentiable on all of `ℝ`. -/
theorem cauchyFlat_contDiff : ContDiff ℝ (⊤ : ℕ∞) cauchyFlat := by
  have h_eq : cauchyFlat = fun x : ℝ => expNegInvGlue (x ^ 2) :=
    funext cauchyFlat_eq_expNegInvGlue_sq
  rw [h_eq]
  exact (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.pow 2)

/-- Every iterated derivative of Cauchy's flat function vanishes at `0`. -/
theorem cauchyFlat_iteratedDeriv_zero (n : ℕ) :
    iteratedDeriv n cauchyFlat 0 = 0 := by
  have h_eq : cauchyFlat = fun x : ℝ => x ^ 0 * expNegInvGlue (x ^ 2) := by
    funext x
    simp [cauchyFlat_eq_expNegInvGlue_sq]
  rw [h_eq]
  exact iteratedDeriv_pow_mul_comp_sq_zero n expNegInvGlue
    (expNegInvGlue.contDiff (n := (⊤ : ℕ∞)))
    iteratedDeriv_expNegInvGlue_zero
    0

/-- Combined statement of the Cauchy Flatness Theorem:
`cauchyFlat` is `C^∞` on `ℝ` and all of its derivatives vanish at `0`. -/
theorem cauchy_flatness_theorem :
    ContDiff ℝ (⊤ : ℕ∞) cauchyFlat ∧ ∀ n : ℕ, iteratedDeriv n cauchyFlat 0 = 0 :=
  ⟨cauchyFlat_contDiff, cauchyFlat_iteratedDeriv_zero⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that `cauchyFlat` is genuinely non-trivial (not the identically zero
function): it takes strictly positive values away from `0` while vanishing at `0`.
-/
lemma cauchy_flatness_witness :
    cauchyFlat 0 = 0 ∧ cauchyFlat 1 ≠ 0 ∧ 0 < cauchyFlat 1 := by
  refine ⟨by simp [cauchyFlat], by simp [cauchyFlat], ?_⟩
  simpa [cauchyFlat] using Real.exp_pos (-1)

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.cauchyFlat_contDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchyFlat_contDiff

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.cauchyFlat_iteratedDeriv_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchyFlat_iteratedDeriv_zero

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.cauchy_flatness_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchy_flatness_theorem

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.cauchy_flatness_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchy_flatness_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2
