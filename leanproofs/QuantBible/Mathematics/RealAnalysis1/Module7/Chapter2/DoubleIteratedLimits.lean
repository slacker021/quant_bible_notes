import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Basic

/-!
# Volume: Mathematics / Real Analysis 1
# Chapter: Module 7 - Multivariate Functions, Limits, and Continuity / Chapter 2
# Target: Theorem: Consistency of Double and Iterated Limits
# Markdown Proof: [[Proof of the Consistency of Double and Iterated Limits]]
# Primary Source: Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): `[MetricSpace Y]` for the
  general metric space codomain (which includes `ℝⁿ`).
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2

open Real

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/-- `a` is a limit point (accumulation point) of `E ⊆ ℝ`. -/
def IsLimitPointR (E : Set ℝ) (a : ℝ) : Prop :=
  ∀ r > 0, ∃ x ∈ E, 0 < |x - a| ∧ |x - a| < r

/-- Limit of `g : ℝ → Y` along `E ⊆ ℝ` as `x → a` equals `L`. -/
def HasLimitOnR {Y : Type*} [MetricSpace Y]
    (E : Set ℝ) (g : ℝ → Y) (a : ℝ) (L : Y) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, 0 < |x - a| → |x - a| < δ → dist (g x) L < ε

/-- Double limit of `f : ℝ → ℝ → Y` along `E₁ × E₂` as `(x₁, x₂) → (a₁, a₂)` equals `A`,
using the Euclidean metric `√((x₁ - a₁)² + (x₂ - a₂)²)` on `ℝ²`. -/
def HasDoubleLimitR2 {Y : Type*} [MetricSpace Y]
    (E₁ E₂ : Set ℝ) (f : ℝ → ℝ → Y) (a₁ a₂ : ℝ) (A : Y) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x₁ ∈ E₁, ∀ x₂ ∈ E₂,
    0 < Real.sqrt ((x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2) →
    Real.sqrt ((x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2) < δ →
    dist (f x₁ x₂) A < ε

-- Zone 4: Private Algebraic Helper Lemmas
private lemma sqrt_sum_sq_pos_and_lt {u v δ : ℝ} (hδ : 0 < δ)
    (hu_pos : 0 < |u|) (hu_lt : |u| < δ / Real.sqrt 2)
    (hv_lt : |v| < δ / Real.sqrt 2) :
    0 < Real.sqrt (u ^ 2 + v ^ 2) ∧ Real.sqrt (u ^ 2 + v ^ 2) < δ := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hu_sq_pos : 0 < u ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hu_pos)
  have hsum_pos : 0 < u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg v]
  have hu_sq : u ^ 2 < (δ / Real.sqrt 2) ^ 2 := by
    have h1 : |u| ^ 2 < (δ / Real.sqrt 2) ^ 2 :=
      pow_lt_pow_left₀ hu_lt (abs_nonneg u) (by norm_num)
    simpa [sq_abs] using h1
  have hv_sq : v ^ 2 < (δ / Real.sqrt 2) ^ 2 := by
    have h1 : |v| ^ 2 < (δ / Real.sqrt 2) ^ 2 :=
      pow_lt_pow_left₀ hv_lt (abs_nonneg v) (by norm_num)
    simpa [sq_abs] using h1
  have hdiv_sq : (δ / Real.sqrt 2) ^ 2 = δ ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsum_lt : u ^ 2 + v ^ 2 < δ ^ 2 := by
    rw [hdiv_sq] at hu_sq hv_sq
    linarith
  refine ⟨Real.sqrt_pos.mpr hsum_pos, ?_⟩
  rw [← Real.sqrt_sq hδ.le]
  exact Real.sqrt_lt_sqrt hsum_pos.le hsum_lt

-- Zone 5: Primary Target Theorems
/--
**Consistency of Double and Iterated Limits (`x₁ → a₁` outside, `x₂ → a₂` inside)**:
If `a₂` is a limit point of `E₂`, the double limit `lim_{(x₁,x₂)→(a₁,a₂)} f(x₁, x₂) = A` exists
on `E₁ × E₂`, and the inner limit `φ(x₁) = lim_{x₂→a₂} f(x₁, x₂)` exists for all `x₁ ∈ E₁` in
some punctured neighborhood `0 < |x₁ - a₁| < δ₂`, then `lim_{x₁→a₁} φ(x₁) = A`.
-/
theorem iterated_limit_eq_double_limit {Y : Type*} [MetricSpace Y]
    {E₁ E₂ : Set ℝ} {f : ℝ → ℝ → Y} {φ : ℝ → Y}
    {a₁ a₂ : ℝ} {A : Y} {δ₂ : ℝ}
    (ha₂ : IsLimitPointR E₂ a₂)
    (hdouble : HasDoubleLimitR2 E₁ E₂ f a₁ a₂ A)
    (hδ₂ : 0 < δ₂)
    (hφ : ∀ x₁ ∈ E₁, 0 < |x₁ - a₁| → |x₁ - a₁| < δ₂ →
      HasLimitOnR E₂ (fun x₂ => f x₁ x₂) a₂ (φ x₁)) :
    HasLimitOnR E₁ φ a₁ A := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, hdb⟩ := hdouble (ε / 2) (half_pos hε)
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hδ_div : 0 < δ / Real.sqrt 2 := div_pos hδ hsqrt2_pos
  have hsqrt2_gt_one : (1 : ℝ) < Real.sqrt 2 := by
    simpa [Real.sqrt_one] using
      Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
  refine ⟨δ / Real.sqrt 2, hδ_div, ?_⟩
  intro x₁ hx₁ hx₁_pos hx₁_lt
  have hx₁_lt_δ : |x₁ - a₁| < δ :=
    lt_trans hx₁_lt (div_lt_self hδ hsqrt2_gt_one)
  have hx₁_lt_δ₂ : |x₁ - a₁| < δ₂ := lt_of_lt_of_le hx₁_lt_δ (min_le_right _ _)
  obtain ⟨η, hη, hinner⟩ := hφ x₁ hx₁ hx₁_pos hx₁_lt_δ₂ (ε / 2) (half_pos hε)
  obtain ⟨x₂, hx₂, hx₂_pos, hx₂_lt⟩ := ha₂ (min η (δ / Real.sqrt 2)) (lt_min hη hδ_div)
  have hx₂_lt_η : |x₂ - a₂| < η := lt_of_lt_of_le hx₂_lt (min_le_left _ _)
  have hx₂_lt_div : |x₂ - a₂| < δ / Real.sqrt 2 := lt_of_lt_of_le hx₂_lt (min_le_right _ _)
  obtain ⟨hd_pos, hd_lt_δ⟩ := sqrt_sum_sq_pos_and_lt hδ hx₁_pos hx₁_lt hx₂_lt_div
  have hd_lt_δ₁ : Real.sqrt ((x₁ - a₁) ^ 2 + (x₂ - a₂) ^ 2) < δ₁ :=
    lt_of_lt_of_le hd_lt_δ (min_le_left _ _)
  have h_to_A : dist (f x₁ x₂) A < ε / 2 := hdb x₁ hx₁ x₂ hx₂ hd_pos hd_lt_δ₁
  have h_to_φ : dist (f x₁ x₂) (φ x₁) < ε / 2 := hinner x₂ hx₂ hx₂_pos hx₂_lt_η
  calc
    dist (φ x₁) A
      ≤ dist (φ x₁) (f x₁ x₂) + dist (f x₁ x₂) A := dist_triangle _ _ _
    _ = dist (f x₁ x₂) (φ x₁) + dist (f x₁ x₂) A := by rw [dist_comm (φ x₁) (f x₁ x₂)]
    _ < ε / 2 + ε / 2 := add_lt_add h_to_φ h_to_A
    _ = ε := add_halves ε

/--
**Symmetric Consistency of Double and Iterated Limits (`x₂ → a₂` outside, `x₁ → a₁` inside)**.
-/
theorem iterated_limit_swap_eq_double_limit {Y : Type*} [MetricSpace Y]
    {E₁ E₂ : Set ℝ} {f : ℝ → ℝ → Y} {ψ : ℝ → Y}
    {a₁ a₂ : ℝ} {A : Y} {δ₂ : ℝ}
    (ha₁ : IsLimitPointR E₁ a₁)
    (hdouble : HasDoubleLimitR2 E₁ E₂ f a₁ a₂ A)
    (hδ₂ : 0 < δ₂)
    (hψ : ∀ x₂ ∈ E₂, 0 < |x₂ - a₂| → |x₂ - a₂| < δ₂ →
      HasLimitOnR E₁ (fun x₁ => f x₁ x₂) a₁ (ψ x₂)) :
    HasLimitOnR E₂ ψ a₂ A := by
  have hdouble' : HasDoubleLimitR2 E₂ E₁ (fun x₂ x₁ => f x₁ x₂) a₂ a₁ A := by
    intro ε hε
    obtain ⟨δ, hδ, hdb⟩ := hdouble ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x₂ hx₂ x₁ hx₁ hpos hlt
    rw [add_comm] at hpos hlt
    exact hdb x₁ hx₁ x₂ hx₂ hpos hlt
  exact iterated_limit_eq_double_limit ha₁ hdouble' hδ₂ hψ

-- Zone 6: Non-Vacuity Witness and Axiom Audit
/-- Non-vacuity witness on `E₁ = E₂ = Set.univ`, `f x₁ x₂ = x₁ + x₂`, `a₁ = a₂ = 0`, `A = 0`. -/
lemma double_iterated_limits_nonvacuity :
    HasLimitOnR Set.univ (fun x₁ : ℝ => x₁) 0 0 := by
  refine iterated_limit_eq_double_limit
    (E₁ := Set.univ) (E₂ := Set.univ) (f := fun x₁ x₂ : ℝ => x₁ + x₂)
    (a₁ := 0) (a₂ := 0) (A := 0) (δ₂ := 1) ?_ ?_ one_pos ?_
  · intro r hr
    exact ⟨r / 2, Set.mem_univ _, by rw [sub_zero, abs_of_pos (half_pos hr)]; linarith,
      by rw [sub_zero, abs_of_pos (half_pos hr)]; linarith⟩
  · intro ε hε
    refine ⟨ε / 2, half_pos hε, ?_⟩
    intro x₁ _ x₂ _ _ hlt
    have h1 : |x₁| ≤ Real.sqrt ((x₁ - 0) ^ 2 + (x₂ - 0) ^ 2) := by
      have : x₁ ^ 2 ≤ (x₁ - 0) ^ 2 + (x₂ - 0) ^ 2 := by nlinarith [sq_nonneg x₂]
      simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt this
    have h2 : |x₂| ≤ Real.sqrt ((x₁ - 0) ^ 2 + (x₂ - 0) ^ 2) := by
      have : x₂ ^ 2 ≤ (x₁ - 0) ^ 2 + (x₂ - 0) ^ 2 := by nlinarith [sq_nonneg x₁]
      simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt this
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (abs_add_le x₁ x₂) (by linarith)
  · intro x₁ _ _ _ ε hε
    refine ⟨ε, hε, ?_⟩
    intro x₂ _ _ hlt
    simpa [Real.dist_eq, sub_zero] using hlt

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.iterated_limit_eq_double_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms iterated_limit_eq_double_limit

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.iterated_limit_swap_eq_double_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms iterated_limit_swap_eq_double_limit

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2
