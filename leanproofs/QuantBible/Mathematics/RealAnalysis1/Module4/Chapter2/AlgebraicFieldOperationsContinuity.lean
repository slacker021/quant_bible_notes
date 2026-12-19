-- Zone 1: Targeted Imports (Granular Mathlib modules and DAG upstream)
import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.LocalNeighborhoodInvarianceOfSign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Volume: Real Analysis 1 — Module 4 (Continuity)
# Chapter: Chapter 2 — Algebraic and Order Properties of Continuity
# Target: Theorem: Preservation of Continuity under Algebraic Field Operations
# Markdown Proof: [[Proof of Preservation of Continuity under Algebraic Field Operations]]
# Primary Source: Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Chapter 4,
  Theorem 4.4 and Theorem 4.9 (ISBN: 978-0070542358).
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The five parts (linear combination, product, quotient on `E₀ := {x ∈ E | g x ≠ 0}`,
  absolute value, and pointwise maximum/minimum) are stated directly in ε-δ form, which
  unifies both the isolated-point and accumulation-point cases without auxiliary predicates.
  Part 3 reuses `local_neighborhood_invariance_of_sign` from the upstream DAG module
  `LocalNeighborhoodInvarianceOfSign`. Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2

-- Zone 4: Private Algebraic Helper Lemmas
/--
Expresses the maximum of two real numbers in terms of their sum and the absolute value
of their difference.
-/
private lemma max_eq_half_sum_add_half_abs_sub (u v : ℝ) :
    max u v = (1 / 2 : ℝ) * (u + v) + (1 / 2 : ℝ) * |u - v| := by
  rcases le_total u v with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/--
Expresses the minimum of two real numbers in terms of their sum and the absolute value
of their difference.
-/
private lemma min_eq_half_sum_sub_half_abs_sub (u v : ℝ) :
    min u v = (1 / 2 : ℝ) * (u + v) + (-(1 / 2 : ℝ)) * |u - v| := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

section Part1LinearCombination

/--
Part 1: If `f` and `g` are ε-δ continuous at `a ∈ E`, then for any scalars `α, β ∈ ℝ`,
the linear combination `fun x => α * f x + β * g x` is ε-δ continuous at `a` on `E`.
-/
theorem continuity_linear_combination
    (E : Set ℝ)
    (f g : ℝ → ℝ)
    (a α β : ℝ)
    (ha : a ∈ E)
    (hf : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε)
    (hg : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |g x - g a| < ε) :
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ →
      |(α * f x + β * g x) - (α * f a + β * g a)| < ε := by
  -- The premise `a ∈ E` is retained for 1-to-1 fidelity with the Markdown statement block.
  have _ := ha
  intro ε hε
  -- Milestone 1: Allocate positive tolerances padded by `+ 1` to avoid division by zero.
  have hα_denom_pos : 0 < 2 * (|α| + 1) := by positivity
  have hβ_denom_pos : 0 < 2 * (|β| + 1) := by positivity
  let ε₁ : ℝ := ε / (2 * (|α| + 1))
  let ε₂ : ℝ := ε / (2 * (|β| + 1))
  have hε₁_pos : 0 < ε₁ := by
    dsimp [ε₁]
    positivity
  have hε₂_pos : 0 < ε₂ := by
    dsimp [ε₂]
    positivity
  -- Milestone 2: Extract δ₁, δ₂ from continuity of `f` and `g` and take their minimum.
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hf ε₁ hε₁_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hg ε₂ hε₂_pos
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, ?_⟩
  intro x hxE hx_dist
  have hx₁ : |x - a| < δ₁ := lt_of_lt_of_le hx_dist (min_le_left δ₁ δ₂)
  have hx₂ : |x - a| < δ₂ := lt_of_lt_of_le hx_dist (min_le_right δ₁ δ₂)
  have hf_bound : |f x - f a| < ε₁ := hδ₁ x hxE hx₁
  have hg_bound : |g x - g a| < ε₂ := hδ₂ x hxE hx₂
  -- Milestone 3: Bound the scaled differences using the triangle inequality.
  have h_term₁ : |α| * |f x - f a| < ε / 2 := by
    calc
      |α| * |f x - f a| ≤ |α| * ε₁ := mul_le_mul_of_nonneg_left (le_of_lt hf_bound) (abs_nonneg α)
      _ < (|α| + 1) * ε₁ := by nlinarith
      _ = ε / 2 := by
        dsimp [ε₁]
        have h_ne : |α| + 1 ≠ 0 := by positivity
        field_simp [h_ne]
  have h_term₂ : |β| * |g x - g a| < ε / 2 := by
    calc
      |β| * |g x - g a| ≤ |β| * ε₂ := mul_le_mul_of_nonneg_left (le_of_lt hg_bound) (abs_nonneg β)
      _ < (|β| + 1) * ε₂ := by nlinarith
      _ = ε / 2 := by
        dsimp [ε₂]
        have h_ne : |β| + 1 ≠ 0 := by positivity
        field_simp [h_ne]
  calc
    |(α * f x + β * g x) - (α * f a + β * g a)|
        = |α * (f x - f a) + β * (g x - g a)| := by congr 1; ring
    _ ≤ |α * (f x - f a)| + |β * (g x - g a)| := abs_add_le _ _
    _ = |α| * |f x - f a| + |β| * |g x - g a| := by rw [abs_mul, abs_mul]
    _ < ε / 2 + ε / 2 := add_lt_add h_term₁ h_term₂
    _ = ε := by ring

end Part1LinearCombination

section Part2Product

/--
Part 2: If `f` and `g` are ε-δ continuous at `a ∈ E`, then their pointwise product
`fun x => f x * g x` is ε-δ continuous at `a` on `E`.
-/
theorem continuity_product
    (E : Set ℝ)
    (f g : ℝ → ℝ)
    (a : ℝ)
    (ha : a ∈ E)
    (hf : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε)
    (hg : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |g x - g a| < ε) :
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ →
      |f x * g x - f a * g a| < ε := by
  have _ := ha
  intro ε hε
  -- Milestone 1: Obtain a local uniform bound `|f x| ≤ |f a| + 1`.
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hf 1 (by norm_num)
  -- Milestone 2: Allocate positive tolerances for `f` and `g`.
  let M : ℝ := |f a| + 1
  have hM_pos : 0 < M := by
    dsimp [M]
    positivity
  let N : ℝ := |g a| + 1
  have hN_pos : 0 < N := by
    dsimp [N]
    positivity
  let ε₁ : ℝ := ε / (2 * N)
  let ε₂ : ℝ := ε / (2 * M)
  have hε₁_pos : 0 < ε₁ := by
    dsimp [ε₁]
    positivity
  have hε₂_pos : 0 < ε₂ := by
    dsimp [ε₂]
    positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hf ε₁ hε₁_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hg ε₂ hε₂_pos
  refine ⟨min δ₀ (min δ₁ δ₂), lt_min hδ₀_pos (lt_min hδ₁_pos hδ₂_pos), ?_⟩
  intro x hxE hx_dist
  have hx₀ : |x - a| < δ₀ := lt_of_lt_of_le hx_dist (min_le_left _ _)
  have hx₁₂ : |x - a| < min δ₁ δ₂ := lt_of_lt_of_le hx_dist (min_le_right _ _)
  have hx₁ : |x - a| < δ₁ := lt_of_lt_of_le hx₁₂ (min_le_left _ _)
  have hx₂ : |x - a| < δ₂ := lt_of_lt_of_le hx₁₂ (min_le_right _ _)
  have h_fx_close : |f x - f a| < 1 := hδ₀ x hxE hx₀
  have h_fx_bound : |f x| ≤ M := by
    have h_tri : |f x| - |f a| ≤ |f x - f a| := abs_sub_abs_le_abs_sub (f x) (f a)
    dsimp [M]
    linarith
  have hf_bound : |f x - f a| < ε₁ := hδ₁ x hxE hx₁
  have hg_bound : |g x - g a| < ε₂ := hδ₂ x hxE hx₂
  -- Milestone 3: Estimate both terms in the product difference decomposition.
  have h_term₁ : |f x| * |g x - g a| < ε / 2 := by
    calc
      |f x| * |g x - g a| ≤ M * |g x - g a| :=
        mul_le_mul_of_nonneg_right h_fx_bound (abs_nonneg _)
      _ < M * ε₂ := mul_lt_mul_of_pos_left hg_bound hM_pos
      _ = ε / 2 := by
        dsimp [ε₂]
        have h_ne : M ≠ 0 := ne_of_gt hM_pos
        field_simp [h_ne]
  have h_term₂ : |f x - f a| * |g a| < ε / 2 := by
    calc
      |f x - f a| * |g a| ≤ |f x - f a| * N := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        dsimp [N]
        linarith
      _ < ε₁ * N := mul_lt_mul_of_pos_right hf_bound hN_pos
      _ = ε / 2 := by
        dsimp [ε₁]
        have h_ne : N ≠ 0 := ne_of_gt hN_pos
        field_simp [h_ne]
  calc
    |f x * g x - f a * g a|
        = |f x * (g x - g a) + (f x - f a) * g a| := by congr 1; ring
    _ ≤ |f x * (g x - g a)| + |(f x - f a) * g a| := abs_add_le _ _
    _ = |f x| * |g x - g a| + |f x - f a| * |g a| := by rw [abs_mul, abs_mul]
    _ < ε / 2 + ε / 2 := add_lt_add h_term₁ h_term₂
    _ = ε := by ring

end Part2Product

section Part3Quotient

/--
Part 3: If `f` and `g` are ε-δ continuous at `a ∈ E` and `g a ≠ 0`, then the quotient
`fun x => f x / g x` is ε-δ continuous at `a` on the natural domain
`E₀ := {x ∈ E | g x ≠ 0}`.
-/
theorem continuity_quotient
    (E : Set ℝ)
    (f g : ℝ → ℝ)
    (a : ℝ)
    (ha : a ∈ E)
    (hf : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε)
    (hg : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |g x - g a| < ε)
    (hg_ne : g a ≠ 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ {x ∈ E | g x ≠ 0}, |x - a| < δ →
      |f x / g x - f a / g a| < ε := by
  -- Milestone 1: Reuse local sign invariance to obtain a uniform lower bound `c ≤ |g x|`.
  obtain ⟨δ₀, hδ₀_pos, c, hc_pos, h_sign⟩ :=
    local_neighborhood_invariance_of_sign E g a ha hg hg_ne
  intro ε hε
  have hga_abs_pos : 0 < |g a| := abs_pos.mpr hg_ne
  let M : ℝ := |f a| + 1
  have hM_pos : 0 < M := by
    dsimp [M]
    positivity
  -- Milestone 2: Choose tolerances for `f` and `g` calibrated to `c`, `|g a|`, and `M`.
  let ε₁ : ℝ := ε * c / 2
  let ε₂ : ℝ := ε * c * |g a| / (2 * M)
  have hε₁_pos : 0 < ε₁ := by
    dsimp [ε₁]
    positivity
  have hε₂_pos : 0 < ε₂ := by
    dsimp [ε₂]
    positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hf ε₁ hε₁_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hg ε₂ hε₂_pos
  refine ⟨min δ₀ (min δ₁ δ₂), lt_min hδ₀_pos (lt_min hδ₁_pos hδ₂_pos), ?_⟩
  intro x hxE₀ hx_dist
  have hxE : x ∈ E := hxE₀.1
  have hgx_ne : g x ≠ 0 := hxE₀.2
  have hx₀ : |x - a| < δ₀ := lt_of_lt_of_le hx_dist (min_le_left _ _)
  have hx₁₂ : |x - a| < min δ₁ δ₂ := lt_of_lt_of_le hx_dist (min_le_right _ _)
  have hx₁ : |x - a| < δ₁ := lt_of_lt_of_le hx₁₂ (min_le_left _ _)
  have hx₂ : |x - a| < δ₂ := lt_of_lt_of_le hx₁₂ (min_le_right _ _)
  have hc_le_gx : c ≤ |g x| := (h_sign x hxE hx₀).2
  have hf_bound : |f x - f a| < ε₁ := hδ₁ x hxE hx₁
  have hg_bound : |g x - g a| < ε₂ := hδ₂ x hxE hx₂
  -- Milestone 3: Bound the numerator and denominator of the quotient difference.
  have h_denom_ge : c * |g a| ≤ |g x| * |g a| :=
    mul_le_mul_of_nonneg_right hc_le_gx (le_of_lt hga_abs_pos)
  have h_denom_pos : 0 < c * |g a| := mul_pos hc_pos hga_abs_pos
  have h_num₁ : |f x - f a| * |g a| < ε * (c * |g a|) / 2 := by
    calc
      |f x - f a| * |g a| < ε₁ * |g a| := mul_lt_mul_of_pos_right hf_bound hga_abs_pos
      _ = ε * (c * |g a|) / 2 := by
        dsimp [ε₁]
        ring
  have h_num₂ : |f a| * |g x - g a| < ε * (c * |g a|) / 2 := by
    calc
      |f a| * |g x - g a| ≤ M * |g x - g a| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        dsimp [M]
        linarith
      _ < M * ε₂ := mul_lt_mul_of_pos_left hg_bound hM_pos
      _ = ε * (c * |g a|) / 2 := by
        dsimp [ε₂]
        have h_ne : M ≠ 0 := ne_of_gt hM_pos
        field_simp [h_ne]
  have h_num_lt : |(f x - f a) * g a - f a * (g x - g a)| < ε * (c * |g a|) := by
    calc
      |(f x - f a) * g a - f a * (g x - g a)|
          ≤ |(f x - f a) * g a| + |f a * (g x - g a)| := abs_sub _ _
      _ = |f x - f a| * |g a| + |f a| * |g x - g a| := by rw [abs_mul, abs_mul]
      _ < ε * (c * |g a|) / 2 + ε * (c * |g a|) / 2 := add_lt_add h_num₁ h_num₂
      _ = ε * (c * |g a|) := by ring
  have h_quot_eq : f x / g x - f a / g a =
      ((f x - f a) * g a - f a * (g x - g a)) / (g x * g a) := by
    field_simp [hgx_ne, hg_ne]
    ring
  calc
    |f x / g x - f a / g a|
        = |((f x - f a) * g a - f a * (g x - g a)) / (g x * g a)| := by rw [h_quot_eq]
    _ = |(f x - f a) * g a - f a * (g x - g a)| / (|g x| * |g a|) := by
        rw [abs_div, abs_mul]
    _ ≤ |(f x - f a) * g a - f a * (g x - g a)| / (c * |g a|) :=
        div_le_div_of_nonneg_left (abs_nonneg _) h_denom_pos h_denom_ge
    _ < (ε * (c * |g a|)) / (c * |g a|) :=
        div_lt_div_of_pos_right h_num_lt h_denom_pos
    _ = ε := by
        have h_ne : c * |g a| ≠ 0 := ne_of_gt h_denom_pos
        field_simp [h_ne]

end Part3Quotient

section Part4Abs

/--
Part 4: If `f` is ε-δ continuous at `a ∈ E`, then `fun x => |f x|` is ε-δ continuous
at `a` on `E`.
-/
theorem continuity_abs
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (a : ℝ)
    (ha : a ∈ E)
    (hf : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε) :
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ →
      |(|f x| - |f a|)| < ε := by
  have _ := ha
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hf ε hε
  refine ⟨δ, hδ_pos, ?_⟩
  intro x hxE hx_dist
  -- Milestone: Apply the reverse triangle inequality `||f x| - |f a|| ≤ |f x - f a|`.
  exact lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub (f x) (f a)) (hδ x hxE hx_dist)

end Part4Abs

section Part5MaxMin

/--
Part 5: If `f` and `g` are ε-δ continuous at `a ∈ E`, then both the pointwise maximum
`fun x => max (f x) (g x)` and pointwise minimum `fun x => min (f x) (g x)` are
ε-δ continuous at `a` on `E`.
-/
theorem continuity_max_and_min
    (E : Set ℝ)
    (f g : ℝ → ℝ)
    (a : ℝ)
    (ha : a ∈ E)
    (hf : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε)
    (hg : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |g x - g a| < ε) :
    (∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ →
      |max (f x) (g x) - max (f a) (g a)| < ε) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ →
      |min (f x) (g x) - min (f a) (g a)| < ε) := by
  -- Milestone 1: Deduce continuity of `f + g`, `f - g`, and `|f - g|` via Parts 1 and 4.
  have h_sum : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ →
      |(f x + g x) - (f a + g a)| < ε := by
    simpa [one_mul] using continuity_linear_combination E f g a 1 1 ha hf hg
  have h_diff : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ →
      |(f x - g x) - (f a - g a)| < ε := by
    have h := continuity_linear_combination E f g a 1 (-1) ha hf hg
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := h ε hε
    refine ⟨δ, hδ_pos, fun x hxE hx_dist => ?_⟩
    have h_eq : (1 * f x + -1 * g x) - (1 * f a + -1 * g a) =
        (f x - g x) - (f a - g a) := by ring
    rw [← h_eq]
    exact hδ x hxE hx_dist
  have h_abs_diff : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ →
      |(|f x - g x| - |f a - g a|)| < ε :=
    continuity_abs E (fun x => f x - g x) a ha h_diff
  -- Milestone 2: Combine `f + g` and `|f - g|` with weights `(1/2, ±1/2)` via Part 1.
  constructor
  · have h_max := continuity_linear_combination E
      (fun x => f x + g x) (fun x => |f x - g x|) a (1 / 2) (1 / 2) ha h_sum h_abs_diff
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := h_max ε hε
    refine ⟨δ, hδ_pos, fun x hxE hx_dist => ?_⟩
    rw [max_eq_half_sum_add_half_abs_sub (f x) (g x),
        max_eq_half_sum_add_half_abs_sub (f a) (g a)]
    exact hδ x hxE hx_dist
  · have h_min := continuity_linear_combination E
      (fun x => f x + g x) (fun x => |f x - g x|) a (1 / 2) (-(1 / 2)) ha h_sum h_abs_diff
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := h_min ε hε
    refine ⟨δ, hδ_pos, fun x hxE hx_dist => ?_⟩
    rw [min_eq_half_sum_sub_half_abs_sub (f x) (g x),
        min_eq_half_sum_sub_half_abs_sub (f a) (g a)]
    exact hδ x hxE hx_dist

end Part5MaxMin

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all parameters and premises across Parts 1 through 5 are jointly
satisfiable by the non-constant functions `f x = x` and `g x = x + 1` on `Set.univ`
at `a = 0` with nonzero scalars `α = 2` and `β = 3`.
-/
lemma algebraic_field_operations_continuity_witness :
    ∃ (E : Set ℝ) (f g : ℝ → ℝ) (a α β : ℝ),
      a ∈ E ∧
      E.Nonempty ∧
      ({x ∈ E | g x ≠ 0}).Nonempty ∧
      (∃ x₁ ∈ E, ∃ x₂ ∈ E, f x₁ ≠ f x₂) ∧
      (∃ x₁ ∈ E, ∃ x₂ ∈ E, g x₁ ≠ g x₂) ∧
      α ≠ 0 ∧
      β ≠ 0 ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |g x - g a| < ε) ∧
      g a ≠ 0 := by
  refine ⟨Set.univ, fun x => x, fun x => x + 1, 0, 2, 3,
    Set.mem_univ 0, ⟨0, Set.mem_univ 0⟩, ⟨0, Set.mem_univ 0, by norm_num⟩,
    ?_, ?_, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  · refine ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, ?_⟩
    norm_num
  · refine ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, ?_⟩
    norm_num
  · intro ε hε
    exact ⟨ε, hε, fun x _ hx => hx⟩
  · intro ε hε
    refine ⟨ε, hε, fun x _ hx => ?_⟩
    have h_eq : |(x + 1) - (0 + 1)| = |x - 0| := by
      congr 1
      linarith
    rw [h_eq]
    exact hx

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.continuity_linear_combination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuity_linear_combination

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.continuity_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuity_product

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.continuity_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuity_quotient

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.continuity_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuity_abs

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.continuity_max_and_min' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuity_max_and_min

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.algebraic_field_operations_continuity_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms algebraic_field_operations_continuity_witness

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2
