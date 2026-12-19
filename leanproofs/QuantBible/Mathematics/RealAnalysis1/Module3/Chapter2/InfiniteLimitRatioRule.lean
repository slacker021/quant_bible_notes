import Mathlib

/-!
# Proof of the Infinite Limit Ratio Rule

Formalization of `Proof of the Infinite Limit Ratio Rule.md`:
If `E ⊆ ℝ`, `a` is a limit point of `E`, `f(x) → c > 0` as `x → a` in `E`,
and `g(x) → 0` as `x → a` in `E` with `g(x) > 0` on a punctured neighborhood
`U̇_{δ₀}(a) ∩ E`, then `f(x) / g(x) → +∞` as `x → a` in `E_g = {x ∈ E | g(x) ≠ 0}`.
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2

open Filter Set

private def puncturedLimit (E : Set ℝ) (a : ℝ) (f : ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, 0 < |x - a| → |x - a| < δ → |f x - L| < ε

private def puncturedLimitPosInf (E : Set ℝ) (a : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ C : ℝ, ∃ δ > 0, ∀ x ∈ E, 0 < |x - a| → |x - a| < δ → f x > C

/-- **Proposition (The Infinite Limit Ratio Rule):**
Let `E ⊆ ℝ`, `a : ℝ`, and `f, g : ℝ → ℝ`. Suppose `f(x) → c > 0` as `x → a` in `E`,
and `g(x) → 0` as `x → a` in `E` with `g(x) > 0` on some punctured neighborhood
`{x ∈ E | 0 < |x - a| < δ₀}`. Let `E_g = {x ∈ E | g x ≠ 0}`.
Then `f(x) / g(x) → +∞` as `x → a` in `E_g`. -/
theorem infiniteLimitRatioRule
    (E : Set ℝ) (a c : ℝ) (f g : ℝ → ℝ) (δ₀ : ℝ)
    (hc : 0 < c)
    (hδ₀ : 0 < δ₀)
    (hf : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, 0 < |x - a| → |x - a| < δ → |f x - c| < ε)
    (hg : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, 0 < |x - a| → |x - a| < δ → |g x| < ε)
    (hg_pos : ∀ x ∈ E, 0 < |x - a| → |x - a| < δ₀ → 0 < g x) :
    let E_g := {x ∈ E | g x ≠ 0}
    ∀ C : ℝ, ∃ δ > 0, ∀ x ∈ E_g, 0 < |x - a| → |x - a| < δ → f x / g x > C := by
  intro E_g C
  set M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right C 1)
  have hC_le_M : C ≤ M := le_max_left C 1
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hf (c / 2) (by linarith)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hg (c / (2 * M)) (by positivity)
  refine ⟨min δ₀ (min δ₁ δ₂), lt_min hδ₀ (lt_min hδ₁_pos hδ₂_pos), ?_⟩
  intro x hx hpos hlt
  have hxE : x ∈ E := hx.1
  have hlt₀ : |x - a| < δ₀ := lt_of_lt_of_le hlt (min_le_left _ _)
  have hlt₁ : |x - a| < δ₁ := lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hlt₂ : |x - a| < δ₂ := lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_right _ _))
  have hfx_abs : |f x - c| < c / 2 := hδ₁ x hxE hpos hlt₁
  have hfx_gt : c / 2 < f x := by
    have := (abs_lt.mp hfx_abs).1
    linarith
  have hgx_pos : 0 < g x := hg_pos x hxE hpos hlt₀
  have hgx_abs : |g x| < c / (2 * M) := hδ₂ x hxE hpos hlt₂
  have hgx_lt : g x < c / (2 * M) := by
    rwa [abs_of_pos hgx_pos] at hgx_abs
  have hinv_gt : 2 * M / c < (g x)⁻¹ := by
    have hmul : 2 * M / c * g x < 1 := by
      have hc_ne : c ≠ 0 := ne_of_gt hc
      have h1 : 2 * M / c * g x < 2 * M / c * (c / (2 * M)) :=
        mul_lt_mul_of_pos_left hgx_lt (by positivity)
      have h2 : 2 * M / c * (c / (2 * M)) = 1 := by
        field_simp [hc_ne, ne_of_gt hM_pos]
      linarith
    rw [← mul_lt_mul_iff_of_pos_right hgx_pos, inv_mul_cancel₀ (ne_of_gt hgx_pos)]
    exact hmul
  have hratio_gt : M < f x / g x := by
    rw [div_eq_mul_inv]
    have hprod : (c / 2) * (2 * M / c) < f x * (g x)⁻¹ :=
      mul_lt_mul'' hfx_gt hinv_gt (by positivity) (by positivity)
    have hsimp : (c / 2) * (2 * M / c) = M := by
      field_simp [ne_of_gt hc]
    linarith
  linarith

/-- Non-vacuity witness: `f(x) = 1`, `g(x) = x`, `a = 0`, `c = 1`, `E = (0, ∞)`. -/
theorem infiniteLimitRatioRule_nonvacuous :
    let E : Set ℝ := Set.Ioi 0
    let E_g := {x ∈ E | x ≠ 0}
    ∀ C : ℝ, ∃ δ > 0, ∀ x ∈ E_g, 0 < |x - 0| → |x - 0| < δ → (1 : ℝ) / x > C := by
  exact infiniteLimitRatioRule (Set.Ioi 0) 0 1 (fun _ => 1) (fun x => x) 1
    (by norm_num) (by norm_num)
    (fun ε hε => ⟨1, by norm_num, fun _ _ _ _ => by simpa using hε⟩)
    (fun ε hε => ⟨ε, hε, fun x _ _ hlt => by simpa using hlt⟩)
    (fun x hx _ _ => hx)

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.infiniteLimitRatioRule' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms infiniteLimitRatioRule

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2
