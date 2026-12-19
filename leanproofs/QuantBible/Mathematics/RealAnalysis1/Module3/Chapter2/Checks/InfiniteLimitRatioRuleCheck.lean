import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.InfiniteLimitRatioRule

/-!
# Audit checks for `InfiniteLimitRatioRule`

Sensitivity counterexample (`c = -1 < 0` yields `-∞`, not `+∞`)
and `fail_if_success` smoke test.
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.Checks

/-- Sensitivity counterexample: when `c = -1 < 0`, `f(x) = -1`, `g(x) = x` on `(0, ∞)`,
the conclusion `f(x) / g(x) → +∞` fails (for `C = 0`, `-1 / x < 0` for all `x > 0`). -/
theorem counterexample_neg_c :
    ¬ (∀ C : ℝ, ∃ δ > 0, ∀ x ∈ {x ∈ Set.Ioi (0 : ℝ) | x ≠ 0},
        0 < |x - 0| → |x - 0| < δ → (-1 : ℝ) / x > C) := by
  intro h
  obtain ⟨δ, hδ_pos, hδ⟩ := h 0
  have hx_pos : 0 < δ / 2 := by linarith
  have hx_mem : δ / 2 ∈ {x ∈ Set.Ioi (0 : ℝ) | x ≠ 0} := ⟨hx_pos, ne_of_gt hx_pos⟩
  have habs_pos : 0 < |δ / 2 - 0| := by simpa [abs_of_pos hx_pos] using hx_pos
  have habs_lt : |δ / 2 - 0| < δ := by
    rw [sub_zero, abs_of_pos hx_pos]
    linarith
  have hgt := hδ (δ / 2) hx_mem habs_pos habs_lt
  have hneg : (-1 : ℝ) / (δ / 2) < 0 := div_neg_of_neg_of_pos (by norm_num) hx_pos
  linarith

-- Smoke test: `infiniteLimitRatioRule` must not hold without `0 < c`.
example :
    ∃ (E : Set ℝ) (a c : ℝ) (f g : ℝ → ℝ) (δ₀ : ℝ),
      0 < δ₀ ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, 0 < |x - a| → |x - a| < δ → |f x - c| < ε) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, 0 < |x - a| → |x - a| < δ → |g x| < ε) ∧
      (∀ x ∈ E, 0 < |x - a| → |x - a| < δ₀ → 0 < g x) ∧
      ¬ (∀ C : ℝ, ∃ δ > 0, ∀ x ∈ {x ∈ E | g x ≠ 0},
          0 < |x - a| → |x - a| < δ → f x / g x > C) := by
  refine ⟨Set.Ioi 0, 0, -1, fun _ => -1, fun x => x, 1, by norm_num, ?_, ?_, ?_, counterexample_neg_c⟩
  · intro ε hε
    exact ⟨1, by norm_num, fun _ _ _ _ => by simpa using hε⟩
  · intro ε hε
    exact ⟨ε, hε, fun x _ _ hlt => by simpa using hlt⟩
  · intro x hx _ _
    exact hx

/-- `fail_if_success` smoke test verifying the false conclusion is rejected. -/
example : True := by
  fail_if_success
    exact infiniteLimitRatioRule (Set.Ioi 0) 0 (-1) (fun _ => -1) (fun x => x) 1
      (by norm_num) (by norm_num)
      (fun ε hε => ⟨1, by norm_num, fun _ _ _ _ => by simpa using hε⟩)
      (fun ε hε => ⟨ε, hε, fun x _ _ hlt => by simpa using hlt⟩)
      (fun x hx _ _ => hx)
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.Checks
