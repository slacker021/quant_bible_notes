-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Real Analysis 1 — Module 4: Continuity
# Chapter: Chapter 1 - Continuous Functions
# Target: Proposition: Commutation of Continuous Mappings with Accumulation Limits
# Markdown Proof: [[Proof of the Commutation of Continuous Mappings with Accumulation Limits]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 4, Section 4.1 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The function `f : E → ℝ` is represented as a total function `f : ℝ → ℝ` with all
  continuity and limit quantifiers explicitly restricted to `x ∈ E`.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1

-- Zone 4: Private Algebraic Helper Lemmas

/--
Establishes uniqueness of the punctured `ε`-`δ` functional limit at an accumulation point
`a` of `E`.
-/
private lemma functional_limit_unique
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (a L₁ L₂ : ℝ)
    (h_acc : ∀ δ > 0, ∃ x ∈ E, 0 < |x - a| ∧ |x - a| < δ)
    (h_lim₁ : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, 0 < |x - a| → |x - a| < δ → |f x - L₁| < ε)
    (h_lim₂ : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, 0 < |x - a| → |x - a| < δ → |f x - L₂| < ε) :
    L₁ = L₂ := by
  by_contra h_ne
  have h_diff_pos : 0 < |L₁ - L₂| := abs_pos.mpr (sub_ne_zero.mpr h_ne)
  have h_eps_pos : 0 < |L₁ - L₂| / 2 := by linarith
  rcases h_lim₁ (|L₁ - L₂| / 2) h_eps_pos with ⟨δ₁, hδ₁_pos, hδ₁⟩
  rcases h_lim₂ (|L₁ - L₂| / 2) h_eps_pos with ⟨δ₂, hδ₂_pos, hδ₂⟩
  have hδ_pos : 0 < min δ₁ δ₂ := lt_min hδ₁_pos hδ₂_pos
  rcases h_acc (min δ₁ δ₂) hδ_pos with ⟨x, hx_mem, hx_pos, hx_lt⟩
  have hx_lt₁ : |x - a| < δ₁ := lt_of_lt_of_le hx_lt (min_le_left δ₁ δ₂)
  have hx_lt₂ : |x - a| < δ₂ := lt_of_lt_of_le hx_lt (min_le_right δ₁ δ₂)
  have h₁ : |f x - L₁| < |L₁ - L₂| / 2 := hδ₁ x hx_mem hx_pos hx_lt₁
  have h₂ : |f x - L₂| < |L₁ - L₂| / 2 := hδ₂ x hx_mem hx_pos hx_lt₂
  have h_tri : |L₁ - L₂| ≤ |L₁ - f x| + |f x - L₂| := by
    have h_eq : L₁ - L₂ = (L₁ - f x) + (f x - L₂) := by ring
    rw [h_eq]
    exact abs_add_le (L₁ - f x) (f x - L₂)
  have h₁_symm : |L₁ - f x| = |f x - L₁| := abs_sub_comm L₁ (f x)
  linarith

-- Zone 5: Primary Target Theorems

/--
Characterizes `ε`-`δ` continuity of `f` at an accumulation point `a ∈ E` as the
existence of the punctured `ε`-`δ` functional limit of `f` at `a` on `E` and its
equality with `f a`.
-/
theorem commutation_accumulation_limits
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (a : ℝ)
    (h_mem : a ∈ E)
    (h_acc : ∀ δ > 0, ∃ x ∈ E, 0 < |x - a| ∧ |x - a| < δ) :
    (∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε) ↔
    (∃ L : ℝ,
      (∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, 0 < |x - a| → |x - a| < δ → |f x - L| < ε) ∧
      L = f a) := by
  -- Ensure the domain membership hypothesis is explicitly accounted for.
  have _ : a ∈ E := h_mem
  constructor
  · -- Sufficiency: continuity at `a` implies the punctured limit exists and equals `f a`.
    intro h_cont
    refine ⟨f a, ?_, rfl⟩
    intro ε hε
    rcases h_cont ε hε with ⟨δ, hδ_pos, hδ⟩
    -- Confirm the punctured neighborhood of `a` in `E` is non-empty for this `δ`.
    have _ : ∃ x ∈ E, 0 < |x - a| ∧ |x - a| < δ := h_acc δ hδ_pos
    refine ⟨δ, hδ_pos, ?_⟩
    intro x hx_mem _hx_pos hx_lt
    exact hδ x hx_mem hx_lt
  · -- Necessity: a punctured limit equal to `f a` implies continuity at `a`.
    rintro ⟨L, h_lim, h_eq⟩
    subst h_eq
    intro ε hε
    rcases h_lim ε hε with ⟨δ, hδ_pos, hδ⟩
    refine ⟨δ, hδ_pos, ?_⟩
    intro x hx_mem hx_lt
    by_cases hxa : x = a
    · -- Case 1: `x = a`, so `|f x - f a| = 0 < ε`.
      subst hxa
      have h_zero : |f x - f x| = 0 := by simp
      linarith
    · -- Case 2: `x ≠ a`, so `0 < |x - a| < δ`.
      have hx_pos : 0 < |x - a| := abs_pos.mpr (sub_ne_zero.mpr hxa)
      exact hδ x hx_mem hx_pos hx_lt

/--
Establishes that the identity mapping satisfies the punctured `ε`-`δ` limit
`lim_{E ∋ x → a} x = a` at any point `a` of `E`.
-/
lemma id_has_accumulation_limit
    (E : Set ℝ)
    (a : ℝ) :
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, 0 < |x - a| → |x - a| < δ → |x - a| < ε := by
  intro ε hε
  exact ⟨ε, hε, fun _ _ _ hx_lt => hx_lt⟩

/--
Derives the operator commutation law `lim_{E ∋ x → a} f(x) = f(lim_{E ∋ x → a} x)`:
whenever `f` is `ε`-`δ` continuous at an accumulation point `a ∈ E` and `L` is the
punctured `ε`-`δ` limit of the identity mapping at `a` on `E`, the punctured `ε`-`δ`
limit of `f` at `a` on `E` equals `f L`.
-/
theorem commutation_law_of_continuous_mapping
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (a L : ℝ)
    (h_mem : a ∈ E)
    (h_acc : ∀ δ > 0, ∃ x ∈ E, 0 < |x - a| ∧ |x - a| < δ)
    (h_cont : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε)
    (h_id_lim : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, 0 < |x - a| → |x - a| < δ → |x - L| < ε) :
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, 0 < |x - a| → |x - a| < δ → |f x - f L| < ε := by
  have h_id_a := id_has_accumulation_limit E a
  have h_L_eq_a : L = a := functional_limit_unique E id a L a h_acc h_id_lim h_id_a
  have h_iff := commutation_accumulation_limits E f a h_mem h_acc
  rcases h_iff.mp h_cont with ⟨M, h_lim_M, h_M_eq⟩
  rw [h_L_eq_a, ← h_M_eq]
  exact h_lim_M

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that all premises of `commutation_accumulation_limits` are jointly satisfiable
by the non-constant affine mapping `f(x) = 2x + 1` on the non-degenerate closed interval
`[0, 1]` at the accumulation point `a = 0`.
-/
lemma commutation_accumulation_limits_witness :
    ∃ (E : Set ℝ) (f : ℝ → ℝ) (a : ℝ),
      a ∈ E ∧
      (∀ δ > 0, ∃ x ∈ E, 0 < |x - a| ∧ |x - a| < δ) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε) ∧
      E.Nonempty ∧
      (∃ x₁ ∈ E, ∃ x₂ ∈ E, f x₁ ≠ f x₂) := by
  refine ⟨Set.Icc (0 : ℝ) 1, fun x => 2 * x + 1, 0, ?_, ?_, ?_, ?_, ?_⟩
  · -- `0 ∈ [0, 1]`.
    exact ⟨by norm_num, by norm_num⟩
  · -- `0` is an accumulation point of `[0, 1]`.
    intro δ hδ_pos
    let x : ℝ := min (δ / 2) (1 / 2)
    have hx_pos : 0 < x := lt_min (by linarith) (by norm_num)
    have hx_le_one : x ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
    have hx_lt_delta : x < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hx_abs : |x - 0| = x := by
      rw [sub_zero, abs_of_pos hx_pos]
    refine ⟨x, ⟨le_of_lt hx_pos, hx_le_one⟩, ?_, ?_⟩
    · rw [hx_abs]; exact hx_pos
    · rw [hx_abs]; exact hx_lt_delta
  · -- `f(x) = 2x + 1` is `ε`-`δ` continuous at `0`.
    intro ε hε_pos
    refine ⟨ε / 2, by linarith, ?_⟩
    intro x _ hx_lt
    have h_calc : |(2 * x + 1) - (2 * 0 + 1)| = 2 * |x - 0| := by
      calc
        |(2 * x + 1) - (2 * 0 + 1)| = |2 * (x - 0)| := by ring_nf
        _ = |2| * |x - 0| := abs_mul 2 (x - 0)
        _ = 2 * |x - 0| := by norm_num
    rw [h_calc]
    linarith
  · -- `[0, 1]` is non-empty.
    exact ⟨0, by norm_num, by norm_num⟩
  · -- `f` is non-constant on `[0, 1]`.
    refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.commutation_accumulation_limits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms commutation_accumulation_limits

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.id_has_accumulation_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms id_has_accumulation_limit

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.commutation_law_of_continuous_mapping' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms commutation_law_of_continuous_mapping

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.commutation_accumulation_limits_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms commutation_accumulation_limits_witness

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1
