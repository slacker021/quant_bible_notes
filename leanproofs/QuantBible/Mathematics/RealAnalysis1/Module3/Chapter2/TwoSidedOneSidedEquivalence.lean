import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Equivalence of Two-Sided and One-Sided Limits

Formalizes `Proof of the Equivalence of Two-Sided and One-Sided Limits.md`:
For $f : \mathbb{R} \to \mathbb{R}$, $E \subseteq \mathbb{R}$, and $a, A \in \mathbb{R}$,
$\lim_{E \ni x \to a} f(x) = A$ iff both $\lim_{E \ni x \to a^-} f(x) = A$ and
$\lim_{E \ni x \to a^+} f(x) = A$.
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2

/-- `tso_hasLimit E a f A` expresses the two-sided limit $\lim_{E \ni x \to a} f(x) = A$. -/
def tso_hasLimit (E : Set ℝ) (a : ℝ) (f : ℝ → ℝ) (A : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, 0 < |x - a| ∧ |x - a| < δ → |f x - A| < ε

/-- `tso_hasLeftLimit E a f A` expresses the left-hand limit $\lim_{E \ni x \to a^-} f(x) = A$. -/
def tso_hasLeftLimit (E : Set ℝ) (a : ℝ) (f : ℝ → ℝ) (A : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, a - δ < x ∧ x < a → |f x - A| < ε

/-- `tso_hasRightLimit E a f A` expresses the right-hand limit $\lim_{E \ni x \to a^+} f(x) = A$. -/
def tso_hasRightLimit (E : Set ℝ) (a : ℝ) (f : ℝ → ℝ) (A : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, a < x ∧ x < a + δ → |f x - A| < ε

/-- **Theorem (Two-Sided and One-Sided Limit Equivalence):**
The two-sided limit $\lim_{x \to a} f(x) = A$ exists if and only if both one-sided limits
exist and equal $A$. -/
theorem two_sided_one_sided_equivalence
    {E : Set ℝ} {a A : ℝ} {f : ℝ → ℝ} :
    tso_hasLimit E a f A ↔ tso_hasLeftLimit E a f A ∧ tso_hasRightLimit E a f A := by
  constructor
  · intro hlim
    constructor
    · intro ε hε
      obtain ⟨δ, hδ, hbound⟩ := hlim ε hε
      refine ⟨δ, hδ, fun x hxE ⟨hl, hr⟩ => hbound x hxE ?_⟩
      constructor
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    · intro ε hε
      obtain ⟨δ, hδ, hbound⟩ := hlim ε hε
      refine ⟨δ, hδ, fun x hxE ⟨hl, hr⟩ => hbound x hxE ?_⟩
      constructor
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
  · rintro ⟨hleft, hright⟩ ε hε
    obtain ⟨δ₁, hδ₁, hbound₁⟩ := hleft ε hε
    obtain ⟨δ₂, hδ₂, hbound₂⟩ := hright ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    intro x hxE ⟨hpos, hlt⟩
    rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp hpos)) with hneg | hgt
    · have hx_lt : x < a := by linarith
      have hx_gt : a - min δ₁ δ₂ < x := by
        rw [abs_of_neg (by linarith)] at hlt; linarith
      exact hbound₁ x hxE ⟨by linarith [min_le_left δ₁ δ₂], hx_lt⟩
    · have hx_gt : a < x := by linarith
      have hx_lt : x < a + min δ₁ δ₂ := by
        rw [abs_of_pos (by linarith)] at hlt; linarith
      exact hbound₂ x hxE ⟨hx_gt, by linarith [min_le_right δ₁ δ₂]⟩

/-- Non-vacuity witness: the identity function $f(x) = x$ on $\mathbb{R}$ satisfies
$\lim_{x \to 0} x = 0$ via both one-sided limits being $0$. -/
example : tso_hasLimit Set.univ 0 (fun x : ℝ => x) 0 := by
  rw [two_sided_one_sided_equivalence]
  constructor
  · intro ε hε
    exact ⟨ε, hε, fun x _ ⟨hl, hr⟩ => by rw [sub_zero, abs_of_neg hr]; linarith⟩
  · intro ε hε
    exact ⟨ε, hε, fun x _ ⟨hl, hr⟩ => by rw [sub_zero, abs_of_pos hl]; linarith⟩

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.two_sided_one_sided_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_sided_one_sided_equivalence

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2
