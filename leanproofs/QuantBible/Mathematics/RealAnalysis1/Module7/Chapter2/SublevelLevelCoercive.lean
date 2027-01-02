import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Basic

/-!
# Volume: Mathematics / Real Analysis 1
# Chapter: Module 7 - Multivariate Functions, Limits, and Continuity / Chapter 2
# Target: Proposition: Sublevel, Level, and Coercive Compactness Properties of Continuous Functions
# Markdown Proof: [[Proof of the Sublevel, Level, and Coercive Compactness Properties ...]]
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2

open Metric Set

-- Zone 3: Novel Domain Definitions and Bridge Lemmas (None required; canonical Mathlib types used)

-- Zone 4: Private Algebraic Helper Lemmas (None required)

-- Zone 5: Primary Target Theorems

/--
Proposition 1: For a continuous function $f : \mathbb{R}^m \to \mathbb{R}$ and $c \in \mathbb{R}$,
the strict sublevel set $\{x \in \mathbb{R}^m \mid f(x) < c\}$ is open in $\mathbb{R}^m$.
-/
theorem strict_sublevel_isOpen
    {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : ℝ)
    (hf : Continuous f) :
    IsOpen {x : EuclideanSpace ℝ (Fin m) | f x < c} := by
  exact isOpen_Iio.preimage hf

/--
Proposition 2a: For a continuous function $f : \mathbb{R}^m \to \mathbb{R}$ and $c \in \mathbb{R}$,
the sublevel set $\{x \in \mathbb{R}^m \mid f(x) \le c\}$ is closed in $\mathbb{R}^m$.
-/
theorem sublevel_isClosed
    {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : ℝ)
    (hf : Continuous f) :
    IsClosed {x : EuclideanSpace ℝ (Fin m) | f x ≤ c} := by
  have h_open : IsOpen {x : EuclideanSpace ℝ (Fin m) | c < f x} := isOpen_Ioi.preimage hf
  have h_eq : {x : EuclideanSpace ℝ (Fin m) | f x ≤ c} =
      {x : EuclideanSpace ℝ (Fin m) | c < f x}ᶜ := by
    ext x
    simp [not_lt]
  rw [h_eq]
  exact h_open.isClosed_compl

/--
Proposition 2b: For a continuous function $f : \mathbb{R}^m \to \mathbb{R}$ and $c \in \mathbb{R}$,
the level set $\{x \in \mathbb{R}^m \mid f(x) = c\}$ is closed in $\mathbb{R}^m$.
-/
theorem level_isClosed
    {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : ℝ)
    (hf : Continuous f) :
    IsClosed {x : EuclideanSpace ℝ (Fin m) | f x = c} := by
  have h1 : IsClosed {x : EuclideanSpace ℝ (Fin m) | f x ≤ c} := sublevel_isClosed f c hf
  have h2 : IsClosed {x : EuclideanSpace ℝ (Fin m) | -f x ≤ -c} :=
    sublevel_isClosed (fun x => -f x) (-c) hf.neg
  have h_eq : {x : EuclideanSpace ℝ (Fin m) | f x = c} =
      {x : EuclideanSpace ℝ (Fin m) | f x ≤ c} ∩
      {x : EuclideanSpace ℝ (Fin m) | -f x ≤ -c} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, neg_le_neg_iff]
    exact le_antisymm_iff
  rw [h_eq]
  exact h1.inter h2

/--
Proposition 3a: For a continuous coercive function $f : \mathbb{R}^m \to \mathbb{R}$
(satisfying $\lim_{x \to \infty} f(x) = +\infty$) and $c \in \mathbb{R}$,
the sublevel set $\{x \in \mathbb{R}^m \mid f(x) \le c\}$ is compact in $\mathbb{R}^m$.
-/
theorem coercive_sublevel_isCompact
    {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : ℝ)
    (hf : Continuous f)
    (hcoerc : ∀ M : ℝ, ∃ r : ℝ, 0 < r ∧
      ∀ x : EuclideanSpace ℝ (Fin m), r < ‖x‖ → M < f x) :
    IsCompact {x : EuclideanSpace ℝ (Fin m) | f x ≤ c} := by
  obtain ⟨r, _hr_pos, hr⟩ := hcoerc (c + 1)
  have h_sub : {x : EuclideanSpace ℝ (Fin m) | f x ≤ c} ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h_gt
    push Not at h_gt
    have hfx : c + 1 < f x := hr x h_gt
    have hx' : f x ≤ c := hx
    linarith
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) r).of_isClosed_subset
    (sublevel_isClosed f c hf) h_sub

/--
Proposition 3b: For a continuous coercive function $f : \mathbb{R}^m \to \mathbb{R}$
(satisfying $\lim_{x \to \infty} f(x) = +\infty$) and $c \in \mathbb{R}$,
the level set $\{x \in \mathbb{R}^m \mid f(x) = c\}$ is compact in $\mathbb{R}^m$.
-/
theorem coercive_level_isCompact
    {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : ℝ)
    (hf : Continuous f)
    (hcoerc : ∀ M : ℝ, ∃ r : ℝ, 0 < r ∧
      ∀ x : EuclideanSpace ℝ (Fin m), r < ‖x‖ → M < f x) :
    IsCompact {x : EuclideanSpace ℝ (Fin m) | f x = c} := by
  have h_sub : {x : EuclideanSpace ℝ (Fin m) | f x = c} ⊆
      {x : EuclideanSpace ℝ (Fin m) | f x ≤ c} := by
    intro x hx
    exact le_of_eq hx
  exact (coercive_sublevel_isCompact f c hf hcoerc).of_isClosed_subset
    (level_isClosed f c hf) h_sub

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the hypotheses of `strict_sublevel_isOpen`, `sublevel_isClosed`,
`level_isClosed`, `coercive_sublevel_isCompact`, and `coercive_level_isCompact`
are jointly satisfied by $f(x) = \|x\|^2$ on $\mathbb{R}^1$ and $c = 1$.
-/
lemma sublevel_level_coercive_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (c : ℝ),
      Continuous f ∧
      IsOpen {x | f x < c} ∧
      IsClosed {x | f x ≤ c} ∧
      IsClosed {x | f x = c} ∧
      IsCompact {x | f x ≤ c} ∧
      IsCompact {x | f x = c} := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => ‖x‖ ^ 2
  have hf : Continuous f := continuous_norm.pow 2
  have hcoerc : ∀ M : ℝ, ∃ r : ℝ, 0 < r ∧
      ∀ x : EuclideanSpace ℝ (Fin 1), r < ‖x‖ → M < f x := by
    intro M
    refine ⟨max 1 (|M| + 1), lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
    intro x hx
    have h1 : 1 < ‖x‖ := lt_of_le_of_lt (le_max_left _ _) hx
    have h2 : |M| + 1 < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) hx
    have h_sq : ‖x‖ < ‖x‖ ^ 2 := by nlinarith
    have h_M : M ≤ |M| := le_abs_self M
    linarith
  exact ⟨f, 1, hf,
    strict_sublevel_isOpen f 1 hf,
    sublevel_isClosed f 1 hf,
    level_isClosed f 1 hf,
    coercive_sublevel_isCompact f 1 hf hcoerc,
    coercive_level_isCompact f 1 hf hcoerc⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.strict_sublevel_isOpen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms strict_sublevel_isOpen

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.sublevel_isClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sublevel_isClosed

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.level_isClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms level_isClosed

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.coercive_sublevel_isCompact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coercive_sublevel_isCompact

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.coercive_level_isCompact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coercive_level_isCompact

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.sublevel_level_coercive_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sublevel_level_coercive_witness

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2
