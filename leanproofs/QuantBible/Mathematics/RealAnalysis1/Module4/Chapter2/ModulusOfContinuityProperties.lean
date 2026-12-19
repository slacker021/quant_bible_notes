-- Zone 1: Targeted Imports (Anchored to lakefile.toml)
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.ENNReal.Real
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Volume: Mathematics / Real Analysis 1 / Module 4 - Continuity
# Chapter: Chapter 2
# Target: Proposition: Fundamental Properties of the Modulus of Continuity
# Markdown Proof: [[Proof of Fundamental Properties of the Modulus of Continuity]]
# Primary Source: Tao, *Analysis I*, 4th ed., 2022, Chapter 9 (Continuity), Section 9.9;
  Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Chapter 4 (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: None.
  The function `f : E → ℝ` is represented as a total function `f : ℝ → ℝ` constrained to `E`.
  The extended non-negative real line `[0, ∞]` is represented by `ENNReal`, with `ENNReal.ofReal`
  embedding non-negative real absolute differences `|f x₁ - f x₂|`.
  An interval in `ℝ` is represented using the canonical Mathlib predicate `Set.OrdConnected`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2

open Filter Topology

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
Defines the modulus of continuity of a real-valued function `f` restricted to a subset `E ⊆ ℝ`
at scale `δ ∈ ℝ`, taking values in `ENNReal` (`[0, ∞]`).

**Reference:** Tao, *Analysis I*, 4th ed., 2022, Chapter 9 (Continuity), Section 9.9;
Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Chapter 4 (ISBN: 978-0070542358).
-/
noncomputable def modulusOfContinuity (E : Set ℝ) (f : ℝ → ℝ) (δ : ℝ) : ENNReal :=
  sSup {r | ∃ x₁ ∈ E, ∃ x₂ ∈ E, |x₁ - x₂| ≤ δ ∧ r = ENNReal.ofReal |f x₁ - f x₂|}

/--
Verifies that `modulusOfContinuity` collapses to `0` for any constant function on a non-empty
set `E` whenever `0 ≤ δ`.
-/
lemma modulusOfContinuity_const_bridge
    (E : Set ℝ)
    (h_ne : E.Nonempty)
    (c δ : ℝ)
    (hδ : 0 ≤ δ) :
    modulusOfContinuity E (fun _ => c) δ = 0 := by
  unfold modulusOfContinuity
  apply le_antisymm
  · apply sSup_le
    rintro r ⟨x₁, -, x₂, -, -, rfl⟩
    simp
  · obtain ⟨x, hx⟩ := h_ne
    have h_mem : (0 : ENNReal) ∈
        {r | ∃ x₁ ∈ E, ∃ x₂ ∈ E, |x₁ - x₂| ≤ δ ∧ r = ENNReal.ofReal |(fun _ => c) x₁ - (fun _ => c) x₂|} := by
      refine ⟨x, hx, x, hx, ?_, ?_⟩
      · simpa using hδ
      · simp
    exact le_sSup h_mem

-- Zone 4: Private Algebraic Helper Lemmas
/--
Certifies that the oscillation of `f` between any two points of `E` at distance at most `δ`
is bounded above by `modulusOfContinuity E f δ`.
-/
private lemma le_modulusOfContinuity
    {E : Set ℝ}
    {f : ℝ → ℝ}
    {δ x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ E)
    (hx₂ : x₂ ∈ E)
    (hdist : |x₁ - x₂| ≤ δ) :
    ENNReal.ofReal |f x₁ - f x₂| ≤ modulusOfContinuity E f δ := by
  unfold modulusOfContinuity
  exact le_sSup ⟨x₁, hx₁, x₂, hx₂, hdist, rfl⟩

/--
Establishes the ordered-interval subadditivity step when `x₁ < x₂` and `x₂ - x₁ ≤ δ₁ + δ₂`.
-/
private lemma ordered_pair_step
    {I : Set ℝ}
    {f : ℝ → ℝ}
    {δ₁ δ₂ x₁ x₂ : ℝ}
    (h_ord : I.OrdConnected)
    (hδ₁ : 0 < δ₁)
    (hδ₂ : 0 < δ₂)
    (hx₁ : x₁ ∈ I)
    (hx₂ : x₂ ∈ I)
    (hlt : x₁ < x₂)
    (hdist : x₂ - x₁ ≤ δ₁ + δ₂) :
    ENNReal.ofReal |f x₁ - f x₂| ≤
      modulusOfContinuity I f δ₁ + modulusOfContinuity I f δ₂ := by
  -- Define the intermediate point `x₃ = min (x₁ + δ₁) x₂` inside `[x₁, x₂] ⊆ I`.
  set x₃ : ℝ := min (x₁ + δ₁) x₂ with hx₃_def
  have hx₃_ge : x₁ ≤ x₃ := le_min (by linarith) (le_of_lt hlt)
  have hx₃_le : x₃ ≤ x₂ := min_le_right _ _
  have hx₃_mem : x₃ ∈ I := h_ord.out hx₁ hx₂ ⟨hx₃_ge, hx₃_le⟩
  have hdist₁ : |x₁ - x₃| ≤ δ₁ := by
    rw [abs_of_nonpos (by linarith)]
    have : x₃ ≤ x₁ + δ₁ := min_le_left _ _
    linarith
  have hdist₂ : |x₃ - x₂| ≤ δ₂ := by
    rw [abs_of_nonpos (by linarith)]
    have hx₃_cases : x₃ = x₁ + δ₁ ∨ x₃ = x₂ := min_choice (x₁ + δ₁) x₂
    rcases hx₃_cases with h | h
    · linarith
    · rw [h]
      linarith
  -- Apply the real triangle inequality and lift to `ENNReal`.
  have htri : |f x₁ - f x₂| ≤ |f x₁ - f x₃| + |f x₃ - f x₂| := by
    have : f x₁ - f x₂ = (f x₁ - f x₃) + (f x₃ - f x₂) := by ring
    rw [this]
    exact abs_add_le (f x₁ - f x₃) (f x₃ - f x₂)
  calc
    ENNReal.ofReal |f x₁ - f x₂|
        ≤ ENNReal.ofReal (|f x₁ - f x₃| + |f x₃ - f x₂|) :=
          ENNReal.ofReal_le_ofReal htri
    _ = ENNReal.ofReal |f x₁ - f x₃| + ENNReal.ofReal |f x₃ - f x₂| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ modulusOfContinuity I f δ₁ + modulusOfContinuity I f δ₂ :=
          add_le_add
            (le_modulusOfContinuity hx₁ hx₃_mem hdist₁)
            (le_modulusOfContinuity hx₃_mem hx₂ hdist₂)

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
section Proposition1

/--
Establishes monotonicity of the modulus of continuity: if `E` is non-empty and `0 < δ₁ ≤ δ₂`,
then `modulusOfContinuity E f δ₁ ≤ modulusOfContinuity E f δ₂`.
-/
theorem modulusOfContinuity_mono
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (δ₁ δ₂ : ℝ)
    (h_ne : E.Nonempty)
    (hδ₁ : 0 < δ₁)
    (h_le : δ₁ ≤ δ₂) :
    modulusOfContinuity E f δ₁ ≤ modulusOfContinuity E f δ₂ := by
  have _ : E.Nonempty ∧ 0 < δ₁ := ⟨h_ne, hδ₁⟩
  -- Milestone 1: Express monotonicity via inclusion of admissible oscillation sets.
  unfold modulusOfContinuity
  apply sSup_le_sSup
  rintro r ⟨x₁, hx₁, x₂, hx₂, hdist, rfl⟩
  -- Milestone 2: Every pair within `δ₁` is automatically within `δ₂`.
  exact ⟨x₁, hx₁, x₂, hx₂, le_trans hdist h_le, rfl⟩

/--
Certifies that all premises of `modulusOfContinuity_mono` are jointly satisfiable on a
non-empty set with a non-constant function.
-/
lemma modulusOfContinuity_mono_witness :
    ∃ (E : Set ℝ) (f : ℝ → ℝ) (δ₁ δ₂ : ℝ),
      E.Nonempty ∧
      0 < δ₁ ∧
      δ₁ ≤ δ₂ ∧
      (∃ x₁ ∈ E, ∃ x₂ ∈ E, f x₁ ≠ f x₂) := by
  refine ⟨Set.Icc 0 1, id, 1 / 4, 1 / 2, ?_, by norm_num, by norm_num, ?_⟩
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, by norm_num⟩

end Proposition1

section Proposition2

/--
Establishes subadditivity of the modulus of continuity on any non-empty interval `I ⊆ ℝ`:
for `δ₁, δ₂ > 0`, `modulusOfContinuity I f (δ₁ + δ₂) ≤ modulusOfContinuity I f δ₁ + modulusOfContinuity I f δ₂`.
-/
theorem modulusOfContinuity_subadd
    (I : Set ℝ)
    (f : ℝ → ℝ)
    (δ₁ δ₂ : ℝ)
    (h_ne : I.Nonempty)
    (h_ord : I.OrdConnected)
    (hδ₁ : 0 < δ₁)
    (hδ₂ : 0 < δ₂) :
    modulusOfContinuity I f (δ₁ + δ₂) ≤
      modulusOfContinuity I f δ₁ + modulusOfContinuity I f δ₂ := by
  have _ : I.Nonempty := h_ne
  -- Milestone 1: Bound the supremum by showing every qualifying pair satisfies the inequality.
  unfold modulusOfContinuity
  apply sSup_le
  rintro r ⟨x₁, hx₁, x₂, hx₂, hdist, rfl⟩
  -- Milestone 2: Split on the ordering of `x₁` and `x₂`.
  rcases lt_trichotomy x₁ x₂ with hlt | heq | hgt
  · have hsub : x₂ - x₁ ≤ δ₁ + δ₂ := by
      have : |x₁ - x₂| = x₂ - x₁ := abs_of_neg (by linarith) |>.trans (by ring)
      linarith
    exact ordered_pair_step h_ord hδ₁ hδ₂ hx₁ hx₂ hlt hsub
  · subst heq
    simp
  · have hsub : x₁ - x₂ ≤ δ₁ + δ₂ := by
      have : |x₁ - x₂| = x₁ - x₂ := abs_of_pos (by linarith)
      linarith
    have hsym : |f x₁ - f x₂| = |f x₂ - f x₁| := abs_sub_comm (f x₁) (f x₂)
    rw [hsym]
    exact ordered_pair_step h_ord hδ₁ hδ₂ hx₂ hx₁ hgt hsub

/--
Certifies that all premises of `modulusOfContinuity_subadd` are jointly satisfiable on a
non-empty interval with a non-constant function.
-/
lemma modulusOfContinuity_subadd_witness :
    ∃ (I : Set ℝ) (f : ℝ → ℝ) (δ₁ δ₂ : ℝ),
      I.Nonempty ∧
      I.OrdConnected ∧
      0 < δ₁ ∧
      0 < δ₂ ∧
      (∃ x₁ ∈ I, ∃ x₂ ∈ I, f x₁ ≠ f x₂) := by
  refine ⟨Set.Icc 0 2, id, 1, 1, ?_, Set.ordConnected_Icc, by norm_num, by norm_num, ?_⟩
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨0, ⟨by norm_num, by norm_num⟩, 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩

end Proposition2

section Proposition3

/--
Characterizes uniform continuity of `f` on a non-empty subset `E ⊆ ℝ` by the right-hand limit
`modulusOfContinuity E f δ → 0` as `δ → 0⁺`.
-/
theorem uniformContinuousOn_iff_tendsto_modulusOfContinuity
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (h_ne : E.Nonempty) :
    UniformContinuousOn f E ↔
      Tendsto (modulusOfContinuity E f) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  constructor
  · -- Necessity: uniform continuity implies `ω_f(δ) → 0` as `δ → 0⁺`.
    intro huc
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    by_cases hε_top : ε = ⊤
    · subst hε_top
      exact Filter.Eventually.of_forall fun _ => le_top
    · -- Milestone 1: Extract a real tolerance `r = ε.toReal / 2 > 0`.
      have hε_pos_real : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      have hr_pos : 0 < ε.toReal / 2 := by positivity
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ, hδ_pos, hδ_bound⟩ := huc (ε.toReal / 2) hr_pos
      -- Milestone 2: On `(0, δ / 2)`, every pair oscillation is bounded by `ε / 2 ≤ ε`.
      have h_mem : Set.Ioo (0 : ℝ) (δ / 2) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        Ioo_mem_nhdsGT (by positivity)
      filter_upwards [h_mem] with t ht
      have h_sup_le : modulusOfContinuity E f t ≤ ENNReal.ofReal (ε.toReal / 2) := by
        unfold modulusOfContinuity
        apply sSup_le
        rintro y ⟨x₁, hx₁, x₂, hx₂, hdist, rfl⟩
        have hdist_lt : dist x₁ x₂ < δ := by
          rw [Real.dist_eq]
          linarith [ht.2]
        have hf_lt : dist (f x₁) (f x₂) < ε.toReal / 2 := hδ_bound x₁ hx₁ x₂ hx₂ hdist_lt
        rw [Real.dist_eq] at hf_lt
        exact ENNReal.ofReal_le_ofReal (le_of_lt hf_lt)
      calc
        modulusOfContinuity E f t
            ≤ ENNReal.ofReal (ε.toReal / 2) := h_sup_le
        _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal (by linarith)
        _ = ε := ENNReal.ofReal_toReal hε_top
  · -- Sufficiency: `ω_f(δ) → 0` as `δ → 0⁺` implies uniform continuity on `E`.
    intro htend
    have _ := h_ne
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    -- Milestone 1: Apply the limit definition with tolerance `ENNReal.ofReal (ε / 2) > 0`.
    have hε2_pos : 0 < ε / 2 := by positivity
    have hε_enn_pos : (0 : ENNReal) < ENNReal.ofReal (ε / 2) :=
      ENNReal.ofReal_pos.mpr hε2_pos
    have h_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        modulusOfContinuity E f t ≤ ENNReal.ofReal (ε / 2) :=
      (ENNReal.tendsto_nhds_zero.mp htend) (ENNReal.ofReal (ε / 2)) hε_enn_pos
    -- Milestone 2: Extract a positive scale `δ` on which `ω_f(δ) ≤ ε / 2 < ε`.
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev
    obtain ⟨η, hη_pos, hη_bound⟩ := h_ev
    refine ⟨η / 2, by positivity, ?_⟩
    intro x₁ hx₁ x₂ hx₂ hdist
    have h_scale_mem : η / 2 ∈ Set.Ioi (0 : ℝ) := by
      change 0 < η / 2
      positivity
    have h_scale_dist : dist (η / 2) 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith
    have h_mod_le : modulusOfContinuity E f (η / 2) ≤ ENNReal.ofReal (ε / 2) :=
      hη_bound h_scale_dist h_scale_mem
    have h_pair_le : ENNReal.ofReal |f x₁ - f x₂| ≤ ENNReal.ofReal (ε / 2) := by
      have hdist_le : |x₁ - x₂| ≤ η / 2 := by
        rw [Real.dist_eq] at hdist
        exact le_of_lt hdist
      exact le_trans (le_modulusOfContinuity hx₁ hx₂ hdist_le) h_mod_le
    have h_real_le : |f x₁ - f x₂| ≤ ε / 2 :=
      (ENNReal.ofReal_le_ofReal_iff (le_of_lt hε2_pos)).mp h_pair_le
    rw [Real.dist_eq]
    linarith

/--
Certifies that all premises of `uniformContinuousOn_iff_tendsto_modulusOfContinuity` are jointly
satisfiable on a non-empty set with a non-constant uniformly continuous function.
-/
lemma uniformContinuousOn_iff_tendsto_modulusOfContinuity_witness :
    ∃ (E : Set ℝ) (f : ℝ → ℝ),
      E.Nonempty ∧
      UniformContinuousOn f E ∧
      (∃ x₁ ∈ E, ∃ x₂ ∈ E, f x₁ ≠ f x₂) := by
  refine ⟨Set.Icc 0 1, id, ⟨0, by norm_num, by norm_num⟩, uniformContinuous_id.uniformContinuousOn, ?_⟩
  exact ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, by norm_num⟩

end Proposition3

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.modulusOfContinuity_const_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms modulusOfContinuity_const_bridge

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.modulusOfContinuity_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms modulusOfContinuity_mono

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.modulusOfContinuity_mono_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms modulusOfContinuity_mono_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.modulusOfContinuity_subadd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms modulusOfContinuity_subadd

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.modulusOfContinuity_subadd_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms modulusOfContinuity_subadd_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.uniformContinuousOn_iff_tendsto_modulusOfContinuity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformContinuousOn_iff_tendsto_modulusOfContinuity

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.uniformContinuousOn_iff_tendsto_modulusOfContinuity_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformContinuousOn_iff_tendsto_modulusOfContinuity_witness

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2
