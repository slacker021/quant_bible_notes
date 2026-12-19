-- Zone 1: Targeted Imports (Granular Mathlib modules anchored to lakefile.toml)
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic

/-!
# Volume: Real Analysis 1
# Chapter: Module 4 - Continuity, Chapter 1
# Target: Theorem: Master Equivalence Architecture of Continuity
# Markdown Proof: [[Proof of the Master Equivalence Architecture of Continuity]]
# Primary Source: Tao, *Analysis I*, 4th ed., 2022, Chapter 9 (ISBN: 978-981-19-7261-4);
  Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Chapter 4 (ISBN: 978-0-07-054235-8)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1:
  `E : Set ℝ`, `f : ℝ → ℝ`, `a ∈ E`, and `AccPt a (𝓟 E)` (representing `a ∈ E ∩ E'`).
  Additional Lean-only technical typeclasses: None.
  Local oscillation `ω(f; S)` is valued in `ENNReal` (`[0, +∞]`) via `sSup` of
  `ENNReal.ofReal |f x₁ - f x₂|` so unbounded functions are handled without junk values.
  The accumulation point hypothesis `ha_acc` guarantees non-isolation of `a` in `E` and is
  retained in the theorem signature for exact fidelity with the Markdown statement block; the
  five-way deductive cycle itself requires only `ha_mem`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1

open Filter Topology

-- Zone 3: Novel Domain Definitions and Bridge Lemmas

/--
Statement (1): Cauchy metric (`ε-δ`) continuity of `f` at `a` relative to `E`.

**Reference:** Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Definition 4.5,
ISBN: `978-0-07-054235-8`.
-/
def EpsilonDeltaContinuousAt (f : ℝ → ℝ) (E : Set ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε

/--
Statement (2): Topological open-neighborhood continuity of `f` at `a` relative to `E`.

**Reference:** Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Theorem 4.8,
ISBN: `978-0-07-054235-8`.
-/
def TopologicalContinuousAt (f : ℝ → ℝ) (E : Set ℝ) (a : ℝ) : Prop :=
  ∀ V : Set ℝ, IsOpen V → f a ∈ V →
    ∃ U : Set ℝ, IsOpen U ∧ a ∈ U ∧ f '' (U ∩ E) ⊆ V

/--
Statement (3): Heine sequential continuity of `f` at `a` relative to `E`.

**Reference:** Tao, *Analysis I*, 4th ed., 2022, Proposition 9.4.7,
ISBN: `978-981-19-7261-4`.
-/
def HeineContinuousAt (f : ℝ → ℝ) (E : Set ℝ) (a : ℝ) : Prop :=
  ∀ x : ℕ → ℝ, (∀ n, x n ∈ E) →
    Tendsto x atTop (nhds a) →
    Tendsto (fun n => f (x n)) atTop (nhds (f a))

/--
The restricted open-neighborhood filter base `B_a = {U ∩ E | IsOpen U ∧ a ∈ U}`.

**Reference:** Tao, *Analysis I*, 4th ed., 2022, Chapter 9,
ISBN: `978-981-19-7261-4`.
-/
def NeighborhoodFilterBase (E : Set ℝ) (a : ℝ) : Set (Set ℝ) :=
  {B : Set ℝ | ∃ U : Set ℝ, IsOpen U ∧ a ∈ U ∧ B = U ∩ E}

/--
Statement (4): Filter-base limit characterization of continuity at `a` over `B_a`.

**Reference:** Bourbaki, *General Topology*, Chapter 1, §7.2, ISBN: `978-3-540-64241-1`.
-/
def FilterBaseLimitAt (f : ℝ → ℝ) (E : Set ℝ) (a : ℝ) : Prop :=
  ∀ V : Set ℝ, IsOpen V → f a ∈ V →
    ∃ B ∈ NeighborhoodFilterBase E a, f '' B ⊆ V

/--
The oscillation `ω(f; S) = sup_{x₁, x₂ ∈ S} |f(x₁) - f(x₂)|` valued in `ENNReal` (`[0, +∞]`).
Using `ENNReal` handles unbounded functions directly as `⊤` without real-valued junk values.

**Reference:** Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Chapter 4,
ISBN: `978-0-07-054235-8`.
-/
noncomputable def SetOscillation (f : ℝ → ℝ) (S : Set ℝ) : ENNReal :=
  sSup {d : ENNReal | ∃ x₁ ∈ S, ∃ x₂ ∈ S, d = ENNReal.ofReal |f x₁ - f x₂|}

/--
Statement (5): Vanishing local oscillation `ω(f; a) = lim_{δ → 0⁺} ω(f; (a - δ, a + δ) ∩ E) = 0`,
expressed via the one-sided `ε-δ` limit definition over `ENNReal`.

**Reference:** Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Chapter 4,
ISBN: `978-0-07-054235-8`.
-/
def LocalOscillationZeroAt (f : ℝ → ℝ) (E : Set ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      SetOscillation f (Set.Ioo (a - δ) (a + δ) ∩ E) < ENNReal.ofReal ε

/--
Bridge lemma verifying that `SetOscillation` is monotone with respect to set inclusion.
-/
lemma set_oscillation_mono (f : ℝ → ℝ) {S₁ S₂ : Set ℝ} (h_sub : S₁ ⊆ S₂) :
    SetOscillation f S₁ ≤ SetOscillation f S₂ := by
  apply sSup_le_sSup
  intro d hd
  rcases hd with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  exact ⟨x₁, h_sub hx₁, x₂, h_sub hx₂, rfl⟩

/--
Bridge lemma verifying that `LocalOscillationZeroAt` is equivalent to the canonical
Mathlib one-sided filter limit `Tendsto (fun δ => ω(f; (a - δ, a + δ) ∩ E)) (𝓝[>] 0) (𝓝 0)`.
-/
lemma local_oscillation_zero_iff_tendsto (f : ℝ → ℝ) (E : Set ℝ) (a : ℝ) :
    LocalOscillationZeroAt f E a ↔
      Tendsto (fun δ : ℝ => SetOscillation f (Set.Ioo (a - δ) (a + δ) ∩ E))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  constructor
  · intro h_osc
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    -- Pick a positive real tolerance `ε` with `ENNReal.ofReal ε ≤ η`.
    have h_exists_real : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ≤ η := by
      by_cases htop : η = ⊤
      · subst htop
        exact ⟨1, by norm_num, le_top⟩
      · refine ⟨η.toReal, ENNReal.toReal_pos (ne_of_gt hη) htop, ?_⟩
        exact (ENNReal.ofReal_toReal htop).le
    rcases h_exists_real with ⟨ε, hε, hε_le⟩
    rcases h_osc ε hε with ⟨δ₀, hδ₀, hδ₀_bound⟩
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
    refine ⟨δ₀, hδ₀, ?_⟩
    intro δ ⟨hδ_dist, hδ_pos⟩
    have hδ_lt : δ < δ₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos] at hδ_dist
      exact hδ_dist
    exact (hδ₀_bound δ hδ_pos hδ_lt).le.trans hε_le
  · intro h_tend ε hε
    have h_ev := (ENNReal.tendsto_nhds_zero.mp h_tend)
      (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (by linarith))
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at h_ev
    rcases h_ev with ⟨δ₀, hδ₀, hδ₀_bound⟩
    refine ⟨δ₀, hδ₀, fun δ hδ_pos hδ_lt => ?_⟩
    have h_dist : δ ∈ Metric.ball (0 : ℝ) δ₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact hδ_lt
    have h_le : SetOscillation f (Set.Ioo (a - δ) (a + δ) ∩ E) ≤ ENNReal.ofReal (ε / 2) :=
      hδ₀_bound ⟨h_dist, hδ_pos⟩
    have h_lt : ENNReal.ofReal (ε / 2) < ENNReal.ofReal ε :=
      (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)
    exact lt_of_le_of_lt h_le h_lt

-- Zone 4: Private Algebraic Helper Lemmas

/--
Bounds the pairwise `ENNReal` distance `ENNReal.ofReal |f x₁ - f x₂|` by the set oscillation.
-/
private lemma ofReal_abs_sub_le_set_oscillation
    (f : ℝ → ℝ) {S : Set ℝ} {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) :
    ENNReal.ofReal |f x₁ - f x₂| ≤ SetOscillation f S := by
  exact le_sSup ⟨x₁, hx₁, x₂, hx₂, rfl⟩

/--
Relates membership in the symmetric open interval `(c - r, c + r)` to `|x - c| < r`.
-/
private lemma mem_Ioo_iff_abs_sub_lt {x c r : ℝ} :
    x ∈ Set.Ioo (c - r) (c + r) ↔ |x - c| < r := by
  rw [abs_lt]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · intro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

-- Zone 5: Primary Target Theorem (Five-Way Cyclic Equivalence)

/--
Implication (1) → (2): Cauchy metric continuity implies topological neighborhood continuity.
-/
lemma epsilon_delta_implies_topological
    {f : ℝ → ℝ} {E : Set ℝ} {a : ℝ}
    (h1 : EpsilonDeltaContinuousAt f E a) :
    TopologicalContinuousAt f E a := by
  intro V hV_open hfa_mem
  -- Milestone 1: Extract an open metric ball `(f a - ε, f a + ε) ⊆ V`.
  rcases Metric.isOpen_iff.mp hV_open (f a) hfa_mem with ⟨ε, hε, hball_sub⟩
  -- Milestone 2: Obtain `δ > 0` from statement (1) and set `U := (a - δ, a + δ)`.
  rcases h1 ε hε with ⟨δ, hδ, hδ_bound⟩
  refine ⟨Set.Ioo (a - δ) (a + δ), isOpen_Ioo, ?_, ?_⟩
  · exact ⟨by linarith, by linarith⟩
  · rintro _ ⟨x, ⟨hxU, hxE⟩, rfl⟩
    have h_abs_x : |x - a| < δ := mem_Ioo_iff_abs_sub_lt.mp hxU
    have h_abs_f : |f x - f a| < ε := hδ_bound x hxE h_abs_x
    apply hball_sub
    rw [Metric.mem_ball, Real.dist_eq]
    exact h_abs_f

/--
Implication (2) → (4): Topological neighborhood continuity implies the filter-base limit over `B_a`.
-/
lemma topological_implies_filter_base
    {f : ℝ → ℝ} {E : Set ℝ} {a : ℝ}
    (h2 : TopologicalContinuousAt f E a) :
    FilterBaseLimitAt f E a := by
  intro V hV_open hfa_mem
  rcases h2 V hV_open hfa_mem with ⟨U, hU_open, ha_U, h_img_sub⟩
  exact ⟨U ∩ E, ⟨U, hU_open, ha_U, rfl⟩, h_img_sub⟩

/--
Implication (4) → (5): Filter-base limit over `B_a` implies vanishing local oscillation
`ω(f; a) = 0`.
-/
lemma filter_base_implies_oscillation
    {f : ℝ → ℝ} {E : Set ℝ} {a : ℝ}
    (h4 : FilterBaseLimitAt f E a) :
    LocalOscillationZeroAt f E a := by
  intro ε hε
  -- Milestone 1: Apply statement (4) to the open interval `V = (f a - ε / 3, f a + ε / 3)`.
  let V : Set ℝ := Set.Ioo (f a - ε / 3) (f a + ε / 3)
  have hV_mem : f a ∈ V := ⟨by linarith, by linarith⟩
  rcases h4 V isOpen_Ioo hV_mem with ⟨B, ⟨U, hU_open, ha_U, rfl⟩, h_img_sub⟩
  -- Milestone 2: Extract a radius `δ₀ > 0` with `(a - δ₀, a + δ₀) ⊆ U`.
  rcases Metric.isOpen_iff.mp hU_open a ha_U with ⟨δ₀, hδ₀, hball_sub⟩
  have h_sub_base : Set.Ioo (a - δ₀) (a + δ₀) ∩ E ⊆ U ∩ E := by
    intro x ⟨hxU, hxE⟩
    refine ⟨hball_sub ?_, hxE⟩
    rw [Metric.mem_ball, Real.dist_eq]
    exact mem_Ioo_iff_abs_sub_lt.mp hxU
  -- Milestone 3: Bound `ω(f; X_{δ₀}) ≤ 2ε / 3` via the triangle inequality.
  have h_osc_δ₀ :
      SetOscillation f (Set.Ioo (a - δ₀) (a + δ₀) ∩ E) ≤ ENNReal.ofReal (2 * ε / 3) := by
    apply sSup_le
    rintro _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    have hf₁ : f x₁ ∈ V := h_img_sub ⟨x₁, h_sub_base hx₁, rfl⟩
    have hf₂ : f x₂ ∈ V := h_img_sub ⟨x₂, h_sub_base hx₂, rfl⟩
    have h1 : |f x₁ - f a| < ε / 3 := mem_Ioo_iff_abs_sub_lt.mp hf₁
    have h2 : |f x₂ - f a| < ε / 3 := mem_Ioo_iff_abs_sub_lt.mp hf₂
    have h_tri : |f x₁ - f x₂| ≤ 2 * ε / 3 := by
      calc
        |f x₁ - f x₂| = |(f x₁ - f a) + (f a - f x₂)| := by ring_nf
        _ ≤ |f x₁ - f a| + |f a - f x₂| := abs_add_le _ _
        _ = |f x₁ - f a| + |f x₂ - f a| := by rw [abs_sub_comm (f a) (f x₂)]
        _ ≤ 2 * ε / 3 := by linarith
    exact ENNReal.ofReal_le_ofReal h_tri
  -- Milestone 4: Apply monotonicity of oscillation for all `0 < δ < δ₀`.
  refine ⟨δ₀, hδ₀, fun δ hδ_pos hδ_lt => ?_⟩
  have _ := hδ_pos
  have h_Ioo_sub : Set.Ioo (a - δ) (a + δ) ∩ E ⊆ Set.Ioo (a - δ₀) (a + δ₀) ∩ E := by
    intro x ⟨⟨hx1, hx2⟩, hxE⟩
    exact ⟨⟨by linarith, by linarith⟩, hxE⟩
  have h_mono := set_oscillation_mono f h_Ioo_sub
  have h_strict : ENNReal.ofReal (2 * ε / 3) < ENNReal.ofReal ε :=
    (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)
  exact lt_of_le_of_lt (h_mono.trans h_osc_δ₀) h_strict

/--
Implication (5) → (3): Vanishing local oscillation implies Heine sequential continuity.
-/
lemma oscillation_implies_heine
    {f : ℝ → ℝ} {E : Set ℝ} {a : ℝ}
    (ha_mem : a ∈ E)
    (h5 : LocalOscillationZeroAt f E a) :
    HeineContinuousAt f E a := by
  intro x hx_mem hx_tend
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Milestone 1: Choose `δ₀ > 0` from `ω(f; a) = 0` and set `δ := δ₀ / 2`.
  rcases h5 ε hε with ⟨δ₀, hδ₀, hδ₀_bound⟩
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt : δ < δ₀ := by dsimp [δ]; linarith
  have h_osc_lt : SetOscillation f (Set.Ioo (a - δ) (a + δ) ∩ E) < ENNReal.ofReal ε :=
    hδ₀_bound δ hδ_pos hδ_lt
  have ha_in_Xδ : a ∈ Set.Ioo (a - δ) (a + δ) ∩ E :=
    ⟨⟨by linarith, by linarith⟩, ha_mem⟩
  -- Milestone 2: Use convergence of `x` to place `x n` inside `(a - δ, a + δ) ∩ E`.
  rw [Metric.tendsto_atTop] at hx_tend
  rcases hx_tend δ hδ_pos with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have h_dist_x : |x n - a| < δ := by
    have := hN n hn
    rwa [Real.dist_eq] at this
  have hxn_in_Xδ : x n ∈ Set.Ioo (a - δ) (a + δ) ∩ E :=
    ⟨mem_Ioo_iff_abs_sub_lt.mpr h_dist_x, hx_mem n⟩
  -- Milestone 3: Bound `|f (x n) - f a|` via the set oscillation.
  have h_enn_lt : ENNReal.ofReal |f (x n) - f a| < ENNReal.ofReal ε :=
    lt_of_le_of_lt (ofReal_abs_sub_le_set_oscillation f hxn_in_Xδ ha_in_Xδ) h_osc_lt
  rw [Real.dist_eq]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp h_enn_lt

/--
Implication (3) → (1): Heine sequential continuity implies Cauchy metric continuity
by contraposition and countable choice.
-/
lemma heine_implies_epsilon_delta
    {f : ℝ → ℝ} {E : Set ℝ} {a : ℝ}
    (h3 : HeineContinuousAt f E a) :
    EpsilonDeltaContinuousAt f E a := by
  by_contra h_not_1
  simp only [EpsilonDeltaContinuousAt, not_forall, not_exists, not_and, not_lt] at h_not_1
  rcases h_not_1 with ⟨ε₀, hε₀, h_bad⟩
  -- Milestone 1: Select a counterexample sequence `x n ∈ E` with `|x n - a| < 1 / (n + 1)`.
  have h_choice :
      ∀ n : ℕ, ∃ x ∈ E, |x - a| < 1 / ((n : ℝ) + 1) ∧ ε₀ ≤ |f x - f a| := by
    intro n
    have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rcases h_bad (1 / ((n : ℝ) + 1)) hδ with ⟨x, hxE, hlt, hge⟩
    exact ⟨x, hxE, hlt, hge⟩
  choose x hx_mem hx_dist hx_far using h_choice
  -- Milestone 2: Prove `x n → a` as `n → ∞`.
  have hx_tend : Tendsto x atTop (nhds a) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    rcases exists_nat_gt (1 / δ) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have h_N_le_n : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : 1 / δ < (n : ℝ) + 1 := by linarith
    have h2 : 1 / ((n : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have h3_mul := (div_lt_iff₀ hδ).mp h1
      linarith
    exact lt_trans (hx_dist n) h2
  -- Milestone 3: Derive a contradiction from `f (x n) → f a`.
  have hfx_tend : Tendsto (fun n => f (x n)) atTop (nhds (f a)) :=
    h3 x hx_mem hx_tend
  rw [Metric.tendsto_atTop] at hfx_tend
  rcases hfx_tend ε₀ hε₀ with ⟨N, hN⟩
  have h_lt_N : |f (x N) - f a| < ε₀ := by
    have := hN N le_rfl
    rwa [Real.dist_eq] at this
  exact not_lt_of_ge (hx_far N) h_lt_N

/--
Master Equivalence Architecture of Continuity: establishes the closed five-way deductive cycle
`(1) → (2) → (4) → (5) → (3) → (1)` for a function `f : ℝ → ℝ` at `a ∈ E ∩ E'`.
-/
theorem master_equivalence_architecture
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (a : ℝ)
    (ha_mem : a ∈ E)
    (ha_acc : AccPt a (𝓟 E)) :
    (EpsilonDeltaContinuousAt f E a → TopologicalContinuousAt f E a) ∧
    (TopologicalContinuousAt f E a → FilterBaseLimitAt f E a) ∧
    (FilterBaseLimitAt f E a → LocalOscillationZeroAt f E a) ∧
    (LocalOscillationZeroAt f E a → HeineContinuousAt f E a) ∧
    (HeineContinuousAt f E a → EpsilonDeltaContinuousAt f E a) := by
  -- Reference `ha_acc` explicitly to document its role as the non-isolation premise
  -- from the source statement.
  have _ := ha_acc
  exact ⟨
    epsilon_delta_implies_topological,
    topological_implies_filter_base,
    filter_base_implies_oscillation,
    oscillation_implies_heine ha_mem,
    heine_implies_epsilon_delta
  ⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that all premises of `master_equivalence_architecture` are jointly satisfiable
by the non-constant continuous identity function on `ℝ` at `0`, with `0` verified as an
accumulation point of `Set.univ`.
-/
lemma master_equivalence_architecture_witness :
    ∃ (E : Set ℝ) (f : ℝ → ℝ) (a : ℝ),
      a ∈ E ∧
      AccPt a (𝓟 E) ∧
      E.Nonempty ∧
      (∃ x₁ ∈ E, ∃ x₂ ∈ E, f x₁ ≠ f x₂) ∧
      EpsilonDeltaContinuousAt f E a := by
  refine ⟨Set.univ, id, 0, Set.mem_univ 0, ?_, ⟨0, Set.mem_univ 0⟩, ?_, ?_⟩
  · rw [accPt_iff_frequently_nhdsNE, Filter.frequently_iff]
    intro U hU
    rw [Metric.mem_nhdsWithin_iff] at hU
    rcases hU with ⟨r, hr, hr_sub⟩
    refine ⟨r / 2, hr_sub ⟨?_, Set.mem_compl_singleton_iff.mpr (by linarith)⟩, Set.mem_univ _⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  · exact ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, by norm_num⟩
  · intro ε hε
    exact ⟨ε, hε, fun x _ hlt => hlt⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.set_oscillation_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms set_oscillation_mono

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.local_oscillation_zero_iff_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms local_oscillation_zero_iff_tendsto

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.epsilon_delta_implies_topological' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms epsilon_delta_implies_topological

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.topological_implies_filter_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms topological_implies_filter_base

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.filter_base_implies_oscillation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms filter_base_implies_oscillation

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.oscillation_implies_heine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oscillation_implies_heine

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.heine_implies_epsilon_delta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms heine_implies_epsilon_delta

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.master_equivalence_architecture' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms master_equivalence_architecture

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.master_equivalence_architecture_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms master_equivalence_architecture_witness

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1
