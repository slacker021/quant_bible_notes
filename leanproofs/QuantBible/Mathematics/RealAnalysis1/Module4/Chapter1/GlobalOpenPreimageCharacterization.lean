-- Zone 1: Targeted Imports (Anchored to lakefile.toml)
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Real Analysis 1 / Module 4 - Continuity
# Chapter: Chapter 1
# Target: Theorem: Global Open Preimage Characterization
# Markdown Proof: [[Proof of the Global Open Preimage Characterization]]
# Primary Source: Tao, *Analysis I*, 4th ed., 2022, Chapter 9 (Continuity), Section 9.4;
  Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Theorem 4.8 (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: None.
  The function `f : E → ℝ` is represented as a total function `f : ℝ → ℝ` constrained to `E`.
  The complete preimage `{x ∈ E | f(x) ∈ G}` is written as `E ∩ f ⁻¹' G`.
  The open interval `(c - r, c + r)` is represented equivalently as `Metric.ball c r`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- No novel definitions are required; canonical Mathlib types are used directly.

-- Zone 4: Private Algebraic Helper Lemmas
/--
Relates membership in a real metric ball `Metric.ball c r` to the absolute-value inequality
`|x - c| < r`.
-/
private lemma mem_ball_iff_abs_sub_lt (x c r : ℝ) :
    x ∈ Metric.ball c r ↔ |x - c| < r := by
  rw [Metric.mem_ball, Real.dist_eq]

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that a real-valued function `f` defined on a subset `E ⊆ ℝ` is continuous in the
metric `ε`-`δ` sense at every point `a ∈ E` if and only if for every open set `G ⊆ ℝ`, there
exists an open set `Ω ⊆ ℝ` such that `E ∩ f ⁻¹' G = Ω ∩ E`.
-/
theorem global_open_preimage_characterization
    (E : Set ℝ)
    (f : ℝ → ℝ) :
    (∀ a ∈ E, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε) ↔
    (∀ G : Set ℝ, IsOpen G → ∃ Ω : Set ℝ, IsOpen Ω ∧ E ∩ f ⁻¹' G = Ω ∩ E) := by
  constructor
  · -- Necessity: pointwise `ε`-`δ` continuity on `E` implies relatively open preimages.
    intro h_cont G hG_open
    rcases (E ∩ f ⁻¹' G).eq_empty_or_nonempty with h_empty | _h_nonempty
    · -- Milestone 1: If `E ∩ f ⁻¹' G` is empty, choose `Ω := ∅`.
      refine ⟨∅, isOpen_empty, ?_⟩
      rw [h_empty, Set.empty_inter]
    · -- Milestone 2: For each `a ∈ E ∩ f ⁻¹' G`, construct an open ball `B(a, δ_a)` with
      -- `B(a, δ_a) ∩ E ⊆ E ∩ f ⁻¹' G`.
      have h_local : ∀ a ∈ E ∩ f ⁻¹' G,
          ∃ δ : ℝ, 0 < δ ∧ Metric.ball a δ ∩ E ⊆ E ∩ f ⁻¹' G := by
        intro a ha
        have ha_E : a ∈ E := ha.1
        have hfa_G : f a ∈ G := ha.2
        obtain ⟨ε, hε_pos, h_ball_G⟩ := Metric.isOpen_iff.mp hG_open (f a) hfa_G
        obtain ⟨δ, hδ_pos, h_delta⟩ := h_cont a ha_E ε hε_pos
        refine ⟨δ, hδ_pos, ?_⟩
        intro x hx
        have hx_ball : x ∈ Metric.ball a δ := hx.1
        have hx_E : x ∈ E := hx.2
        have h_x_dist : |x - a| < δ := (mem_ball_iff_abs_sub_lt x a δ).mp hx_ball
        have h_fx_dist : |f x - f a| < ε := h_delta x hx_E h_x_dist
        have h_fx_ball : f x ∈ Metric.ball (f a) ε :=
          (mem_ball_iff_abs_sub_lt (f x) (f a) ε).mpr h_fx_dist
        exact ⟨hx_E, h_ball_G h_fx_ball⟩
      -- Milestone 3: Form the ambient open set `Ω` as the union of all such open balls.
      let Ω : Set ℝ :=
        ⋃ (a : ℝ) (δ : ℝ)
          (_ : a ∈ E ∩ f ⁻¹' G ∧ 0 < δ ∧ Metric.ball a δ ∩ E ⊆ E ∩ f ⁻¹' G),
          Metric.ball a δ
      have hΩ_open : IsOpen Ω := by
        refine isOpen_iUnion fun _ => ?_
        refine isOpen_iUnion fun _ => ?_
        refine isOpen_iUnion fun _ => ?_
        exact Metric.isOpen_ball
      -- Milestone 4: Establish `E ∩ f ⁻¹' G = Ω ∩ E` by double inclusion.
      refine ⟨Ω, hΩ_open, ?_⟩
      ext x
      constructor
      · intro hx
        obtain ⟨δ, hδ_pos, h_sub⟩ := h_local x hx
        have hx_ball : x ∈ Metric.ball x δ := Metric.mem_ball_self hδ_pos
        have hx_Ω : x ∈ Ω := by
          simp only [Ω, Set.mem_iUnion]
          exact ⟨x, δ, ⟨hx, hδ_pos, h_sub⟩, hx_ball⟩
        exact ⟨hx_Ω, hx.1⟩
      · intro hx
        have hx_Ω : x ∈ Ω := hx.1
        have hx_E : x ∈ E := hx.2
        simp only [Ω, Set.mem_iUnion] at hx_Ω
        obtain ⟨a, δ, ⟨_, _, h_sub⟩, hx_ball⟩ := hx_Ω
        exact h_sub ⟨hx_ball, hx_E⟩
  · -- Sufficiency: relatively open preimages imply pointwise `ε`-`δ` continuity on `E`.
    intro h_pre a ha_E ε hε_pos
    -- Milestone 5: Take the open interval `G := B(f(a), ε)` and pull it back to `Ω ∩ E`.
    let G : Set ℝ := Metric.ball (f a) ε
    have hG_open : IsOpen G := Metric.isOpen_ball
    obtain ⟨Ω, hΩ_open, h_eq⟩ := h_pre G hG_open
    -- Milestone 6: Show `a ∈ Ω` and extract `δ > 0` such that `B(a, δ) ⊆ Ω`.
    have hfa_G : f a ∈ G := Metric.mem_ball_self hε_pos
    have ha_pre : a ∈ E ∩ f ⁻¹' G := ⟨ha_E, hfa_G⟩
    have ha_ΩE : a ∈ Ω ∩ E := by
      rw [← h_eq]
      exact ha_pre
    have ha_Ω : a ∈ Ω := ha_ΩE.1
    obtain ⟨δ, hδ_pos, h_ball_Ω⟩ := Metric.isOpen_iff.mp hΩ_open a ha_Ω
    -- Milestone 7: Conclude that `x ∈ E` with `|x - a| < δ` satisfies `|f x - f a| < ε`.
    refine ⟨δ, hδ_pos, ?_⟩
    intro x hx_E h_x_dist
    have hx_ball : x ∈ Metric.ball a δ := (mem_ball_iff_abs_sub_lt x a δ).mpr h_x_dist
    have hx_Ω : x ∈ Ω := h_ball_Ω hx_ball
    have hx_pre : x ∈ E ∩ f ⁻¹' G := by
      rw [h_eq]
      exact ⟨hx_Ω, hx_E⟩
    have hfx_G : f x ∈ G := hx_pre.2
    exact (mem_ball_iff_abs_sub_lt (f x) (f a) ε).mp hfx_G

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the domain and continuity side of `global_open_preimage_characterization` are
jointly satisfiable by a non-constant continuous function on a non-empty, nontrivial domain.
-/
lemma global_open_preimage_characterization_witness :
    ∃ (E : Set ℝ) (f : ℝ → ℝ),
      E.Nonempty ∧
      E.Nontrivial ∧
      (∃ x₁ ∈ E, ∃ x₂ ∈ E, f x₁ ≠ f x₂) ∧
      (∀ a ∈ E, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε) := by
  refine ⟨Set.Icc (0 : ℝ) 1, id, ?_, ?_, ?_, ?_⟩
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num
  · intro a _ ε hε_pos
    exact ⟨ε, hε_pos, fun _ _ h_dist => h_dist⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.global_open_preimage_characterization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms global_open_preimage_characterization

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.global_open_preimage_characterization_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms global_open_preimage_characterization_witness

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1
