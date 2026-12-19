-- Zone 1: Targeted Imports (Anchored to lakefile.toml)
import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.GlobalOpenPreimageCharacterization
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Real Analysis 1 / Module 4 - Continuity
# Chapter: Chapter 1
# Target: Theorem: Closed Preimage Duality
# Markdown Proof: [[Proof of the Closed Preimage Duality]]
# Primary Source: Tao, *Analysis I*, 4th ed., 2022, Chapter 9 (Continuity), Section 9.4;
  Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Theorem 4.8 Corollary (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: None.
  The function `f : E → ℝ` is represented as a total function `f : ℝ → ℝ` constrained to `E`.
  The complete preimage `{x ∈ E | f(x) ∈ F}` is written as `E ∩ f ⁻¹' F`.
  A subset `A ⊆ E` is relatively closed in `E` iff there exists a closed set `K : Set ℝ` such
  that `A = K ∩ E`.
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
Expresses the complementation duality between a relative preimage `E ∩ f ⁻¹' S = T ∩ E` and
its complement `E ∩ f ⁻¹' Sᶜ = Tᶜ ∩ E`.
-/
private lemma inter_preimage_eq_iff_compl
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (S T : Set ℝ) :
    E ∩ f ⁻¹' S = T ∩ E ↔ E ∩ f ⁻¹' Sᶜ = Tᶜ ∩ E := by
  constructor
  · intro h
    ext x
    have hx := Set.ext_iff.mp h x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff] at hx ⊢
    exact ⟨fun ⟨hxE, hfx⟩ => ⟨fun hxT => hfx (hx.mpr ⟨hxT, hxE⟩).2, hxE⟩,
           fun ⟨hxT, hxE⟩ => ⟨hxE, fun hfx => hxT (hx.mp ⟨hxE, hfx⟩).1⟩⟩
  · intro h
    ext x
    have hx := Set.ext_iff.mp h x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff] at hx ⊢
    exact ⟨fun ⟨hxE, hfx⟩ => ⟨Classical.byContradiction fun hxT => (hx.mpr ⟨hxT, hxE⟩).2 hfx, hxE⟩,
           fun ⟨hxT, hxE⟩ => ⟨hxE, Classical.byContradiction fun hfx => (hx.mp ⟨hxE, hfx⟩).1 hxT⟩⟩

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that a real-valued function `f` defined on a subset `E ⊆ ℝ` is continuous in the
metric `ε`-`δ` sense at every point `a ∈ E` if and only if for every closed set `F ⊆ ℝ`, there
exists a closed set `K ⊆ ℝ` such that `E ∩ f ⁻¹' F = K ∩ E`.
-/
theorem closed_preimage_duality
    (E : Set ℝ)
    (f : ℝ → ℝ) :
    (∀ a ∈ E, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε) ↔
    (∀ F : Set ℝ, IsClosed F → ∃ K : Set ℝ, IsClosed K ∧ E ∩ f ⁻¹' F = K ∩ E) := by
  rw [global_open_preimage_characterization E f]
  constructor
  · -- Sufficiency: relatively open preimages of open sets imply relatively closed preimages of closed sets.
    intro h_open F hF_closed
    obtain ⟨Ω, hΩ_open, h_eq⟩ := h_open Fᶜ hF_closed.isOpen_compl
    refine ⟨Ωᶜ, hΩ_open.isClosed_compl, ?_⟩
    exact (inter_preimage_eq_iff_compl E f F Ωᶜ).mpr (by simpa [compl_compl] using h_eq)
  · -- Necessity: relatively closed preimages of closed sets imply relatively open preimages of open sets.
    intro h_closed G hG_open
    obtain ⟨K, hK_closed, h_eq⟩ := h_closed Gᶜ hG_open.isClosed_compl
    refine ⟨Kᶜ, hK_closed.isOpen_compl, ?_⟩
    exact (inter_preimage_eq_iff_compl E f G Kᶜ).mpr (by simpa [compl_compl] using h_eq)

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the domain and continuity side of `closed_preimage_duality` are jointly satisfiable
by a non-constant continuous function on a non-empty, nontrivial domain.
-/
lemma closed_preimage_duality_witness :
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
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.closed_preimage_duality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms closed_preimage_duality

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.closed_preimage_duality_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms closed_preimage_duality_witness

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1
