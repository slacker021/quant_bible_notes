-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.RCLike.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 6, Chapter 3 - Orthogonal Complements and Minimization Problems
# Target: Proposition: Trivial Orthogonal Complement Criterion for Full Space
# Markdown Proof: [[Proof of Trivial Orthogonal Complement Criterion for Full Space]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., Ch. 6 (Orthogonal Complements)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[NormedAddCommGroup V]` is required by
  Mathlib to state `[InnerProductSpace 𝕜 V]`, and `[RCLike 𝕜]` captures `𝕜 ∈ {ℝ, ℂ}`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3

open Submodule

-- Zone 5: Primary Target Theorem
/--
Establishes that for a finite-dimensional subspace `U` of an arbitrary inner product
space `V` over `𝕜 ∈ {ℝ, ℂ}`, the orthogonal complement `Uᗮ` is trivial if and only if
`U` is the full space `⊤`.
-/
theorem trivial_orthogonal_complement_criterion
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (U : Submodule 𝕜 V)
    [FiniteDimensional 𝕜 U] :
    Uᗮ = ⊥ ↔ U = ⊤ := by
  constructor
  · -- Forward direction: Uᗮ = ⊥ → U = ⊤
    intro h_orth_bot
    have : CompleteSpace U := FiniteDimensional.completeSpace 𝕜 U
    calc
      U = Uᗮᗮ := (Submodule.orthogonal_orthogonal U).symm
      _ = (⊥ : Submodule 𝕜 V)ᗮ := by rw [h_orth_bot]
      _ = ⊤ := Submodule.bot_orthogonal_eq_top
  · -- Converse direction: U = ⊤ → Uᗮ = ⊥
    intro h_top
    calc
      Uᗮ = (⊤ : Submodule 𝕜 V)ᗮ := by rw [h_top]
      _ = ⊥ := Submodule.top_orthogonal_eq_bot

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `trivial_orthogonal_complement_criterion` are
satisfiable on `ℝ²` with explicit subspaces illustrating both the full-space
branch (`U₁ = ⊤`, `U₁ᗮ = ⊥`) and the proper-subspace branch (`U₂ ≠ ⊤`, `U₂ᗮ ≠ ⊥`).
-/
lemma trivial_orthogonal_complement_criterion_witness :
    ∃ (U₁ U₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      FiniteDimensional ℝ U₁ ∧
      FiniteDimensional ℝ U₂ ∧
      U₁ = ⊤ ∧
      U₁ᗮ = ⊥ ∧
      U₂ ≠ ⊤ ∧
      U₂ᗮ ≠ ⊥ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let U₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ⊤
  let U₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
  have h_e₁_not_mem_U₂ : e₁ ∉ U₂ := by
    intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hc
    simp [e₀, e₁] at hcoord
  have h_U₂_ne_top : U₂ ≠ ⊤ := by
    intro htop
    apply h_e₁_not_mem_U₂
    rw [htop]
    trivial
  have h_U₂_orth_ne_bot : U₂ᗮ ≠ ⊥ := by
    intro hbot
    exact h_U₂_ne_top ((trivial_orthogonal_complement_criterion U₂).mp hbot)
  exact ⟨U₁, U₂, inferInstance, inferInstance, rfl, Submodule.top_orthogonal_eq_bot,
    h_U₂_ne_top, h_U₂_orth_ne_bot⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.trivial_orthogonal_complement_criterion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trivial_orthogonal_complement_criterion

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.trivial_orthogonal_complement_criterion_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trivial_orthogonal_complement_criterion_witness

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3
