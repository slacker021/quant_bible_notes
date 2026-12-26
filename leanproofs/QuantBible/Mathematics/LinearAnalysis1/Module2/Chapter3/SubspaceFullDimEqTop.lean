-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1 (Module 2 - Finite-Dimensional Vector Spaces)
# Chapter: Chapter 3
# Target: Proposition: A Subspace of Full Dimension Equals the Ambient Space
# Markdown Proof: [[Proof that a Subspace of Full Dimension Equals the Ambient Space]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, 2.38
  (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`,
  `[FiniteDimensional 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Let `V` be a finite-dimensional vector space over a field `𝔽`, and let `U` be a subspace of `V`
with `Module.finrank 𝔽 U = Module.finrank 𝔽 V`. Then `U = ⊤` (i.e. `U = V`).
-/
theorem subspace_full_dim_eq_top
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (U : Submodule 𝔽 V)
    (h_dim : Module.finrank 𝔽 U = Module.finrank 𝔽 V) :
    U = ⊤ := by
  by_cases h_zero : Module.finrank 𝔽 V = 0
  · -- Boundary case: n = 0
    have h_v_bot : (⊤ : Submodule 𝔽 V) = ⊥ := by
      have h_sub : Subsingleton V := Module.finrank_zero_iff.mp h_zero
      ext v
      simp [Subsingleton.elim v 0]
    exact eq_top_iff.mpr (by rw [h_v_bot]; exact bot_le)
  · -- General case: n ≥ 1
    have _ : 0 < Module.finrank 𝔽 V := Nat.pos_of_ne_zero h_zero
    exact Submodule.eq_top_of_finrank_eq h_dim

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `subspace_full_dim_eq_top` are jointly satisfiable by the
non-degenerate witness `V = ℝ²` and `U = span { (1, 1), (1, 0) }`, with `finrank U = finrank V = 2`.
-/
lemma subspace_full_dim_eq_top_witness :
    ∃ (U : Submodule ℝ (Fin 2 → ℝ)),
      Module.finrank ℝ U = Module.finrank ℝ (Fin 2 → ℝ) ∧
      Module.finrank ℝ (Fin 2 → ℝ) = 2 ∧
      U = ⊤ := by
  let u₁ : Fin 2 → ℝ := ![1, 1]
  let u₂ : Fin 2 → ℝ := ![1, 0]
  let U : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {u₁, u₂}
  have h_top : U = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have h_eq : v = v 1 • u₁ + (v 0 - v 1) • u₂ := by
      ext i
      fin_cases i <;> simp [u₁, u₂]
    rw [h_eq]
    exact Submodule.add_mem U
      (Submodule.smul_mem U (v 1) (Submodule.subset_span (by simp)))
      (Submodule.smul_mem U (v 0 - v 1) (Submodule.subset_span (by simp)))
  have h_dim_v : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by
    simp
  have h_dim_u : Module.finrank ℝ U = Module.finrank ℝ (Fin 2 → ℝ) := by
    rw [h_top]
    exact finrank_top ℝ (Fin 2 → ℝ)
  exact ⟨U, h_dim_u, h_dim_v, h_top⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.subspace_full_dim_eq_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subspace_full_dim_eq_top

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.subspace_full_dim_eq_top_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subspace_full_dim_eq_top_witness

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3
