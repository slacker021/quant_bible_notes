-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Linear Analysis 1 - Module 2: Finite-Dimensional Vector Spaces
# Chapter: Chapter 3
# Target: Theorem: Symmetric Three-Subspace Dimension Identity
# Markdown Proof: [[Proof of Symmetric Three-Subspace Dimension Identity]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 2C (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `{ℝ, ℂ}` to an arbitrary field `K`.
  Additional Lean-only technical typeclasses: `[Field K]`, `[AddCommGroup V]`,
  `[Module K V]`, `[FiniteDimensional K V]`.
  The conclusion is stated over `ℚ` to avoid truncated `ℕ` subtraction and to make
  division by `3` exact.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module2.Chapter3

-- Zone 5: Primary Target Theorem
/--
Establishes the symmetric three-subspace dimension identity for any three subspaces
`V₁`, `V₂`, and `V₃` of a finite-dimensional vector space `V` over a field `K`.
-/
theorem symmetric_three_subspace_dim
    {K V : Type*}
    [Field K]
    [AddCommGroup V]
    [Module K V]
    [FiniteDimensional K V]
    (V₁ V₂ V₃ : Submodule K V) :
    (Module.finrank K (V₁ ⊔ V₂ ⊔ V₃ : Submodule K V) : ℚ) =
      (Module.finrank K V₁ : ℚ) + (Module.finrank K V₂ : ℚ) + (Module.finrank K V₃ : ℚ)
        - ((Module.finrank K (V₁ ⊓ V₂ : Submodule K V) : ℚ)
            + (Module.finrank K (V₁ ⊓ V₃ : Submodule K V) : ℚ)
            + (Module.finrank K (V₂ ⊓ V₃ : Submodule K V) : ℚ)) / 3
        - ((Module.finrank K ((V₁ ⊔ V₂) ⊓ V₃ : Submodule K V) : ℚ)
            + (Module.finrank K ((V₁ ⊔ V₃) ⊓ V₂ : Submodule K V) : ℚ)
            + (Module.finrank K ((V₂ ⊔ V₃) ⊓ V₁ : Submodule K V) : ℚ)) / 3 := by
  -- Milestone 1: Establish the three symmetric groupings of the triple subspace sum.
  have h_grp_132 : (V₁ ⊔ V₃) ⊔ V₂ = V₁ ⊔ V₂ ⊔ V₃ := by
    calc
      (V₁ ⊔ V₃) ⊔ V₂ = V₁ ⊔ (V₃ ⊔ V₂) := sup_assoc V₁ V₃ V₂
      _ = V₁ ⊔ (V₂ ⊔ V₃) := by rw [sup_comm V₃ V₂]
      _ = V₁ ⊔ V₂ ⊔ V₃ := (sup_assoc V₁ V₂ V₃).symm
  have h_grp_231 : (V₂ ⊔ V₃) ⊔ V₁ = V₁ ⊔ V₂ ⊔ V₃ := by
    calc
      (V₂ ⊔ V₃) ⊔ V₁ = V₁ ⊔ (V₂ ⊔ V₃) := sup_comm (V₂ ⊔ V₃) V₁
      _ = V₁ ⊔ V₂ ⊔ V₃ := (sup_assoc V₁ V₂ V₃).symm
  -- Milestone 2: Apply the two-subspace dimension formula to each symmetric grouping.
  have h_12_3 :
      Module.finrank K ((V₁ ⊔ V₂) ⊔ V₃ : Submodule K V) +
        Module.finrank K ((V₁ ⊔ V₂) ⊓ V₃ : Submodule K V) =
      Module.finrank K (V₁ ⊔ V₂ : Submodule K V) + Module.finrank K V₃ :=
    Submodule.finrank_sup_add_finrank_inf_eq (V₁ ⊔ V₂) V₃
  have h_12 :
      Module.finrank K (V₁ ⊔ V₂ : Submodule K V) +
        Module.finrank K (V₁ ⊓ V₂ : Submodule K V) =
      Module.finrank K V₁ + Module.finrank K V₂ :=
    Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
  have h_13_2 :
      Module.finrank K ((V₁ ⊔ V₃) ⊔ V₂ : Submodule K V) +
        Module.finrank K ((V₁ ⊔ V₃) ⊓ V₂ : Submodule K V) =
      Module.finrank K (V₁ ⊔ V₃ : Submodule K V) + Module.finrank K V₂ :=
    Submodule.finrank_sup_add_finrank_inf_eq (V₁ ⊔ V₃) V₂
  have h_13 :
      Module.finrank K (V₁ ⊔ V₃ : Submodule K V) +
        Module.finrank K (V₁ ⊓ V₃ : Submodule K V) =
      Module.finrank K V₁ + Module.finrank K V₃ :=
    Submodule.finrank_sup_add_finrank_inf_eq V₁ V₃
  have h_23_1 :
      Module.finrank K ((V₂ ⊔ V₃) ⊔ V₁ : Submodule K V) +
        Module.finrank K ((V₂ ⊔ V₃) ⊓ V₁ : Submodule K V) =
      Module.finrank K (V₂ ⊔ V₃ : Submodule K V) + Module.finrank K V₁ :=
    Submodule.finrank_sup_add_finrank_inf_eq (V₂ ⊔ V₃) V₁
  have h_23 :
      Module.finrank K (V₂ ⊔ V₃ : Submodule K V) +
        Module.finrank K (V₂ ⊓ V₃ : Submodule K V) =
      Module.finrank K V₂ + Module.finrank K V₃ :=
    Submodule.finrank_sup_add_finrank_inf_eq V₂ V₃
  -- Milestone 3: Rewrite the left-hand sides to the common triple sum and cast to `ℚ`.
  rw [h_grp_132] at h_13_2
  rw [h_grp_231] at h_23_1
  have h_12_3_q :
      (Module.finrank K (V₁ ⊔ V₂ ⊔ V₃ : Submodule K V) : ℚ) +
        (Module.finrank K ((V₁ ⊔ V₂) ⊓ V₃ : Submodule K V) : ℚ) =
      (Module.finrank K (V₁ ⊔ V₂ : Submodule K V) : ℚ) + (Module.finrank K V₃ : ℚ) := by
    exact_mod_cast h_12_3
  have h_12_q :
      (Module.finrank K (V₁ ⊔ V₂ : Submodule K V) : ℚ) +
        (Module.finrank K (V₁ ⊓ V₂ : Submodule K V) : ℚ) =
      (Module.finrank K V₁ : ℚ) + (Module.finrank K V₂ : ℚ) := by
    exact_mod_cast h_12
  have h_13_2_q :
      (Module.finrank K (V₁ ⊔ V₂ ⊔ V₃ : Submodule K V) : ℚ) +
        (Module.finrank K ((V₁ ⊔ V₃) ⊓ V₂ : Submodule K V) : ℚ) =
      (Module.finrank K (V₁ ⊔ V₃ : Submodule K V) : ℚ) + (Module.finrank K V₂ : ℚ) := by
    exact_mod_cast h_13_2
  have h_13_q :
      (Module.finrank K (V₁ ⊔ V₃ : Submodule K V) : ℚ) +
        (Module.finrank K (V₁ ⊓ V₃ : Submodule K V) : ℚ) =
      (Module.finrank K V₁ : ℚ) + (Module.finrank K V₃ : ℚ) := by
    exact_mod_cast h_13
  have h_23_1_q :
      (Module.finrank K (V₁ ⊔ V₂ ⊔ V₃ : Submodule K V) : ℚ) +
        (Module.finrank K ((V₂ ⊔ V₃) ⊓ V₁ : Submodule K V) : ℚ) =
      (Module.finrank K (V₂ ⊔ V₃ : Submodule K V) : ℚ) + (Module.finrank K V₁ : ℚ) := by
    exact_mod_cast h_23_1
  have h_23_q :
      (Module.finrank K (V₂ ⊔ V₃ : Submodule K V) : ℚ) +
        (Module.finrank K (V₂ ⊓ V₃ : Submodule K V) : ℚ) =
      (Module.finrank K V₂ : ℚ) + (Module.finrank K V₃ : ℚ) := by
    exact_mod_cast h_23
  -- Milestone 4: Sum the three decompositions and divide by 3 (guarded by 3 ≠ 0 in ℚ).
  have h_three_ne : (3 : ℚ) ≠ 0 := by norm_num
  have _ : (3 : ℚ) ≠ 0 := h_three_ne
  linarith

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `symmetric_three_subspace_dim` are jointly satisfiable
by a non-degenerate three-dimensional space over `ℝ` with three distinct proper subspaces.
-/
lemma symmetric_three_subspace_dim_witness :
    ∃ (V₁ V₂ V₃ : Submodule ℝ (Fin 3 → ℝ)),
      V₁ ≠ V₂ ∧ V₂ ≠ V₃ ∧ V₁ ≠ V₃ ∧
      V₁ ⊔ V₂ ⊔ V₃ = ⊤ ∧
      (Module.finrank ℝ (V₁ ⊔ V₂ ⊔ V₃ : Submodule ℝ (Fin 3 → ℝ)) : ℚ) =
        (Module.finrank ℝ V₁ : ℚ) + (Module.finrank ℝ V₂ : ℚ) + (Module.finrank ℝ V₃ : ℚ)
          - ((Module.finrank ℝ (V₁ ⊓ V₂ : Submodule ℝ (Fin 3 → ℝ)) : ℚ)
              + (Module.finrank ℝ (V₁ ⊓ V₃ : Submodule ℝ (Fin 3 → ℝ)) : ℚ)
              + (Module.finrank ℝ (V₂ ⊓ V₃ : Submodule ℝ (Fin 3 → ℝ)) : ℚ)) / 3
          - ((Module.finrank ℝ ((V₁ ⊔ V₂) ⊓ V₃ : Submodule ℝ (Fin 3 → ℝ)) : ℚ)
              + (Module.finrank ℝ ((V₁ ⊔ V₃) ⊓ V₂ : Submodule ℝ (Fin 3 → ℝ)) : ℚ)
              + (Module.finrank ℝ ((V₂ ⊔ V₃) ⊓ V₁ : Submodule ℝ (Fin 3 → ℝ)) : ℚ)) / 3 := by
  let e₀ : Fin 3 → ℝ := ![1, 0, 0]
  let e₁ : Fin 3 → ℝ := ![0, 1, 0]
  let e₂ : Fin 3 → ℝ := ![0, 0, 1]
  let V₁ : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ {e₀, e₁}
  let V₂ : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ {e₁, e₂}
  let V₃ : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ {e₀, e₂}
  refine ⟨V₁, V₂, V₃, ?_, ?_, ?_, ?_, symmetric_three_subspace_dim V₁ V₂ V₃⟩
  · intro h_eq
    have he₀ : e₀ ∈ V₁ := Submodule.subset_span (by simp)
    rw [h_eq] at he₀
    rcases Submodule.mem_span_pair.mp he₀ with ⟨a, b, hab⟩
    have h0 := congr_fun hab 0
    simp [e₀, e₁, e₂] at h0
  · intro h_eq
    have he₁ : e₁ ∈ V₂ := Submodule.subset_span (by simp)
    rw [h_eq] at he₁
    rcases Submodule.mem_span_pair.mp he₁ with ⟨a, b, hab⟩
    have h1 := congr_fun hab 1
    simp [e₀, e₁, e₂] at h1
  · intro h_eq
    have he₁ : e₁ ∈ V₁ := Submodule.subset_span (by simp)
    rw [h_eq] at he₁
    rcases Submodule.mem_span_pair.mp he₁ with ⟨a, b, hab⟩
    have h1 := congr_fun hab 1
    simp [e₀, e₁, e₂] at h1
  · rw [eq_top_iff]
    intro v _
    have hv : v = v 0 • e₀ + v 1 • e₁ + v 2 • e₂ := by
      funext i
      fin_cases i <;> simp [e₀, e₁, e₂]
    rw [hv]
    have h_e₀ : e₀ ∈ V₁ ⊔ V₂ ⊔ V₃ :=
      Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span (by simp)))
    have h_e₁ : e₁ ∈ V₁ ⊔ V₂ ⊔ V₃ :=
      Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span (by simp)))
    have h_e₂ : e₂ ∈ V₁ ⊔ V₂ ⊔ V₃ :=
      Submodule.mem_sup_right (Submodule.subset_span (by simp))
    exact add_mem (add_mem (Submodule.smul_mem _ _ h_e₀) (Submodule.smul_mem _ _ h_e₁))
      (Submodule.smul_mem _ _ h_e₂)

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter3.symmetric_three_subspace_dim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms symmetric_three_subspace_dim

/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter3.symmetric_three_subspace_dim_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms symmetric_three_subspace_dim_witness

end QuantBible.LinearAnalysis1.Module2.Chapter3
