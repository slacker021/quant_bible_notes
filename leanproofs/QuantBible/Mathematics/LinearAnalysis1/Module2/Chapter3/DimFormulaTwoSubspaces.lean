-- Zone 1: Targeted Imports
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Volume: Linear Analysis 1 (Module 2 - Finite-Dimensional Vector Spaces)
# Chapter: Chapter 3
# Target: Theorem: Dimension Formula for the Sum of Two Subspaces
# Markdown Proof: [[Proof of the Dimension Formula for the Sum of Two Subspaces]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 2.43
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The conclusion is cast to `ℤ` to avoid truncated `ℕ` subtraction.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`,
  `[Module 𝔽 V]`, `[Module.Finite 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3

-- Zone 5: Primary Target Theorem
/--
Establishes the dimension formula for the sum of two subspaces `V₁` and `V₂` of a
finite-dimensional vector space `V` over a field `𝔽`:
`dim(V₁ + V₂) = dim V₁ + dim V₂ - dim(V₁ ∩ V₂)`.
The identity is stated in `ℤ` to avoid truncated subtraction on `ℕ`.
-/
theorem dim_formula_two_subspaces
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Module.Finite 𝔽 V]
    (V₁ V₂ : Submodule 𝔽 V) :
    (Module.finrank 𝔽 (V₁ ⊔ V₂ : Submodule 𝔽 V) : ℤ) =
      (Module.finrank 𝔽 V₁ : ℤ) + (Module.finrank 𝔽 V₂ : ℤ) -
        (Module.finrank 𝔽 (V₁ ⊓ V₂ : Submodule 𝔽 V) : ℤ) := by
  -- Milestone 1: Apply the additive dimension formula for two subspaces in `ℕ`.
  have h_add :
      Module.finrank 𝔽 (V₁ ⊔ V₂ : Submodule 𝔽 V) + Module.finrank 𝔽 (V₁ ⊓ V₂ : Submodule 𝔽 V) =
        Module.finrank 𝔽 V₁ + Module.finrank 𝔽 V₂ :=
    Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
  -- Milestone 2: Cast the additive identity to `ℤ` and rearrange without truncated subtraction.
  have h_add_int :
      (Module.finrank 𝔽 (V₁ ⊔ V₂ : Submodule 𝔽 V) : ℤ) +
        (Module.finrank 𝔽 (V₁ ⊓ V₂ : Submodule 𝔽 V) : ℤ) =
      (Module.finrank 𝔽 V₁ : ℤ) + (Module.finrank 𝔽 V₂ : ℤ) := by
    exact_mod_cast h_add
  calc
    (Module.finrank 𝔽 (V₁ ⊔ V₂ : Submodule 𝔽 V) : ℤ) =
        ((Module.finrank 𝔽 (V₁ ⊔ V₂ : Submodule 𝔽 V) : ℤ) +
          (Module.finrank 𝔽 (V₁ ⊓ V₂ : Submodule 𝔽 V) : ℤ)) -
          (Module.finrank 𝔽 (V₁ ⊓ V₂ : Submodule 𝔽 V) : ℤ) := by ring
    _ = (Module.finrank 𝔽 V₁ : ℤ) + (Module.finrank 𝔽 V₂ : ℤ) -
          (Module.finrank 𝔽 (V₁ ⊓ V₂ : Submodule 𝔽 V) : ℤ) := by rw [h_add_int]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Supplies an explicit non-degenerate witness in `ℝ³` with
`V₁ = {(x, y, 0)}` and `V₂ = {(0, y, z)}`, satisfying `V₁ ⊓ V₂ ≠ ⊥`,
`V₁ ≠ V₂`, `V₁ ⊔ V₂ = ⊤`, and `3 = 2 + 2 - 1`.
-/
lemma dim_formula_two_subspaces_witness :
    ∃ (V₁ V₂ : Submodule ℝ (Fin 3 → ℝ)),
      V₁ ⊓ V₂ ≠ ⊥ ∧
      V₁ ≠ V₂ ∧
      V₁ ⊔ V₂ = ⊤ ∧
      (Module.finrank ℝ (V₁ ⊔ V₂ : Submodule ℝ (Fin 3 → ℝ)) : ℤ) =
        (Module.finrank ℝ V₁ : ℤ) + (Module.finrank ℝ V₂ : ℤ) -
          (Module.finrank ℝ (V₁ ⊓ V₂ : Submodule ℝ (Fin 3 → ℝ)) : ℤ) := by
  let V₁ : Submodule ℝ (Fin 3 → ℝ) :=
    { carrier := {v | v 2 = 0}
      add_mem' := fun {a b} ha hb => by
        change a 2 + b 2 = 0
        rw [ha, hb, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c {a} ha => by
        change c * a 2 = 0
        rw [ha, mul_zero] }
  let V₂ : Submodule ℝ (Fin 3 → ℝ) :=
    { carrier := {v | v 0 = 0}
      add_mem' := fun {a b} ha hb => by
        change a 0 + b 0 = 0
        rw [ha, hb, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c {a} ha => by
        change c * a 0 = 0
        rw [ha, mul_zero] }
  refine ⟨V₁, V₂, ?_, ?_, ?_, dim_formula_two_subspaces V₁ V₂⟩
  · intro h_bot
    have h_mem : (fun i : Fin 3 => if i = 1 then (1 : ℝ) else 0) ∈ V₁ ⊓ V₂ := by
      constructor <;> simp [V₁, V₂]
    rw [h_bot] at h_mem
    have := congr_fun h_mem 1
    simp at this
  · intro h_eq
    have h_mem : (fun i : Fin 3 => if i = 0 then (1 : ℝ) else 0) ∈ V₁ := by
      simp [V₁]
    rw [h_eq] at h_mem
    simp [V₂] at h_mem
  · ext v
    simp only [Submodule.mem_top, iff_true]
    have h_decomp :
        v = (fun i : Fin 3 => if i = 2 then 0 else v i) +
            (fun i : Fin 3 => if i = 2 then v i else 0) := by
      ext i
      fin_cases i <;> simp
    rw [h_decomp]
    exact Submodule.add_mem_sup (by simp [V₁]) (by simp [V₂])

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.dim_formula_two_subspaces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dim_formula_two_subspaces

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.dim_formula_two_subspaces_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dim_formula_two_subspaces_witness

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3
