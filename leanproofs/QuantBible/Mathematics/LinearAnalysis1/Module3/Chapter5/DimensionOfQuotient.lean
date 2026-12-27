-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 5 - Quotient Spaces
# Target: Theorem: Dimension of a Quotient Space
# Markdown Proof: [[Proof of Dimension of a Quotient Space]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorems 3.91 and 3.92
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1, generalized
  from `F ∈ {ℝ, ℂ}` to an arbitrary field `F`. Additional Lean-only technical typeclasses:
  `[Field F]`, `[AddCommGroup V]`, `[Module F V]`, and `[Module.Finite F V]` (for the finite-
  dimensional dimension formula).
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter5

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

/--
Establishes that for any vector space `V` over a field `F` and any subspace `U`,
the canonical quotient map `π := U.mkQ : V →ₗ[F] (V ⧸ U)` is surjective and has
kernel equal to `U`. No finite-dimensionality assumption is required.
-/
theorem quotient_map_ker_and_range
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (U : Submodule F V) :
    LinearMap.ker U.mkQ = U ∧ LinearMap.range U.mkQ = ⊤ := by
  constructor
  · -- Milestone 1: Establish `ker π = U` via `π(v) = 0 ↔ v ∈ U`.
    ext v
    have h_mem : v ∈ LinearMap.ker U.mkQ ↔ U.mkQ v = 0 := Iff.rfl
    rw [h_mem, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  · -- Milestone 2: Establish `range π = ⊤` by surjectivity of the quotient map.
    rw [LinearMap.range_eq_top]
    intro q
    exact Submodule.Quotient.mk_surjective U q

/--
Establishes that when `V` is finite-dimensional over `F` and `U` is a subspace of `V`,
the quotient space `V ⧸ U` is finite-dimensional and satisfies
`finrank F (V ⧸ U) = finrank F V - finrank F U`, together with the additive identity
`finrank F V = finrank F U + finrank F (V ⧸ U)` and the domain guard
`finrank F U ≤ finrank F V` for natural-number subtraction.
-/
theorem dimension_of_quotient_space
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (U : Submodule F V) :
    Module.Finite F (V ⧸ U) ∧
    Module.finrank F V = Module.finrank F U + Module.finrank F (V ⧸ U) ∧
    Module.finrank F U ≤ Module.finrank F V ∧
    Module.finrank F (V ⧸ U) = Module.finrank F V - Module.finrank F U := by
  -- Milestone 1: Apply the rank-nullity relation to the quotient `V ⧸ U` and subspace `U`.
  have h_rn : Module.finrank F (V ⧸ U) + Module.finrank F U = Module.finrank F V :=
    Submodule.finrank_quotient_add_finrank U
  -- Milestone 2: Derive the additive dimension formula and the subtraction guard.
  have h_add : Module.finrank F V = Module.finrank F U + Module.finrank F (V ⧸ U) := by
    calc
      Module.finrank F V
          = Module.finrank F (V ⧸ U) + Module.finrank F U := h_rn.symm
      _ = Module.finrank F U + Module.finrank F (V ⧸ U) := Nat.add_comm _ _
  have h_le : Module.finrank F U ≤ Module.finrank F V := by
    omega
  have h_sub : Module.finrank F (V ⧸ U) = Module.finrank F V - Module.finrank F U := by
    omega
  exact ⟨inferInstance, h_add, h_le, h_sub⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the hypotheses of `quotient_map_ker_and_range` and
`dimension_of_quotient_space` are jointly satisfiable on `V = Fin 3 → ℝ` with the
proper nonzero subspace `U = {x | x 2 = 0}` and a nonzero coset `U.mkQ ![0, 0, 1] ≠ 0`.
-/
lemma dimension_of_quotient_space_witness :
    ∃ (U : Submodule ℝ (Fin 3 → ℝ)),
      Nontrivial (Fin 3 → ℝ) ∧
      U ≠ ⊥ ∧
      U ≠ ⊤ ∧
      U.mkQ ![0, 0, 1] ≠ 0 := by
  let U : Submodule ℝ (Fin 3 → ℝ) :=
    { carrier := {x | x 2 = 0}
      add_mem' := fun {a b} hx hy => by
        change (a + b) 2 = 0
        rw [Pi.add_apply, hx, hy, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c {a} hx => by
        change (c • a) 2 = 0
        rw [Pi.smul_apply, smul_eq_mul, hx, mul_zero] }
  refine ⟨U, inferInstance, ?_, ?_, ?_⟩
  · intro h_bot
    have h_mem : (![1, 0, 0] : Fin 3 → ℝ) ∈ U := by
      change (![1, 0, 0] : Fin 3 → ℝ) 2 = 0
      rfl
    rw [h_bot, Submodule.mem_bot] at h_mem
    have h0 : (![1, 0, 0] : Fin 3 → ℝ) 0 = (0 : Fin 3 → ℝ) 0 := congrFun h_mem 0
    norm_num at h0
  · intro h_top
    have h_mem : (![0, 0, 1] : Fin 3 → ℝ) ∈ U := by
      rw [h_top]
      exact Submodule.mem_top
    change (![0, 0, 1] : Fin 3 → ℝ) 2 = 0 at h_mem
    norm_num at h_mem
  · intro h_zero
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h_zero
    change (![0, 0, 1] : Fin 3 → ℝ) 2 = 0 at h_zero
    norm_num at h_zero

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.quotient_map_ker_and_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quotient_map_ker_and_range

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.dimension_of_quotient_space' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dimension_of_quotient_space

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.dimension_of_quotient_space_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dimension_of_quotient_space_witness

end QuantBible.LinearAnalysis1.Module3.Chapter5
