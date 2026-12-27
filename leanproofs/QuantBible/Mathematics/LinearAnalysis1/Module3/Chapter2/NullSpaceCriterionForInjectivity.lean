-- Zone 1: Targeted Imports
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Prod
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3, Chapter 2 — Null Spaces and Ranges
# Target: Theorem: Null-Space Criterion for Injectivity
# Markdown Proof: [[Proof of Null-Space Criterion for Injectivity]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 3.15
  (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from `𝔽 ∈ {ℝ, ℂ}` to an arbitrary field `𝔽`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`,
  `[AddCommGroup W]`, `[Module 𝔽 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter2

-- Zone 5: Primary Target Theorem
/--
A linear map `T : V →ₗ[𝔽] W` is injective if and only if its null space (kernel) is trivial.
-/
theorem null_space_criterion_for_injectivity
    {𝔽 : Type*} [Field 𝔽]
    {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
    (T : V →ₗ[𝔽] W) :
    Function.Injective T ↔ LinearMap.ker T = ⊥ := by
  constructor
  · -- Forward direction: T injective implies ker T = {0}.
    intro h_inj
    ext v
    constructor
    · intro hv
      have h_zero_image : T v = T 0 := by
        calc
          T v = 0 := hv
          _ = T 0 := (map_zero T).symm
      exact h_inj h_zero_image
    · intro hv
      have h_v_eq_zero : v = 0 := hv
      calc
        T v = T 0 := by rw [h_v_eq_zero]
        _ = 0 := map_zero T
  · -- Converse direction: ker T = {0} implies T injective.
    intro h_ker u v h_eq
    have h_diff_zero : T (u - v) = 0 := by
      calc
        T (u - v) = T (u + (-v)) := by rw [sub_eq_add_neg]
        _ = T u + T (-v) := map_add T u (-v)
        _ = T u + (-T v) := by rw [map_neg T v]
        _ = T v + (-T v) := by rw [h_eq]
        _ = 0 := add_neg_cancel (T v)
    have h_mem_ker : u - v ∈ LinearMap.ker T := h_diff_zero
    have h_sub_zero : u - v = 0 := by
      rw [h_ker] at h_mem_ker
      exact h_mem_ker
    calc
      u = u + 0 := (add_zero u).symm
      _ = u + (-v + v) := by rw [neg_add_cancel v]
      _ = (u - v) + v := by rw [← add_assoc, ← sub_eq_add_neg]
      _ = 0 + v := by rw [h_sub_zero]
      _ = v := zero_add v

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `null_space_criterion_for_injectivity` are jointly satisfiable
by the explicit non-degenerate injective linear map `x ↦ (x, 0)` from `ℝ` to `ℝ × ℝ`.
-/
lemma null_space_criterion_for_injectivity_witness :
    ∃ (T : ℝ →ₗ[ℝ] ℝ × ℝ),
      Function.Injective T ∧
      LinearMap.ker T = ⊥ ∧
      Nontrivial ℝ := by
  let T : ℝ →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun x => (x, 0)
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun c x => by ext <;> simp }
  have h_inj : Function.Injective T := fun _ _ h_xy => congrArg Prod.fst h_xy
  exact ⟨T, h_inj, (null_space_criterion_for_injectivity T).mp h_inj, inferInstance⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.null_space_criterion_for_injectivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms null_space_criterion_for_injectivity

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.null_space_criterion_for_injectivity_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms null_space_criterion_for_injectivity_witness

end QuantBible.LinearAnalysis1.Module3.Chapter2
