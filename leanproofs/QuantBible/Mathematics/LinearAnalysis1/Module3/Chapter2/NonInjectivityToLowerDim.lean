import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Basic.Real.Basic

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 2
# Target: Theorem: Non-Injectivity of Linear Maps to Lower-Dimensional Spaces
# Markdown Proof: [[Proof of Non-Injectivity of Linear Maps to Lower-Dimensional Spaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Theorem 3.22 (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: The theorem is stated over an arbitrary scalar field `𝔽`
  rather than restricting to `ℝ` or `ℂ`; it applies immediately to both `ℝ` and `ℂ`.
  Additional Lean-only technical typeclasses: `[AddCommGroup V]`, `[Module 𝔽 V]`,
  `[FiniteDimensional 𝔽 V]`, `[AddCommGroup W]`, `[Module 𝔽 W]`, `[FiniteDimensional 𝔽 W]`,
  and `Module.finrank` in place of `dim`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Shows that no linear map from a finite-dimensional vector space `V` to a
finite-dimensional vector space `W` of strictly smaller dimension can be injective.
-/
theorem non_injective_of_finrank_lt
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    {W : Type*} [AddCommGroup W] [Module 𝔽 W] [FiniteDimensional 𝔽 W]
    (T : V →ₗ[𝔽] W)
    (h_dim : Module.finrank 𝔽 W < Module.finrank 𝔽 V) :
    ¬ Function.Injective T := by
  by_cases h_w_zero : Module.finrank 𝔽 W = 0
  · -- Boundary Case: `dim W = 0`, hence `W = {0}` and `ker T = V ≠ {0}`.
    have h_w_subsingleton : Subsingleton W :=
      Module.finrank_zero_iff.mp h_w_zero
    have h_v_pos : 0 < Module.finrank 𝔽 V := by
      omega
    have h_ker_top : LinearMap.ker T = ⊤ := by
      ext v
      simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
      exact Subsingleton.elim (T v) 0
    have h_ker_ne_bot : LinearMap.ker T ≠ ⊥ := by
      intro h_bot
      have h_top_eq_bot : (⊤ : Submodule 𝔽 V) = ⊥ := h_ker_top.symm.trans h_bot
      have h_finrank_top : Module.finrank 𝔽 (⊤ : Submodule 𝔽 V) = Module.finrank 𝔽 V :=
        finrank_top 𝔽 V
      have h_finrank_bot : Module.finrank 𝔽 (⊥ : Submodule 𝔽 V) = 0 :=
        finrank_bot 𝔽 V
      rw [h_top_eq_bot, h_finrank_bot] at h_finrank_top
      omega
    intro h_inj
    exact h_ker_ne_bot (LinearMap.ker_eq_bot.mpr h_inj)
  · -- General Case: `dim V > dim W ≥ 1` via the Fundamental Theorem of Linear Maps.
    have h_rank_nullity :
        Module.finrank 𝔽 (LinearMap.range T) + Module.finrank 𝔽 (LinearMap.ker T) =
          Module.finrank 𝔽 V := by
      have h_iso : Module.finrank 𝔽 (V ⧸ LinearMap.ker T) = Module.finrank 𝔽 (LinearMap.range T) :=
        LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange T)
      rw [← h_iso]
      exact Submodule.finrank_quotient_add_finrank (LinearMap.ker T)
    have h_range_le : Module.finrank 𝔽 (LinearMap.range T) ≤ Module.finrank 𝔽 W :=
      Submodule.finrank_le (LinearMap.range T)
    have h_ker_pos : 0 < Module.finrank 𝔽 (LinearMap.ker T) := by
      omega
    have h_ker_ne_bot : LinearMap.ker T ≠ ⊥ := by
      intro h_bot
      have h_finrank_bot : Module.finrank 𝔽 (⊥ : Submodule 𝔽 V) = 0 :=
        finrank_bot 𝔽 V
      rw [h_bot, h_finrank_bot] at h_ker_pos
      omega
    intro h_inj
    exact h_ker_ne_bot (LinearMap.ker_eq_bot.mpr h_inj)

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `non_injective_of_finrank_lt` are jointly
satisfiable by the coordinate projection `T : ℝ³ → ℝ²`, `T(x₁, x₂, x₃) = (x₁, x₂)`.
-/
lemma non_injective_of_finrank_lt_witness :
    ∃ (T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      Module.finrank ℝ (Fin 2 → ℝ) < Module.finrank ℝ (Fin 3 → ℝ) ∧
      T ![0, 0, 1] = T ![0, 0, 0] ∧
      (![0, 0, 1] : Fin 3 → ℝ) ≠ ![0, 0, 0] := by
  let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x i => x ⟨i.val, by omega⟩
      map_add' := fun x y => by ext i; rfl
      map_smul' := fun c x => by ext i; rfl }
  refine ⟨T, ?_, ?_, ?_⟩
  · simp
  · ext i
    fin_cases i <;> rfl
  · intro h_eq
    have h_at_2 := congr_fun h_eq 2
    norm_num at h_at_2

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.non_injective_of_finrank_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms non_injective_of_finrank_lt

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.non_injective_of_finrank_lt_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms non_injective_of_finrank_lt_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2
