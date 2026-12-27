-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.EquivalenceInvertibilityBijectivity

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 4 - Invertibility and Isomorphisms
# Target: Theorem: Equivalence of Invertibility, Injectivity, and Surjectivity on Equidimensional Spaces
# Markdown Proof: [[Proof of Equivalence of Invertibility Injectivity and Surjectivity on Equidimensional Spaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 3.69 & 3.74
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `F ∈ {ℝ, ℂ}` to an arbitrary `Field F`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`,
  `[Module F V]`, `[FiniteDimensional F V]`, `[AddCommGroup W]`, `[Module F W]`,
  `[FiniteDimensional F W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4

-- Zone 5: Primary Target Theorem
/--
Establishes that for a linear map `T : V →ₗ[F] W` between finite-dimensional vector spaces of
equal dimension over a field `F`, invertibility, injectivity, and surjectivity are equivalent.
-/
theorem equivalence_invert_inj_surj_equidim
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (h_dim : Module.finrank F V = Module.finrank F W)
    (T : V →ₗ[F] W) :
    ((∃ S : W →ₗ[F] V, S.comp T = LinearMap.id ∧ T.comp S = LinearMap.id) ↔
      Function.Injective T) ∧
    (Function.Injective T ↔ Function.Surjective T) := by
  -- Step 1: Fundamental Theorem of Linear Maps (rank-nullity).
  have h_rank_nullity :
      Module.finrank F (LinearMap.range T) + Module.finrank F (LinearMap.ker T) =
        Module.finrank F V :=
    LinearMap.finrank_range_add_finrank_ker T
  -- Step 2: Equivalence of injectivity and surjectivity.
  have h_inj_iff_surj : Function.Injective T ↔ Function.Surjective T := by
    constructor
    · -- Injective implies surjective.
      intro h_inj
      have h_ker_bot : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot.mpr h_inj
      have h_ker_dim : Module.finrank F (LinearMap.ker T) = 0 := by
        rw [h_ker_bot, finrank_bot]
      have h_range_dim : Module.finrank F (LinearMap.range T) = Module.finrank F W := by
        omega
      have h_range_top : LinearMap.range T = ⊤ :=
        Submodule.eq_top_of_finrank_eq h_range_dim
      exact LinearMap.range_eq_top.mp h_range_top
    · -- Surjective implies injective.
      intro h_surj
      have h_range_top : LinearMap.range T = ⊤ := LinearMap.range_eq_top.mpr h_surj
      have h_range_dim : Module.finrank F (LinearMap.range T) = Module.finrank F W := by
        rw [h_range_top, finrank_top]
      have h_ker_dim : Module.finrank F (LinearMap.ker T) = 0 := by
        omega
      have h_ker_bot : LinearMap.ker T = ⊥ :=
        Submodule.finrank_eq_zero.mp h_ker_dim
      exact LinearMap.ker_eq_bot.mp h_ker_bot
  -- Step 3: Equivalence of invertibility and injectivity via bijectivity.
  have h_inv_iff_inj :
      (∃ S : W →ₗ[F] V, S.comp T = LinearMap.id ∧ T.comp S = LinearMap.id) ↔
        Function.Injective T := by
    rw [equivalence_invertibility_bijectivity T]
    exact ⟨fun h => h.1, fun h_inj => ⟨h_inj, h_inj_iff_surj.mp h_inj⟩⟩
  exact ⟨h_inv_iff_inj, h_inj_iff_surj⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the shear operator `T(x₁, x₂) = (x₁ + x₂, x₂)` on `ℝ × ℝ` provides an explicit
non-degenerate witness satisfying all hypotheses simultaneously.
-/
lemma equivalence_invert_inj_surj_equidim_witness :
    ∃ (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)),
      Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (ℝ × ℝ) ∧
      (∃ S : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ), S.comp T = LinearMap.id ∧ T.comp S = LinearMap.id) ∧
      Function.Injective T ∧
      Function.Surjective T ∧
      T (1, 0) ≠ T (0, 0) := by
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.1 + p.2, p.2)
      map_add' := fun p q => by
        ext
        · dsimp; ring
        · rfl
      map_smul' := fun c p => by
        ext
        · dsimp; ring
        · rfl }
  let S : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.1 - p.2, p.2)
      map_add' := fun p q => by
        ext
        · dsimp; ring
        · rfl
      map_smul' := fun c p => by
        ext
        · dsimp; ring
        · rfl }
  have h_inv : S.comp T = LinearMap.id ∧ T.comp S = LinearMap.id := by
    constructor <;> ext p <;> dsimp [T, S] <;> ring
  have h_equiv := equivalence_invert_inj_surj_equidim (rfl : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (ℝ × ℝ)) T
  have h_inj : Function.Injective T := h_equiv.1.mp ⟨S, h_inv⟩
  have h_surj : Function.Surjective T := h_equiv.2.mp h_inj
  have h_nondeg : T (1, 0) ≠ T (0, 0) := by
    intro h
    have h_fst : (1 : ℝ) + 0 = 0 + 0 := congr_arg Prod.fst h
    norm_num at h_fst
  exact ⟨T, rfl, ⟨S, h_inv⟩, h_inj, h_surj, h_nondeg⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.equivalence_invert_inj_surj_equidim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalence_invert_inj_surj_equidim

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.equivalence_invert_inj_surj_equidim_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalence_invert_inj_surj_equidim_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4
