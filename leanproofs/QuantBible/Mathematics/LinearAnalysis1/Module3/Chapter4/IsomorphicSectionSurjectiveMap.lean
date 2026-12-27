-- Zone 1: Targeted Imports
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.EquivalenceInvertibilityBijectivity

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 4 - Invertibility and Isomorphisms
# Target: Proposition: Isomorphic Section of a Surjective Linear Map
# Markdown Proof: [[Proof of Isomorphic Section of a Surjective Linear Map]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 3D
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `F ∈ {ℝ, ℂ}` to an arbitrary `Field F`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`,
  `[Module F V]`, `[FiniteDimensional F V]`, `[AddCommGroup W]`, `[Module F W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4

-- Zone 5: Primary Target Theorem
/--
Establishes that for any surjective linear map `T : V →ₗ[F] W` from a finite-dimensional vector
space `V` to an arbitrary vector space `W`, there exists a subspace `U` of `V` such that the
restriction `T.domRestrict U : U →ₗ[F] W` is invertible (an isomorphism of `U` onto `W`).
-/
theorem isomorphic_section_surjective_map
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {W : Type*} [AddCommGroup W] [Module F W]
    (T : V →ₗ[F] W)
    (h_surj : Function.Surjective T) :
    ∃ U : Submodule F V,
      ∃ S : W →ₗ[F] U,
        S.comp (T.domRestrict U) = LinearMap.id ∧
        (T.domRestrict U).comp S = LinearMap.id := by
  -- Milestone 1: Obtain a complementary subspace U such that V = ker T ⊕ U.
  obtain ⟨U, h_compl⟩ := Submodule.exists_isCompl (LinearMap.ker T)
  have h_sup : LinearMap.ker T ⊔ U = ⊤ := h_compl.sup_eq_top
  have h_inf : LinearMap.ker T ⊓ U = ⊥ := h_compl.inf_eq_bot
  let T_U : U →ₗ[F] W := T.domRestrict U
  -- Milestone 2: Prove injectivity of T_U via ker T ⊓ U = ⊥.
  have h_inj_U : Function.Injective T_U := by
    rw [← LinearMap.ker_eq_bot]
    apply le_antisymm _ bot_le
    intro u hu
    have h_Tu_zero : T u.val = 0 := hu
    have h_mem_ker : u.val ∈ LinearMap.ker T := h_Tu_zero
    have h_mem_inf : u.val ∈ LinearMap.ker T ⊓ U := ⟨h_mem_ker, u.property⟩
    rw [h_inf] at h_mem_inf
    exact Subtype.ext h_mem_inf
  -- Milestone 3: Prove surjectivity of T_U via surjectivity of T and V = ker T + U.
  have h_surj_U : Function.Surjective T_U := by
    intro w
    obtain ⟨v, hv⟩ := h_surj w
    have h_v_mem : v ∈ LinearMap.ker T ⊔ U := by
      rw [h_sup]
      trivial
    obtain ⟨x, hx, u, hu, h_eq⟩ := Submodule.mem_sup.mp h_v_mem
    refine ⟨⟨u, hu⟩, ?_⟩
    have h_Tx : T x = 0 := hx
    calc
      T_U ⟨u, hu⟩ = T u := rfl
      _ = 0 + T u := (zero_add (T u)).symm
      _ = T x + T u := by rw [h_Tx]
      _ = T (x + u) := (T.map_add x u).symm
      _ = T v := by rw [h_eq]
      _ = w := hv
  -- Milestone 4: Apply equivalence of invertibility and bijectivity to T_U.
  refine ⟨U, ?_⟩
  exact (equivalence_invertibility_bijectivity T_U).mpr ⟨h_inj_U, h_surj_U⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the projection `T : (ℝ × ℝ) →ₗ[ℝ] ℝ`, `T(x₁, x₂) = x₁`, provides an explicit
non-degenerate witness satisfying all hypotheses and conclusions of
`isomorphic_section_surjective_map`.
-/
lemma isomorphic_section_surjective_map_witness :
    ∃ (T : (ℝ × ℝ) →ₗ[ℝ] ℝ),
      Function.Surjective T ∧
      (∃ U : Submodule ℝ (ℝ × ℝ),
        ∃ S : ℝ →ₗ[ℝ] U,
          S.comp (T.domRestrict U) = LinearMap.id ∧
          (T.domRestrict U).comp S = LinearMap.id) ∧
      T (1, 0) ≠ T (0, 0) := by
  let T : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
  have h_surj : Function.Surjective T := fun x => ⟨(x, 0), rfl⟩
  refine ⟨T, h_surj, isomorphic_section_surjective_map T h_surj, ?_⟩
  change (1 : ℝ) ≠ 0
  norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.isomorphic_section_surjective_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isomorphic_section_surjective_map

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.isomorphic_section_surjective_map_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isomorphic_section_surjective_map_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4
