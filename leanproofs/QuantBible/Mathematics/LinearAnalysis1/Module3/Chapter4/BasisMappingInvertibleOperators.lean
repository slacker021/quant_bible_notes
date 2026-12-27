-- Zone 1: Targeted Imports
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 3 / Chapter 4 - Invertibility and Isomorphisms
# Target: Theorem: Basis-Mapping Characterization of Invertible Operators
# Markdown Proof: [[Proof of Basis-Mapping Characterization of Invertible Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 3D
# Signature Fidelity Note: The theorem is stated over an arbitrary field `F` and a
  finite-dimensional vector space `V` over `F` (generalizing the Markdown scalars
  `ℝ` and `ℂ`). Additional Lean-only technical typeclasses: `[Field F]`,
  `[AddCommGroup V]`, `[Module F V]`, and `[FiniteDimensional F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a linear operator admits a two-sided linear inverse if and only if
it is bijective.
-/
private lemma invertible_iff_bijective {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : V →ₗ[F] V) :
    (∃ S : V →ₗ[F] V, S.comp T = LinearMap.id ∧ T.comp S = LinearMap.id) ↔
      Function.Bijective T := by
  constructor
  · rintro ⟨S, hST, hTS⟩
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have h := congrArg (fun f : V →ₗ[F] V => f x) hST
      have h' := congrArg (fun f : V →ₗ[F] V => f y) hST
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h h'
      rw [← h, ← h', hxy]
    · intro y
      refine ⟨S y, ?_⟩
      have h := congrArg (fun f : V →ₗ[F] V => f y) hTS
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h
  · intro hbij
    let e : V ≃ₗ[F] V := LinearEquiv.ofBijective T hbij
    refine ⟨e.symm.toLinearMap, ?_, ?_⟩
    · ext x
      simp [e]
    · ext y
      simp [e]

-- Zone 5: Primary Target Theorem
/--
Characterizes invertibility of a linear operator `T` on a finite-dimensional
vector space `V` of dimension `n = Module.finrank F V` via the equivalence of
the following three conditions:
(a) `T` is invertible (admits a two-sided linear inverse);
(b) for every basis `b` of `V` indexed by `Fin n`, the image family `T ∘ b` is
    a basis of `V` (linearly independent and spanning `V`);
(c) there exists a basis `b` of `V` indexed by `Fin n` such that `T ∘ b` is a
    basis of `V`.
-/
theorem basis_mapping_invertible_operators
    {F V : Type*}
    [Field F]
    [AddCommGroup V]
    [Module F V]
    [FiniteDimensional F V]
    (T : V →ₗ[F] V) :
    ((∃ S : V →ₗ[F] V, S.comp T = LinearMap.id ∧ T.comp S = LinearMap.id) ↔
      (∀ b : Module.Basis (Fin (Module.finrank F V)) F V,
        LinearIndependent F (T ∘ b) ∧ Submodule.span F (Set.range (T ∘ b)) = ⊤)) ∧
    ((∀ b : Module.Basis (Fin (Module.finrank F V)) F V,
        LinearIndependent F (T ∘ b) ∧ Submodule.span F (Set.range (T ∘ b)) = ⊤) ↔
      (∃ b : Module.Basis (Fin (Module.finrank F V)) F V,
        LinearIndependent F (T ∘ b) ∧ Submodule.span F (Set.range (T ∘ b)) = ⊤)) := by
  have h_a_to_b :
      (∃ S : V →ₗ[F] V, S.comp T = LinearMap.id ∧ T.comp S = LinearMap.id) →
      (∀ b : Module.Basis (Fin (Module.finrank F V)) F V,
        LinearIndependent F (T ∘ b) ∧ Submodule.span F (Set.range (T ∘ b)) = ⊤) := by
    intro h_inv b
    have h_bij : Function.Bijective T := (invertible_iff_bijective T).mp h_inv
    have h_inj : Function.Injective T := h_bij.1
    have h_surj : Function.Surjective T := h_bij.2
    have h_li : LinearIndependent F (T ∘ b) :=
      b.linearIndependent.map' T (LinearMap.ker_eq_bot.mpr h_inj)
    have h_span : Submodule.span F (Set.range (T ∘ b)) = ⊤ := by
      have h_range_img : Set.range (T ∘ b) = T '' Set.range b := by
        ext y
        simp
      rw [h_range_img, ← Submodule.map_span, b.span_eq, Submodule.map_top]
      exact LinearMap.range_eq_top.mpr h_surj
    exact ⟨h_li, h_span⟩
  have h_b_to_c :
      (∀ b : Module.Basis (Fin (Module.finrank F V)) F V,
        LinearIndependent F (T ∘ b) ∧ Submodule.span F (Set.range (T ∘ b)) = ⊤) →
      (∃ b : Module.Basis (Fin (Module.finrank F V)) F V,
        LinearIndependent F (T ∘ b) ∧ Submodule.span F (Set.range (T ∘ b)) = ⊤) := by
    intro h_all
    let b₀ : Module.Basis (Fin (Module.finrank F V)) F V := Module.finBasis F V
    exact ⟨b₀, h_all b₀⟩
  have h_c_to_a :
      (∃ b : Module.Basis (Fin (Module.finrank F V)) F V,
        LinearIndependent F (T ∘ b) ∧ Submodule.span F (Set.range (T ∘ b)) = ⊤) →
      (∃ S : V →ₗ[F] V, S.comp T = LinearMap.id ∧ T.comp S = LinearMap.id) := by
    rintro ⟨b, _, h_span⟩
    have h_range_eq_span : LinearMap.range T = Submodule.span F (Set.range (T ∘ b)) := by
      have h_range_img : Set.range (T ∘ b) = T '' Set.range b := by
        ext y
        simp
      rw [h_range_img, ← Submodule.map_span, b.span_eq, Submodule.map_top]
    have h_range_top : LinearMap.range T = ⊤ := by
      rw [h_range_eq_span, h_span]
    have h_surj : Function.Surjective T := LinearMap.range_eq_top.mp h_range_top
    have h_inj : Function.Injective T := LinearMap.injective_iff_surjective.mpr h_surj
    exact (invertible_iff_bijective T).mpr ⟨h_inj, h_surj⟩
  exact ⟨⟨h_a_to_b, fun h_b => h_c_to_a (h_b_to_c h_b)⟩,
         ⟨h_b_to_c, fun h_c => h_a_to_b (h_c_to_a h_c)⟩⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Exhibits the explicit non-degenerate witness on `Fin 2 → ℝ` given by the shear
operator `T(x₀, x₁) = (x₀ + x₁, x₁)`, satisfying invertibility together with
non-triviality of `T`.
-/
lemma basis_mapping_invertible_operators_witness :
    ∃ T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ),
      (∃ S : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ),
        S.comp T = LinearMap.id ∧ T.comp S = LinearMap.id) ∧
      T ≠ LinearMap.id := by
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x i => if i = 0 then x 0 + x 1 else x 1
      map_add' := fun x y => by
        ext i
        fin_cases i <;> (simp; try ring)
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> (simp; try ring) }
  let S : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x i => if i = 0 then x 0 - x 1 else x 1
      map_add' := fun x y => by
        ext i
        fin_cases i <;> (simp; try ring)
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> (simp; try ring) }
  refine ⟨T, ⟨S, ?_, ?_⟩, ?_⟩
  · ext x i
    fin_cases i <;> simp [T, S]
  · ext x i
    fin_cases i <;> simp [T, S]
  · intro h_eq
    have h_app := congrArg (fun f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) => f (fun _ => (1 : ℝ)) 0) h_eq
    simp [T] at h_app

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.basis_mapping_invertible_operators' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms basis_mapping_invertible_operators

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.basis_mapping_invertible_operators_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms basis_mapping_invertible_operators_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4
