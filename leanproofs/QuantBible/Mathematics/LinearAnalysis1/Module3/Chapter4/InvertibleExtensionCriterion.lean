-- Zone 1: Targeted Imports
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FinCases

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 3 / Chapter 4 - Invertibility and Isomorphisms
# Target: Theorem: Invertible Extension Criterion for Injective Maps on Subspaces
# Markdown Proof: [[Proof of Invertible Extension Criterion for Injective Maps on Subspaces]]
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

-- Zone 5: Primary Target Theorem
/--
Shows that a linear map `S : U →ₗ[F] V` from a subspace `U` of a
finite-dimensional vector space `V` is injective if and only if it extends to
an invertible linear operator `T : V →ₗ[F] V` agreeing with `S` on `U`.
-/
theorem invertible_extension_criterion
    {F V : Type*}
    [Field F]
    [AddCommGroup V]
    [Module F V]
    [FiniteDimensional F V]
    (U : Submodule F V)
    (S : U →ₗ[F] V) :
    Function.Injective S ↔
      ∃ T : V →ₗ[F] V,
        (∃ R : V →ₗ[F] V, R.comp T = LinearMap.id ∧ T.comp R = LinearMap.id) ∧
        ∀ u : U, T u = S u := by
  constructor
  · intro h_inj
    -- Milestone 1: Obtain complementary subspaces for `U` and `range S`.
    obtain ⟨U', hU'⟩ := Submodule.exists_isCompl U
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl (LinearMap.range S)
    -- Milestone 2: Construct the linear equivalence from `U` onto `range S`.
    let e₁ : U ≃ₗ[F] LinearMap.range S := LinearEquiv.ofInjective S h_inj
    have h_dim_range : Module.finrank F (LinearMap.range S) = Module.finrank F U :=
      e₁.symm.finrank_eq
    -- Milestone 3: Match the dimensions of the complementary subspaces.
    have h_sum_U : Module.finrank F U + Module.finrank F U' = Module.finrank F V :=
      Submodule.finrank_add_eq_of_isCompl hU'
    have h_sum_W : Module.finrank F (LinearMap.range S) + Module.finrank F W' =
        Module.finrank F V :=
      Submodule.finrank_add_eq_of_isCompl hW'
    have h_dim_compl : Module.finrank F U' = Module.finrank F W' := by
      omega
    -- Milestone 4: Construct a linear equivalence between the complements.
    let e₂ : U' ≃ₗ[F] W' := LinearEquiv.ofFinrankEq U' W' h_dim_compl
    -- Milestone 5: Glue `e₁` and `e₂` into an automorphism of `V`.
    let e_dom : (U × U') ≃ₗ[F] V := Submodule.prodEquivOfIsCompl U U' hU'
    let e_cod : (LinearMap.range S × W') ≃ₗ[F] V :=
      Submodule.prodEquivOfIsCompl (LinearMap.range S) W' hW'
    let e : V ≃ₗ[F] V := e_dom.symm.trans ((e₁.prodCongr e₂).trans e_cod)
    refine ⟨e.toLinearMap, ⟨e.symm.toLinearMap, ?_, ?_⟩, ?_⟩
    · ext x
      simp [e]
    · ext y
      simp [e]
    · intro u
      have h_dom_apply : e_dom (u, 0) = (u : V) := by
        simp [e_dom]
      have h_symm_apply : e_dom.symm (u : V) = (u, 0) :=
        e_dom.symm_apply_eq.mpr h_dom_apply.symm
      change e_cod (e₁ (e_dom.symm (u : V)).1, e₂ (e_dom.symm (u : V)).2) = S u
      rw [h_symm_apply]
      simp [e_cod, e₁]
  · rintro ⟨T, ⟨R, hRT, _⟩, h_ext⟩
    intro u₁ u₂ h_eq
    have h_T_eq : T u₁ = T u₂ := by
      calc
        T u₁ = S u₁ := h_ext u₁
        _ = S u₂ := h_eq
        _ = T u₂ := (h_ext u₂).symm
    have h_R_eq : R (T u₁) = R (T u₂) := congrArg R h_T_eq
    have h₁ := congrArg (fun f : V →ₗ[F] V => f u₁) hRT
    have h₂ := congrArg (fun f : V →ₗ[F] V => f u₂) hRT
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h₁ h₂
    have h_val : (u₁ : V) = (u₂ : V) := by
      rw [← h₁, ← h₂, h_R_eq]
    exact Subtype.ext h_val

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses and conclusion of
`invertible_extension_criterion` are simultaneously satisfied on `Fin 2 → ℝ`
with the coordinate subspace `{(x, 0)}` and the injective map
`S (x, 0) = (0, x)`, extended by the coordinate-swap operator.
-/
lemma invertible_extension_criterion_witness :
    ∃ (U : Submodule ℝ (Fin 2 → ℝ))
      (S : U →ₗ[ℝ] (Fin 2 → ℝ))
      (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      U ≠ ⊥ ∧
      U ≠ ⊤ ∧
      Function.Injective S ∧
      (∃ R : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), R.comp T = LinearMap.id ∧ T.comp R = LinearMap.id) ∧
      (∀ u : U, T u = S u) := by
  let U : Submodule ℝ (Fin 2 → ℝ) :=
    { carrier := {x | x 1 = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb => by
        change a 1 + b 1 = 0
        have ha' : a 1 = 0 := ha
        have hb' : b 1 = 0 := hb
        rw [ha', hb', add_zero]
      smul_mem' := fun c {a} ha => by
        change c * a 1 = 0
        have ha' : a 1 = 0 := ha
        rw [ha', mul_zero] }
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x i => if i = 0 then x 1 else x 0
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  let S : U →ₗ[ℝ] (Fin 2 → ℝ) := T.comp U.subtype
  have hU_ne_bot : U ≠ ⊥ := by
    intro h_bot
    let v : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    have hv_mem : v ∈ U := by simp [U, v]
    rw [h_bot] at hv_mem
    have h0 := congrFun hv_mem 0
    simp [v] at h0
  have hU_ne_top : U ≠ ⊤ := by
    intro h_top
    let w : Fin 2 → ℝ := fun i => if i = 1 then 1 else 0
    have hw_mem : w ∈ U := by rw [h_top]; trivial
    simp [U, w] at hw_mem
  have hTT : T.comp T = LinearMap.id := by
    ext x i
    fin_cases i <;> simp [T]
  have h_inv : ∃ R : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ),
      R.comp T = LinearMap.id ∧ T.comp R = LinearMap.id := ⟨T, hTT, hTT⟩
  have h_ext : ∀ u : U, T u = S u := fun _ => rfl
  have h_inj : Function.Injective S :=
    (invertible_extension_criterion U S).mpr ⟨T, h_inv, h_ext⟩
  exact ⟨U, S, T, hU_ne_bot, hU_ne_top, h_inj, h_inv, h_ext⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.invertible_extension_criterion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invertible_extension_criterion

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.invertible_extension_criterion_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invertible_extension_criterion_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4
