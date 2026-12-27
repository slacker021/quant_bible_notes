-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 6 - Duality
# Target: Propositions 1–2: Natural Isomorphisms for Subspace and Quotient Duals
# Markdown Proof: [[Proof of Natural Isomorphisms for Subspace and Quotient Duals]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 over an
  arbitrary field `F` (specializing cleanly to `ℝ` and `ℂ`), with `V` arbitrary in
  Proposition 1(a) and Proposition 2, and `V` finite-dimensional in Proposition 1(b)–(c).
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]

section Proposition1

/--
Proposition 1(a): For an arbitrary vector space `V` over `F` and any subspace `U`,
the kernel of the dual inclusion map `U.subtype.dualMap : V' →ₗ[F] U'` equals the
annihilator `U.dualAnnihilator`.
-/
theorem ker_subtype_dualMap_eq_dualAnnihilator (U : Submodule F V) :
    LinearMap.ker U.subtype.dualMap = U.dualAnnihilator := by
  ext φ
  constructor
  · intro hφ
    rw [Submodule.mem_dualAnnihilator]
    intro u hu
    have h0 : U.subtype.dualMap φ = 0 := LinearMap.mem_ker.mp hφ
    have hval := congr_arg (fun ψ => ψ ⟨u, hu⟩) h0
    simpa [LinearMap.dualMap_apply, Submodule.subtype_apply] using hval
  · intro hφ
    rw [LinearMap.mem_ker]
    ext ⟨u, hu⟩
    have h := (Submodule.mem_dualAnnihilator φ).mp hφ u hu
    simpa [LinearMap.dualMap_apply, Submodule.subtype_apply] using h

/--
Proposition 1(b): For a finite-dimensional vector space `V` over `F` and any subspace `U`,
the dual inclusion map `U.subtype.dualMap : V' →ₗ[F] U'` is surjective (`range = ⊤`).
-/
theorem range_subtype_dualMap_eq_top
    [FiniteDimensional F V] (U : Submodule F V) :
    LinearMap.range U.subtype.dualMap = ⊤ := by
  rw [eq_top_iff]
  intro ψ _
  obtain ⟨φ, hφ⟩ := ψ.exists_extend
  refine ⟨φ, ?_⟩
  ext u
  have h := congr_arg (fun f => f u) hφ
  simpa [LinearMap.dualMap_apply, LinearMap.comp_apply, Submodule.subtype_apply] using h

/--
Induced linear map `ĩ' : (V' ⧸ U⁰) →ₗ[F] U'` defined by `ĩ'(φ + U⁰) = φ ∘ i`.
-/
noncomputable def inducedSubtypeDualMap (U : Submodule F V) :
    (Module.Dual F V ⧸ U.dualAnnihilator) →ₗ[F] Module.Dual F U :=
  U.dualAnnihilator.liftQ U.subtype.dualMap (by
    rw [ker_subtype_dualMap_eq_dualAnnihilator])

/--
Proposition 1(c): For a finite-dimensional vector space `V` over `F` and any subspace `U`,
the induced map `ĩ' : (V' ⧸ U⁰) →ₗ[F] U'` is bijective (a linear isomorphism).
-/
theorem induced_subtype_dualMap_bijective
    [FiniteDimensional F V] (U : Submodule F V) :
    Function.Bijective (inducedSubtypeDualMap U) := by
  constructor
  · rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot' U.dualAnnihilator U.subtype.dualMap
      (ker_subtype_dualMap_eq_dualAnnihilator U)
  · rw [← LinearMap.range_eq_top]
    have hrange : LinearMap.range (inducedSubtypeDualMap U) =
        LinearMap.range U.subtype.dualMap :=
      Submodule.range_liftQ U.dualAnnihilator U.subtype.dualMap _
    rw [hrange]
    exact range_subtype_dualMap_eq_top U

end Proposition1

section Proposition2

/--
Proposition 2(a): For an arbitrary vector space `V` over `F` and any subspace `U`,
the dual quotient map `U.mkQ.dualMap : (V ⧸ U)' →ₗ[F] V'` has trivial kernel and is injective.
-/
theorem ker_mkQ_dualMap_eq_bot (U : Submodule F V) :
    LinearMap.ker U.mkQ.dualMap = ⊥ := by
  ext ψ
  constructor
  · intro hψ
    rw [Submodule.mem_bot]
    ext x
    have h0 : U.mkQ.dualMap ψ = 0 := LinearMap.mem_ker.mp hψ
    have hval := congr_arg (fun φ => φ x) h0
    simpa [LinearMap.dualMap_apply] using hval
  · intro hψ
    rw [Submodule.mem_bot] at hψ
    rw [hψ, LinearMap.mem_ker, map_zero]

theorem mkQ_dualMap_injective (U : Submodule F V) :
    Function.Injective U.mkQ.dualMap :=
  LinearMap.ker_eq_bot.mp (ker_mkQ_dualMap_eq_bot U)

/--
Proposition 2(b): For an arbitrary vector space `V` over `F` and any subspace `U`,
the range of the dual quotient map `U.mkQ.dualMap : (V ⧸ U)' →ₗ[F] V'` equals `U.dualAnnihilator`.
-/
theorem range_mkQ_dualMap_eq_dualAnnihilator (U : Submodule F V) :
    LinearMap.range U.mkQ.dualMap = U.dualAnnihilator := by
  ext φ
  constructor
  · rintro ⟨ψ, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro u hu
    have hq : U.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hu
    simp [LinearMap.dualMap_apply, hq]
  · intro hφ
    have hker : U ≤ LinearMap.ker φ := by
      intro u hu
      exact (Submodule.mem_dualAnnihilator φ).mp hφ u hu
    refine ⟨U.liftQ φ hker, ?_⟩
    ext v
    simp [LinearMap.dualMap_apply]

/--
Codomain-restricted dual quotient map `π̂' : (V ⧸ U)' →ₗ[F] U⁰`.
-/
def restrictedMkQDualMap (U : Submodule F V) :
    Module.Dual F (V ⧸ U) →ₗ[F] U.dualAnnihilator :=
  LinearMap.codRestrict U.dualAnnihilator U.mkQ.dualMap (by
    intro ψ
    rw [← range_mkQ_dualMap_eq_dualAnnihilator U]
    exact ⟨ψ, rfl⟩)

/--
Proposition 2(c): For an arbitrary vector space `V` over `F` and any subspace `U`,
the codomain-restricted map `π̂' : (V ⧸ U)' →ₗ[F] U⁰` is bijective (a linear isomorphism).
-/
theorem restricted_mkQ_dualMap_bijective (U : Submodule F V) :
    Function.Bijective (restrictedMkQDualMap U) := by
  constructor
  · intro ψ₁ ψ₂ h
    apply mkQ_dualMap_injective U
    exact congr_arg Subtype.val h
  · rintro ⟨φ, hφ⟩
    rw [← range_mkQ_dualMap_eq_dualAnnihilator U] at hφ
    obtain ⟨ψ, rfl⟩ := hφ
    exact ⟨ψ, rfl⟩

end Proposition2

section Witness

/--
Non-degenerate witness satisfying the hypotheses of Propositions 1 and 2 simultaneously on
`V = Fin 3 → ℚ` with `U = {x | x 2 = 0}`: `U ≠ ⊥`, `U ≠ ⊤`, `ĩ'` is bijective, and `π̂'` is
bijective.
-/
theorem natural_iso_subspace_quotient_duals_witness :
    ∃ U : Submodule ℚ (Fin 3 → ℚ),
      U ≠ ⊥ ∧
      U ≠ ⊤ ∧
      Function.Bijective (inducedSubtypeDualMap U) ∧
      Function.Bijective (restrictedMkQDualMap U) := by
  let φ₃ : (Fin 3 → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun x => x 2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let U : Submodule ℚ (Fin 3 → ℚ) := LinearMap.ker φ₃
  have hU_ne_bot : U ≠ ⊥ := by
    intro hbot
    have hmem : (![1, 0, 0] : Fin 3 → ℚ) ∈ U := by
      simp [U, φ₃]
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 := congr_fun hmem 0
    norm_num at h0
  have hU_ne_top : U ≠ ⊤ := by
    intro htop
    have hmem : (![0, 0, 1] : Fin 3 → ℚ) ∈ U := by
      rw [htop]
      trivial
    simp [U, φ₃] at hmem
  exact ⟨U, hU_ne_bot, hU_ne_top,
    induced_subtype_dualMap_bijective U,
    restricted_mkQ_dualMap_bijective U⟩

end Witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6
