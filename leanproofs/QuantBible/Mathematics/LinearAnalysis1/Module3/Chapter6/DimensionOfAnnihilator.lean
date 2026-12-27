-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 6
# Target: Dimension of the Annihilator
# Markdown Proof: [[Proof of Dimension of the Annihilator]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 3F
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The Markdown states the result over `𝔽 ∈ {ℝ, ℂ}`; the formalization generalizes
  to an arbitrary `[Field 𝔽]` without extra hypotheses. Additional Lean-only technical
  typeclasses: `[AddCommGroup V]`, `[Module 𝔽 V]`, `[FiniteDimensional 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

variable {𝔽 : Type*} [Field 𝔽]
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

-- Zone 3: Private Helper Lemmas (Mirroring the Inclusion-Map Proof)
/--
Step 3 of the proof: for the inclusion map `i = U.subtype : U →ₗ[𝔽] V`,
the kernel of its dual map `i.dualMap` equals the annihilator `U.dualAnnihilator`.
-/
private lemma ker_subtype_dualMap_eq_dualAnnihilator (U : Submodule 𝔽 V) :
    LinearMap.ker U.subtype.dualMap = U.dualAnnihilator := by
  ext φ
  constructor
  · intro hφ
    rw [LinearMap.mem_ker] at hφ
    rw [Submodule.mem_dualAnnihilator]
    intro u hu
    have h_eval := LinearMap.congr_fun hφ ⟨u, hu⟩
    simpa [LinearMap.dualMap_apply] using h_eval
  · intro hφ
    rw [LinearMap.mem_ker]
    ext ⟨u, hu⟩
    have h_eval := (Submodule.mem_dualAnnihilator _).mp hφ u hu
    simpa [LinearMap.dualMap_apply] using h_eval

/--
The range of the dual of the inclusion map `U.subtype.dualMap` is the entire
dual space `Module.Dual 𝔽 U` (surjectivity via extension of linear functionals).
-/
private lemma range_subtype_dualMap_eq_top (U : Submodule 𝔽 V) :
    LinearMap.range U.subtype.dualMap = ⊤ := by
  rw [eq_top_iff]
  intro ψ _
  obtain ⟨φ, hφ⟩ := ψ.exists_extend
  refine ⟨φ, ?_⟩
  ext ⟨u, hu⟩
  have h_eval := LinearMap.congr_fun hφ ⟨u, hu⟩
  simpa [LinearMap.dualMap_apply] using h_eval

-- Zone 4: Primary Target Theorems
/--
For a subspace `U` of a finite-dimensional vector space `V` over a field `𝔽`,
`dim U + dim U⁰ = dim V`. Proved via the dual of the inclusion map `i = U.subtype`
and the Fundamental Theorem of Linear Maps (rank-nullity).
-/
theorem finrank_add_finrank_dualAnnihilator [FiniteDimensional 𝔽 V] (U : Submodule 𝔽 V) :
    Module.finrank 𝔽 U + Module.finrank 𝔽 U.dualAnnihilator = Module.finrank 𝔽 V := by
  have h_rn := LinearMap.finrank_range_add_finrank_ker U.subtype.dualMap
  rw [range_subtype_dualMap_eq_top U, finrank_top,
    ker_subtype_dualMap_eq_dualAnnihilator U,
    Subspace.dual_finrank_eq, Subspace.dual_finrank_eq] at h_rn
  exact h_rn

/--
Dimension formula for the annihilator: for a subspace `U` of a finite-dimensional
vector space `V` over a field `𝔽`, `dim U⁰ = dim V - dim U`.
-/
theorem finrank_dualAnnihilator_eq_sub [FiniteDimensional 𝔽 V] (U : Submodule 𝔽 V) :
    Module.finrank 𝔽 U.dualAnnihilator = Module.finrank 𝔽 V - Module.finrank 𝔽 U := by
  have h_sum := finrank_add_finrank_dualAnnihilator U
  omega

-- Zone 5: Boundary Cases
/--
Boundary case `U = {0}` (`⊥`): `{0}⁰ = V'` and `dim {0}⁰ = dim V = dim V - 0`.
-/
theorem finrank_dualAnnihilator_bot :
    (⊥ : Submodule 𝔽 V).dualAnnihilator = ⊤ ∧
      Module.finrank 𝔽 (⊥ : Submodule 𝔽 V).dualAnnihilator = Module.finrank 𝔽 V := by
  have h_eq : (⊥ : Submodule 𝔽 V).dualAnnihilator = ⊤ := by
    ext φ
    simp
  refine ⟨h_eq, ?_⟩
  rw [h_eq, finrank_top, Subspace.dual_finrank_eq]

/--
Boundary case `U = V` (`⊤`): `V⁰ = {0}` and `dim V⁰ = 0 = dim V - dim V`.
-/
theorem finrank_dualAnnihilator_top :
    (⊤ : Submodule 𝔽 V).dualAnnihilator = ⊥ ∧
      Module.finrank 𝔽 (⊤ : Submodule 𝔽 V).dualAnnihilator = 0 := by
  have h_eq : (⊤ : Submodule 𝔽 V).dualAnnihilator = ⊥ := by
    ext φ
    simp [LinearMap.ext_iff]
  refine ⟨h_eq, ?_⟩
  rw [h_eq, finrank_bot]

-- Zone 6: Non-Degenerate Witness
/--
Explicit non-degenerate witness on `V = 𝔽³` with `U = span {(1, 0, 0), (0, 1, 0)}`:
`dim V = 3`, `dim U = 2`, `dim U⁰ = 1 = 3 - 2`, and `φ₃(x) = x 2` lies in `U⁰`.
-/
theorem dimension_of_annihilator_witness_fin3 :
    let U : Submodule 𝔽 (Fin 3 → 𝔽) := Submodule.span 𝔽 {![1, 0, 0], ![0, 1, 0]}
    let φ₃ : (Fin 3 → 𝔽) →ₗ[𝔽] 𝔽 := LinearMap.proj 2
    Module.finrank 𝔽 (Fin 3 → 𝔽) = 3 ∧
      Module.finrank 𝔽 U = 2 ∧
      Module.finrank 𝔽 U.dualAnnihilator = 1 ∧
      φ₃ ∈ U.dualAnnihilator := by
  intro U φ₃
  have hV : Module.finrank 𝔽 (Fin 3 → 𝔽) = 3 := by
    simp
  have hφ₃ : φ₃ ∈ U.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · intro x hx
      rcases hx with rfl | rfl <;> rfl
    · simp
    · intro x y _ _ hx hy
      simp [hx, hy]
    · intro a x _ hx
      simp [hx]
  have hU_eq : U = LinearMap.ker φ₃ := by
    ext x
    constructor
    · intro hx
      rw [LinearMap.mem_ker]
      exact (Submodule.mem_dualAnnihilator _).mp hφ₃ x hx
    · intro hx
      rw [LinearMap.mem_ker] at hx
      have hx2 : x 2 = 0 := hx
      have hdecomp : x = x 0 • (![1, 0, 0] : Fin 3 → 𝔽) +
          x 1 • (![0, 1, 0] : Fin 3 → 𝔽) := by
        funext i
        fin_cases i <;> simp [hx2]
      rw [hdecomp]
      exact U.add_mem
        (U.smul_mem (x 0) (Submodule.subset_span (by simp)))
        (U.smul_mem (x 1) (Submodule.subset_span (by simp)))
  have h_range : LinearMap.range φ₃ = ⊤ := by
    rw [eq_top_iff]
    intro c _
    exact ⟨![0, 0, c], by simp [φ₃]⟩
  have hU : Module.finrank 𝔽 U = 2 := by
    have h_rn := LinearMap.finrank_range_add_finrank_ker φ₃
    rw [h_range, finrank_top, Module.finrank_self, ← hU_eq, hV] at h_rn
    omega
  have h_ann : Module.finrank 𝔽 U.dualAnnihilator = 1 := by
    have h_sub := finrank_dualAnnihilator_eq_sub U
    omega
  exact ⟨hV, hU, h_ann, hφ₃⟩

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6
