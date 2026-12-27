-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Basic.Real.Basic

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 6 - Duality
# Target: Proposition 1, Proposition 2 & Proposition 3:
  Separation by Linear Functionals and Null-Space Proportionality
# Markdown Proof: [[Proof of Separation by Linear Functionals and Null-Space Proportionality]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Chapter 3F (Duality) (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized to any field `F` (which includes `ℝ` and `ℂ`).
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`,
  `[Module F V]`, and `[FiniteDimensional F V]` (in Propositions 1 and 2 only).
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

-- Zone 5: Primary Target Theorems
/--
**Proposition 1 (Existence of a Linear Functional Equal to 1 on a Nonzero Vector):**
If `V` is a finite-dimensional vector space over a field `F` and `v ∈ V` with `v ≠ 0`,
then there exists a linear functional `φ : Module.Dual F V` such that `φ v = 1`.
-/
theorem exists_dual_apply_eq_one
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {v : V} (hv : v ≠ 0) :
    ∃ φ : Module.Dual F V, φ v = 1 := by
  let L : F →ₗ[F] Submodule.span F {v} :=
    LinearMap.codRestrict (Submodule.span F {v}) (LinearMap.toSpanSingleton F V v)
      (fun c => by
        rw [LinearMap.toSpanSingleton_apply]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  have hL_bij : Function.Bijective L := by
    constructor
    · intro a b hab
      have h_val : a • v = b • v := by
        simpa [L, LinearMap.toSpanSingleton_apply] using congrArg Subtype.val hab
      exact smul_left_injective F hv h_val
    · rintro ⟨x, hx⟩
      rw [Submodule.mem_span_singleton] at hx
      obtain ⟨c, rfl⟩ := hx
      exact ⟨c, rfl⟩
  let e : (Submodule.span F {v}) ≃ₗ[F] F := (LinearEquiv.ofBijective L hL_bij).symm
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span F {v})
  let φ : Module.Dual F V :=
    e.toLinearMap.comp (Submodule.projectionOnto (Submodule.span F {v}) W hW)
  refine ⟨φ, ?_⟩
  have hv_mem : v ∈ Submodule.span F {v} := Submodule.subset_span rfl
  have h_proj : Submodule.projectionOnto (Submodule.span F {v}) W hW v = ⟨v, hv_mem⟩ :=
    Submodule.projectionOnto_apply_left hW ⟨v, hv_mem⟩
  have he_v : e ⟨v, hv_mem⟩ = 1 := by
    have hL1 : L 1 = ⟨v, hv_mem⟩ := by
      ext
      simp [L, LinearMap.toSpanSingleton_apply]
    change (LinearEquiv.ofBijective L hL_bij).symm ⟨v, hv_mem⟩ = 1
    rw [← hL1]
    exact (LinearEquiv.ofBijective L hL_bij).symm_apply_apply 1
  change e (Submodule.projectionOnto (Submodule.span F {v}) W hW v) = 1
  rw [h_proj, he_v]

/--
**Proposition 2 (Separation of a Proper Subspace by a Nonzero Linear Functional):**
If `V` is a finite-dimensional vector space over a field `F` and `U` is a proper subspace
of `V` (`U ≠ ⊤`), then there exists a nonzero linear functional `φ : Module.Dual F V`
such that `φ u = 0` for all `u ∈ U`.
-/
theorem exists_nonzero_dual_vanishing_on_subspace
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {U : Submodule F V} (hU : U ≠ ⊤) :
    ∃ φ : Module.Dual F V, φ ≠ 0 ∧ ∀ u ∈ U, φ u = 0 := by
  have h_exists : ∃ v : V, v ∉ U := by
    by_contra h_all
    push Not at h_all
    apply hU
    ext v
    simp [h_all v]
  obtain ⟨v, hv⟩ := h_exists
  have hqv_ne : U.mkQ v ≠ 0 := by
    intro h0
    apply hv
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
  obtain ⟨ψ, hψ⟩ := exists_dual_apply_eq_one (F := F) (V := V ⧸ U) hqv_ne
  refine ⟨ψ.comp U.mkQ, ?_, ?_⟩
  · intro h_zero
    have h_eval : (ψ.comp U.mkQ) v = 0 := by rw [h_zero]; rfl
    change ψ (U.mkQ v) = 0 at h_eval
    rw [hψ] at h_eval
    exact one_ne_zero h_eval
  · intro u hu
    change ψ (U.mkQ u) = 0
    have hqu : U.mkQ u = 0 := by
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rw [hqu, map_zero]

/--
**Proposition 3 (Null-Space Containment and Proportionality):**
For any vector space `V` over a field `F` (not necessarily finite-dimensional) and any
linear functionals `φ, β : Module.Dual F V`,
`LinearMap.ker φ ≤ LinearMap.ker β` if and only if there exists `c : F` such that `β = c • φ`.
-/
theorem ker_le_ker_iff_exists_smul
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (φ β : Module.Dual F V) :
    LinearMap.ker φ ≤ LinearMap.ker β ↔ ∃ c : F, β = c • φ := by
  constructor
  · intro h_le
    by_cases hφ : φ = 0
    · refine ⟨0, ?_⟩
      ext v
      have hv_ker : v ∈ LinearMap.ker φ := by
        simp [hφ]
      have hv_beta : v ∈ LinearMap.ker β := h_le hv_ker
      simp [LinearMap.mem_ker.mp hv_beta]
    · have h_exists : ∃ u : V, φ u ≠ 0 := by
        by_contra h_all
        push Not at h_all
        apply hφ
        ext u
        exact h_all u
      obtain ⟨u, hu⟩ := h_exists
      refine ⟨β u * (φ u)⁻¹, ?_⟩
      ext v
      let x : V := v - (φ v * (φ u)⁻¹) • u
      have hx_ker : x ∈ LinearMap.ker φ := by
        rw [LinearMap.mem_ker]
        simp only [x, map_sub, map_smul, smul_eq_mul]
        rw [mul_assoc, inv_mul_cancel₀ hu, mul_one, sub_self]
      have hx_beta : β x = 0 := LinearMap.mem_ker.mp (h_le hx_ker)
      simp only [x, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hx_beta
      simp only [LinearMap.smul_apply, smul_eq_mul]
      rw [hx_beta]
      ring
  · rintro ⟨c, rfl⟩ v hv
    rw [LinearMap.mem_ker] at hv ⊢
    simp [hv]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that `V = Fin 2 → ℝ` with `v = (1, 0)`, `U = ker φ`, `φ(x₁, x₂) = x₁`,
and `β(x₁, x₂) = 2x₁` is an explicit non-degenerate witness satisfying the hypotheses
of all three propositions simultaneously.
-/
lemma separation_and_proportionality_witness :
    let v : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    let φ : Module.Dual ℝ (Fin 2 → ℝ) := LinearMap.proj 0
    let β : Module.Dual ℝ (Fin 2 → ℝ) := (2 : ℝ) • φ
    let U : Submodule ℝ (Fin 2 → ℝ) := LinearMap.ker φ
    v ≠ 0 ∧
    U ≠ ⊤ ∧
    φ v = 1 ∧
    φ ≠ 0 ∧
    (∀ u ∈ U, φ u = 0) ∧
    LinearMap.ker φ = LinearMap.ker β ∧
    β = (2 : ℝ) • φ := by
  intro v φ β U
  have hv_ne : v ≠ 0 := by
    intro h
    have h0 : v 0 = 0 := by rw [h]; rfl
    simp [v] at h0
  have hφv : φ v = 1 := by
    simp [φ, v]
  have hφ_ne : φ ≠ 0 := by
    intro h
    have h0 : φ v = 0 := by rw [h]; rfl
    rw [hφv] at h0
    exact one_ne_zero h0
  have hU_ne : U ≠ ⊤ := by
    intro h
    have hv_mem : v ∈ U := by rw [h]; trivial
    have hv_zero : φ v = 0 := LinearMap.mem_ker.mp hv_mem
    rw [hφv] at hv_zero
    exact one_ne_zero hv_zero
  have h_ker_eq : LinearMap.ker φ = LinearMap.ker β := by
    apply le_antisymm
    · exact (ker_le_ker_iff_exists_smul φ β).mpr ⟨2, rfl⟩
    · intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      change (2 : ℝ) * φ x = 0 at hx
      exact (mul_eq_zero.mp hx).resolve_left (by norm_num)
  refine ⟨hv_ne, hU_ne, hφv, hφ_ne, ?_, h_ker_eq, rfl⟩
  intro u hu
  exact LinearMap.mem_ker.mp hu

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.exists_dual_apply_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_dual_apply_eq_one

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.exists_nonzero_dual_vanishing_on_subspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_nonzero_dual_vanishing_on_subspace

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.ker_le_ker_iff_exists_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ker_le_ker_iff_exists_smul

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.separation_and_proportionality_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms separation_and_proportionality_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6
