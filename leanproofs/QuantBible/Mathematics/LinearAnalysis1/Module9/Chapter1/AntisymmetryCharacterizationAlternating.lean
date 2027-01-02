-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 1 - Alternating Multilinear Forms
# Target: Proposition: Antisymmetry Characterization of Alternating Bilinear Forms
# Markdown Proof: [[Proof of Antisymmetry Characterization of Alternating Bilinear Forms]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `F` with `(2 : F) ≠ 0` generalizes `ℝ` and `ℂ` (both have characteristic ≠ 2).
  Finite-dimensionality of `V` is not needed for either direction of the equivalence.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Over a field `F` of characteristic different from `2` (`(2 : F) ≠ 0`), a bilinear form
`α : V →ₗ[F] V →ₗ[F] F` is alternating (`∀ v, α v v = 0`) if and only if it is
antisymmetric (`∀ u w, α u w = -α w u`).
-/
theorem antisymmetry_characterization_alternating
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (h_char : (2 : F) ≠ 0)
    (α : V →ₗ[F] V →ₗ[F] F) :
    (∀ v : V, α v v = 0) ↔ (∀ u w : V, α u w = -α w u) := by
  constructor
  · -- Alternating implies antisymmetry
    intro h_alt u w
    -- Milestone 1: Expand `α (u + w) (u + w) = 0` using bilinearity and alternating property.
    have h_sum_zero : α u w + α w u = 0 := by
      calc
        α u w + α w u
            = α u u + α u w + α w u + α w w := by
              rw [h_alt u, h_alt w]
              ring
        _ = (α u u + α u w) + (α w u + α w w) := by ring
        _ = α u (u + w) + α w (u + w) := by
              rw [map_add (α u) u w, map_add (α w) u w]
        _ = α (u + w) (u + w) := by
              rw [map_add α u w, LinearMap.add_apply]
        _ = 0 := h_alt (u + w)
    -- Milestone 2: Add `-α w u` to both sides to isolate `α u w`.
    exact eq_neg_of_add_eq_zero_left h_sum_zero
  · -- Antisymmetry implies alternating
    intro h_anti v
    -- Milestone 1: Specialize antisymmetry to `u = w = v` to obtain `2 * α v v = 0`.
    have h_vv : α v v = -α v v := h_anti v v
    have h_two_zero : (2 : F) * α v v = 0 := by
      calc
        (2 : F) * α v v
            = α v v + α v v := two_mul (α v v)
        _ = (-α v v) + α v v := by nth_rw 1 [h_vv]
        _ = 0 := neg_add_cancel (α v v)
    -- Milestone 2: Multiply both sides by `2⁻¹` using `h_char : (2 : F) ≠ 0`.
    have h_inv : (2 : F)⁻¹ * ((2 : F) * α v v) = (2 : F)⁻¹ * 0 := by
      rw [h_two_zero]
    rw [← mul_assoc, inv_mul_cancel₀ h_char, one_mul, mul_zero] at h_inv
    exact h_inv

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `antisymmetry_characterization_alternating` are jointly
satisfiable by a nontrivial alternating bilinear form on `ℝ × ℝ`:
`α₀(u, w) = u.1 * w.2 - u.2 * w.1`, satisfying `α₀ (1, 0) (0, 1) = 1 ≠ 0`.
-/
lemma antisymmetry_characterization_alternating_witness :
    ∃ (α : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ),
      (2 : ℝ) ≠ 0 ∧
      (∀ v : ℝ × ℝ, α v v = 0) ∧
      (∀ u w : ℝ × ℝ, α u w = -α w u) ∧
      α (1, 0) (0, 1) = 1 ∧
      (1 : ℝ) ≠ 0 := by
  let α₀ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := fun w => u.1 * w.2 - u.2 * w.1
          map_add' := fun w₁ w₂ => by
            simp only [Prod.fst_add, Prod.snd_add]
            ring
          map_smul' := fun c w => by
            simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
            ring }
      map_add' := fun u₁ u₂ => by
        ext w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, Prod.snd_add]
        ring
      map_smul' := fun c u => by
        ext w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
        ring }
  refine ⟨α₀, by norm_num, ?_, ?_, ?_, by norm_num⟩
  · intro v
    simp only [α₀, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  · intro u w
    simp only [α₀, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  · simp only [α₀, LinearMap.coe_mk, AddHom.coe_mk]
    norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.antisymmetry_characterization_alternating' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms antisymmetry_characterization_alternating

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.antisymmetry_characterization_alternating_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms antisymmetry_characterization_alternating_witness

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1
