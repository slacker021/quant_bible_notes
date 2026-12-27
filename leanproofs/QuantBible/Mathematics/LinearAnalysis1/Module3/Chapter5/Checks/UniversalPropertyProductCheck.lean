import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.UniversalPropertyProduct

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.UniversalPropertyProduct
# Markdown Proof: [[Proof of Universal-Property Isomorphisms for Products of Vector Spaces]]
# Purpose: Kernel-checked non-triviality check and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.Checks

-- Audit 1: Kernel-Checked Non-Identity / Injectivity Verification on `ℝ²`
/--
Certifies that `universal_property_product_domain` distinguishes two distinct linear functionals
on `ℝ²` (the two coordinate projections `proj 0` and `proj 1`).
-/
lemma universal_property_product_domain_distinguishes_projections :
    let p₀ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (0 : Fin 2)
    let p₁ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (1 : Fin 2)
    p₀ ≠ p₁ ∧
      universal_property_product_domain p₀ ≠ universal_property_product_domain p₁ := by
  refine ⟨?_, ?_⟩
  · intro h_eq
    have h_val : (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2))
        (Pi.single (0 : Fin 2) (1 : ℝ)) =
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2))
        (Pi.single (0 : Fin 2) (1 : ℝ)) := by
      rw [h_eq]
    simp [Pi.single_eq_same] at h_val
  · intro h_eq
    have h_val : universal_property_product_domain
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)) 0 1 =
      universal_property_product_domain
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)) 0 1 := by
      rw [h_eq]
    simp [universal_property_product_domain_apply, Pi.single_eq_same] at h_val

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {m : ℕ}
    {V : Fin m → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module F (V k)]
    {W : Type*} [AddCommGroup W] [Module F W] : True := by
  fail_if_success
    (have _ : IsEmpty (((∀ k : Fin m, V k) →ₗ[F] W) ≃ₗ[F] (∀ k : Fin m, V k →ₗ[F] W)) := by aesop)
  fail_if_success
    (have _ : IsEmpty (((Fin m → F) →ₗ[F] W) ≃ₗ[F] (Fin m → W)) := by simp)
  trivial

-- Audit 3: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.Checks.universal_property_product_domain_distinguishes_projections' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms universal_property_product_domain_distinguishes_projections

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.Checks
