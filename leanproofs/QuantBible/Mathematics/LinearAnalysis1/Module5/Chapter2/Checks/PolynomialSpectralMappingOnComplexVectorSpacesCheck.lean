import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.PolynomialSpectralMappingOnComplexVectorSpaces

/-!
# Audit File for: PolynomialSpectralMappingOnComplexVectorSpaces
# Markdown Proof: [[Proof of Polynomial Spectral Mapping on Complex Vector Spaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the disjunction `FiniteDimensional ℂ V ∨ 1 ≤ p.natDegree`.
-- On the infinite-dimensional space `V = Polynomial ℂ`, taking `T` to be multiplication by `X`
-- (which has no eigenvalues) and `p = 0` (constant polynomial) yields `0 ∈ σ(p(T))` while
-- `p(σ(T)) = ∅`.
/--
Demonstrates that dropping the hypothesis `FiniteDimensional ℂ V ∨ 1 ≤ p.natDegree`
breaks `polynomial_spectral_mapping_complex`: on `V = Polynomial ℂ`, left multiplication by `X`
has empty spectrum while `p = 0` gives `p(T) = 0`, which has eigenvalue `0`.
-/
lemma polynomial_spectral_mapping_complex_sensitivity_counterexample :
    ∃ (T : Module.End ℂ (Polynomial ℂ)) (p : Polynomial ℂ),
      {α : ℂ | Module.End.HasEigenvalue (Polynomial.aeval T p) α} ≠
      (fun μ : ℂ => Polynomial.eval μ p) '' {μ : ℂ | Module.End.HasEigenvalue T μ} := by
  let T : Module.End ℂ (Polynomial ℂ) := LinearMap.mulLeft ℂ Polynomial.X
  refine ⟨T, 0, ?_⟩
  intro h_eq
  have h0_mem : (0 : ℂ) ∈
      {α : ℂ | Module.End.HasEigenvalue (Polynomial.aeval T (0 : Polynomial ℂ)) α} := by
    rw [Set.mem_ofPred_eq, Module.End.hasEigenvalue_iff]
    have h1_mem : (1 : Polynomial ℂ) ∈
        Module.End.eigenspace (Polynomial.aeval T (0 : Polynomial ℂ)) 0 := by
      rw [Module.End.mem_eigenspace_iff]
      simp
    exact fun hbot => one_ne_zero (by rw [hbot] at h1_mem; exact h1_mem)
  rw [h_eq] at h0_mem
  obtain ⟨μ, hμ_eig, _⟩ := h0_mem
  rw [Set.mem_ofPred_eq, Module.End.hasEigenvalue_iff] at hμ_eig
  apply hμ_eig
  ext f
  simp only [Submodule.mem_bot, Module.End.mem_eigenspace_iff]
  constructor
  · intro hf
    have h_mul : Polynomial.X * f = Polynomial.C μ * f := by
      simpa [T, Polynomial.smul_eq_C_mul] using hf
    have h_sub : (Polynomial.X - Polynomial.C μ) * f = 0 := by
      rw [sub_mul, h_mul, sub_self]
    exact (mul_eq_zero.mp h_sub).resolve_left (Polynomial.X_sub_C_ne_zero μ)
  · intro hf
    rw [hf, map_zero, smul_zero]

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (p : Polynomial ℂ)
    (h : FiniteDimensional ℂ V ∨ 1 ≤ p.natDegree) : True := by
  have _ := (T, p)
  have _ := h
  fail_if_success
    (have _ : {α : ℂ | Module.End.HasEigenvalue (Polynomial.aeval T p) α} ≠
      (fun μ : ℂ => Polynomial.eval μ p) '' {μ : ℂ | Module.End.HasEigenvalue T μ} := by aesop)
  fail_if_success
    (have _ : {α : ℂ | Module.End.HasEigenvalue (Polynomial.aeval T p) α} ≠
      (fun μ : ℂ => Polynomial.eval μ p) '' {μ : ℂ | Module.End.HasEigenvalue T μ} := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.Checks.polynomial_spectral_mapping_complex_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polynomial_spectral_mapping_complex_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module5.Chapter2.Checks
