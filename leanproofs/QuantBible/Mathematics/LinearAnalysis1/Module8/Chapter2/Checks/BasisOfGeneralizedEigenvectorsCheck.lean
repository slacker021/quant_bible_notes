import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.BasisOfGeneralizedEigenvectors

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.BasisOfGeneralizedEigenvectors
# Markdown Proof: [[Proof of Existence of a Basis of Generalized Eigenvectors over C]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Replaces the algebraically closed base field ℂ with ℝ and exhibits the 90° rotation
-- R(x₀, x₁) = (-x₁, x₀) on ℝ², which has no nonzero real generalized eigenvectors.
/--
Demonstrates that algebraic closedness of the scalar field is essential: over `ℝ`,
the 90-degree rotation `R(x₀, x₁) = (-x₁, x₀)` on `ℝ²` admits no basis of generalized
eigenvectors because `R - μ • id` is injective for every `μ : ℝ`.
-/
lemma exists_basis_of_generalized_eigenvectors_over_reals_counterexample :
    ∃ (R : Module.End ℝ (Fin 2 → ℝ)),
      ¬ ∃ (b : Module.Basis (Fin (Module.finrank ℝ (Fin 2 → ℝ))) ℝ (Fin 2 → ℝ)),
        ∀ i, b i ≠ 0 ∧ ∃ (μ : ℝ) (k : ℕ), 1 ≤ k ∧ ((R - μ • (1 : Module.End ℝ (Fin 2 → ℝ))) ^ k) (b i) = 0 := by
  let R : Module.End ℝ (Fin 2 → ℝ) :=
    { toFun := fun x i => if i = 0 then -x 1 else x 0
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [add_comm]
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp }
  refine ⟨R, ?_⟩
  have h_inj : ∀ μ : ℝ, Function.Injective (R - μ • (1 : Module.End ℝ (Fin 2 → ℝ))) := by
    intro μ x y hxy
    have h0 := congrFun hxy 0
    have h1 := congrFun hxy 1
    simp [R] at h0 h1
    ext i
    fin_cases i
    · change x 0 = y 0
      have hsq : (μ ^ 2 + 1) * (x 0 - y 0) = 0 := by linear_combination h1 - μ * h0
      have hpos : μ ^ 2 + 1 ≠ 0 := by positivity
      linarith [(mul_eq_zero.mp hsq).resolve_left hpos]
    · change x 1 = y 1
      have hsq : (μ ^ 2 + 1) * (x 1 - y 1) = 0 := by linear_combination -h0 - μ * h1
      have hpos : μ ^ 2 + 1 ≠ 0 := by positivity
      linarith [(mul_eq_zero.mp hsq).resolve_left hpos]
  rintro ⟨b, hb⟩
  let i0 : Fin (Module.finrank ℝ (Fin 2 → ℝ)) :=
    ⟨0, by simp⟩
  obtain ⟨h_ne, μ, k, _, hk⟩ := hb i0
  have h_pow_inj : ∀ n : ℕ, Function.Injective ((R - μ • (1 : Module.End ℝ (Fin 2 → ℝ))) ^ n) := by
    intro n
    induction n with
    | zero => simpa using Function.injective_id
    | succ n ih =>
      rw [pow_succ]
      exact ih.comp (h_inj μ)
  have h_zero : b i0 = 0 := h_pow_inj k (by rw [hk, map_zero])
  exact h_ne h_zero

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (V : Type*)
    [AddCommGroup V]
    [Module ℂ V]
    [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) : True := by
  have _ := T
  fail_if_success
    (have _ : ¬ ∃ (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V),
        ∀ i, b i ≠ 0 ∧ ∃ (μ : ℂ) (k : ℕ), 1 ≤ k ∧
          ((T - μ • (1 : Module.End ℂ V)) ^ k) (b i) = 0 := by
      aesop)
  fail_if_success
    (have _ : ¬ ∃ (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V),
        ∀ i, b i ≠ 0 ∧ ∃ (μ : ℂ) (k : ℕ), 1 ≤ k ∧
          ((T - μ • (1 : Module.End ℂ V)) ^ k) (b i) = 0 := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.Checks.exists_basis_of_generalized_eigenvectors_over_reals_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_basis_of_generalized_eigenvectors_over_reals_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.Checks
