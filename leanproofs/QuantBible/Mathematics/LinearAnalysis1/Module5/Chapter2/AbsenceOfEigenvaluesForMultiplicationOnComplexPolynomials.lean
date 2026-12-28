-- Zone 1: Targeted Imports
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Basic.Complex.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 5 - Eigenvalues and Eigenvectors, Chapter 2 (The Minimal Polynomial)
# Target: Proposition: Absence of Eigenvalues for Multiplication on Complex Polynomials
# Markdown Proof: [[Proof of Absence of Eigenvalues for Multiplication on Complex Polynomials]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 5
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The space of complex polynomials `𝒫(ℂ)` is represented by `Polynomial ℂ`, and the
  operator `(Tp)(z) = z p(z)` is formalized as `mulX : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ`
  sending `p ↦ Polynomial.X * p`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter2

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
section MultiplicationOperator

/--
The linear operator `T : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ` defined by
`(T p)(z) = z * p(z)`, i.e. left multiplication by the indeterminate `Polynomial.X`.

**Reference:** Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 5,
DOI: `10.1007/978-3-031-41026-0`.
-/
noncomputable def mulX : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ where
  toFun p := Polynomial.X * p
  map_add' p q := mul_add Polynomial.X p q
  map_smul' c p := by
    simp [mul_smul_comm]

/--
Pointwise definition bridge for `mulX`.
-/
lemma mulX_apply (p : Polynomial ℂ) : mulX p = Polynomial.X * p := rfl

end MultiplicationOperator

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
section AbsenceOfEigenvalues

/--
No complex scalar `lam : ℂ` is an eigenvalue of `mulX`: for every nonzero polynomial
`p ∈ Polynomial ℂ`, `mulX p ≠ lam • p`.
-/
theorem mulX_no_eigenvalue
    (lam : ℂ)
    (p : Polynomial ℂ)
    (hp : p ≠ 0) :
    mulX p ≠ lam • p := by
  intro h_eig
  rw [mulX_apply] at h_eig
  have h_xp_ne : Polynomial.X * p ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hp
  have h_deg_xp : (Polynomial.X * p).natDegree = p.natDegree + 1 := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hp, Polynomial.natDegree_X, add_comm]
  by_cases h_lam : lam = 0
  · rw [h_lam, zero_smul] at h_eig
    exact h_xp_ne h_eig
  · have h_deg_smul : (lam • p).natDegree = p.natDegree := by
      rw [Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul h_lam]
    have h_eq_deg : p.natDegree + 1 = p.natDegree := by
      rw [← h_deg_xp, h_eig, h_deg_smul]
    omega

/--
Equivalent negated-existential form: the spectrum (set of eigenvalues) of `mulX` is empty.
-/
theorem mulX_spectrum_empty :
    ¬ ∃ lam : ℂ, ∃ p : Polynomial ℂ, p ≠ 0 ∧ mulX p = lam • p := by
  rintro ⟨lam, p, hp, h_eig⟩
  exact mulX_no_eigenvalue lam p hp h_eig

end AbsenceOfEigenvalues

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Explicit non-degenerate witness `p₀ = 1 ∈ Polynomial ℂ`, showing `p₀ ≠ 0` and
`mulX p₀ ≠ lam • p₀` for every `lam : ℂ`.
-/
lemma mulX_witness :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ ∀ lam : ℂ, mulX p ≠ lam • p := by
  refine ⟨1, one_ne_zero, ?_⟩
  intro lam
  exact mulX_no_eigenvalue lam 1 one_ne_zero

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.mulX_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mulX_apply

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.mulX_no_eigenvalue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mulX_no_eigenvalue

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.mulX_spectrum_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mulX_spectrum_empty

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.mulX_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mulX_witness

end QuantBible.LinearAnalysis1.Module5.Chapter2
