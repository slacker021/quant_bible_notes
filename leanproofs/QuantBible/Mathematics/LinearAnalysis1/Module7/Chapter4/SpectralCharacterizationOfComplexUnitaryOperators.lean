import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.TheComplexSpectralTheorem

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7, Chapter 4 — Isometries, Unitary Operators, and Matrix Factorization
# Target: Theorem: Spectral Characterization of Complex Unitary Operators
# Markdown Proof: [[Proof of Spectral Characterization of Complex Unitary Operators]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 7.53
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[NormedAddCommGroup V]`,
  `[InnerProductSpace ℂ V]`, and `[FiniteDimensional ℂ V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4

open QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2

-- Zone 5: Primary Target Theorem
/--
Characterizes unitary operators on a finite-dimensional complex inner product space:
a linear operator `S` is unitary (`S* ∘ S = I` and `S ∘ S* = I`) if and only if there
exists an orthonormal basis of `V` consisting of eigenvectors of `S` whose eigenvalues
all have modulus `1`.
-/
theorem spectral_characterization_of_complex_unitary_operators
    {V : Type*}
    [NormedAddCommGroup V]
    [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]
    (S : V →ₗ[ℂ] V) :
    (LinearMap.adjoint S ∘ₗ S = LinearMap.id ∧ S ∘ₗ LinearMap.adjoint S = LinearMap.id) ↔
      ∃ (e : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V)
        (lam : Fin (Module.finrank ℂ V) → ℂ),
        (∀ i, S (e i) = lam i • e i) ∧ (∀ i, ‖lam i‖ = 1) := by
  constructor
  · -- (a) => (b): Unitary implies orthonormal eigenbasis with unit-modulus eigenvalues.
    rintro ⟨h_left, h_right⟩
    have h_norm : LinearMap.adjoint S ∘ₗ S = S ∘ₗ LinearMap.adjoint S := by
      rw [h_left, h_right]
    have h_spec := complex_spectral_theorem S
    obtain ⟨e, h_eig_ex⟩ := (h_spec.1.trans h_spec.2).mp h_norm
    choose lam h_eig using h_eig_ex
    refine ⟨e, lam, h_eig, ?_⟩
    intro i
    have h_norm_e : ‖e i‖ = 1 := e.orthonormal.1 i
    have h_inner_eq : inner ℂ (S (e i)) (S (e i)) = inner ℂ (e i) (e i) := by
      calc
        inner ℂ (S (e i)) (S (e i)) = inner ℂ (e i) (LinearMap.adjoint S (S (e i))) := by
          rw [LinearMap.adjoint_inner_right]
        _ = inner ℂ (e i) ((LinearMap.adjoint S ∘ₗ S) (e i)) := rfl
        _ = inner ℂ (e i) (e i) := by rw [h_left, LinearMap.id_apply]
    have h_norm_sq : ‖lam i‖ ^ 2 = 1 := by
      have h_s : ‖S (e i)‖ = ‖e i‖ := by
        have h1 : (‖S (e i)‖ : ℂ) ^ 2 = (‖e i‖ : ℂ) ^ 2 := by
          simpa [inner_self_eq_norm_sq_to_K] using h_inner_eq
        have h2 : ‖S (e i)‖ ^ 2 = ‖e i‖ ^ 2 := by exact_mod_cast h1
        nlinarith [norm_nonneg (S (e i)), norm_nonneg (e i)]
      rw [h_eig i, norm_smul, h_norm_e, mul_one] at h_s
      nlinarith [h_s]
    nlinarith [norm_nonneg (lam i), h_norm_sq]
  · -- (b) => (a): Orthonormal eigenbasis with unit-modulus eigenvalues implies unitary.
    rintro ⟨e, lam, h_eig, h_unit⟩
    have h_adj : ∀ i, LinearMap.adjoint S (e i) = star (lam i) • e i := by
      intro i
      apply e.repr.injective
      ext j
      rw [e.repr_apply_apply, e.repr_apply_apply]
      calc
        inner ℂ (e j) (LinearMap.adjoint S (e i)) = inner ℂ (S (e j)) (e i) := by
          rw [LinearMap.adjoint_inner_right]
        _ = inner ℂ (lam j • e j) (e i) := by rw [h_eig j]
        _ = star (lam j) * inner ℂ (e j) (e i) := by rw [inner_smul_left]; rfl
        _ = star (lam i) * inner ℂ (e j) (e i) := by
          by_cases hij : j = i
          · subst hij; rfl
          · rw [e.orthonormal.2 hij, mul_zero, mul_zero]
        _ = inner ℂ (e j) (star (lam i) • e i) := by rw [inner_smul_right]
    have h_mul_unit : ∀ i, star (lam i) * lam i = 1 := by
      intro i
      have h_sq : ‖lam i‖ ^ 2 = 1 := by rw [h_unit i]; norm_num
      have h_c : star (lam i) * lam i = (‖lam i‖ : ℂ) ^ 2 := by
        rw [Complex.star_def, Complex.conj_mul']
      rw [h_c]
      exact_mod_cast h_sq
    constructor
    · apply e.toBasis.ext
      intro i
      change LinearMap.adjoint S (S (e i)) = e i
      rw [h_eig i, map_smul, h_adj i, smul_smul, mul_comm, h_mul_unit i, one_smul]
    · apply e.toBasis.ext
      intro i
      change S (LinearMap.adjoint S (e i)) = e i
      rw [h_adj i, map_smul, h_eig i, smul_smul, h_mul_unit i, one_smul]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the unitary operator hypotheses of
`spectral_characterization_of_complex_unitary_operators` are satisfied by a
non-identity unitary operator on a nontrivial complex inner product space
(`ℂ²`, scaling the first coordinate by `i` and the second by `-i`).
-/
lemma spectral_characterization_of_complex_unitary_operators_witness :
    ∃ (S : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      (LinearMap.adjoint S ∘ₗ S = LinearMap.id ∧ S ∘ₗ LinearMap.adjoint S = LinearMap.id) ∧
      S ≠ LinearMap.id := by
  let e : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℂ
  let d : Fin 2 → ℂ := ![Complex.I, -Complex.I]
  let S : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    e.toBasis.constr ℂ (fun i => d i • e i)
  have h_eig : ∀ i, S (e i) = d i • e i := by
    intro i
    exact e.toBasis.constr_basis ℂ (fun j => d j • e j) i
  have h_adj : ∀ i, LinearMap.adjoint S (e i) = star (d i) • e i := by
    intro i
    apply e.repr.injective
    ext j
    rw [e.repr_apply_apply, e.repr_apply_apply]
    calc
      inner ℂ (e j) (LinearMap.adjoint S (e i)) = inner ℂ (S (e j)) (e i) := by
        rw [LinearMap.adjoint_inner_right]
      _ = inner ℂ (d j • e j) (e i) := by rw [h_eig j]
      _ = star (d j) * inner ℂ (e j) (e i) := by rw [inner_smul_left]; rfl
      _ = star (d i) * inner ℂ (e j) (e i) := by
        by_cases hij : j = i
        · subst hij; rfl
        · rw [e.orthonormal.2 hij, mul_zero, mul_zero]
      _ = inner ℂ (e j) (star (d i) • e i) := by rw [inner_smul_right]
  have h_mul : ∀ i, star (d i) * d i = 1 := by
    intro i
    fin_cases i <;> simp [d]
  refine ⟨S, ⟨?_, ?_⟩, ?_⟩
  · apply e.toBasis.ext
    intro i
    change LinearMap.adjoint S (S (e i)) = e i
    rw [h_eig i, map_smul, h_adj i, smul_smul, mul_comm, h_mul i, one_smul]
  · apply e.toBasis.ext
    intro i
    change S (LinearMap.adjoint S (e i)) = e i
    rw [h_adj i, map_smul, h_eig i, smul_smul, h_mul i, one_smul]
  · intro h_id
    have h0 := congr_arg (fun f => f (e 0)) h_id
    simp only [h_eig 0, LinearMap.id_apply] at h0
    have h_ne : d 0 • e 0 ≠ e 0 := by
      intro heq
      have h_sub : (d 0 - 1) • e 0 = 0 := by rw [sub_smul, one_smul, heq, sub_self]
      rcases smul_eq_zero.mp h_sub with h1 | h2
      · have hI : Complex.I = 1 := sub_eq_zero.mp h1
        have := congr_arg Complex.im hI
        norm_num at this
      · have := e.orthonormal.1 0
        rw [h2, norm_zero] at this
        norm_num at this
    exact h_ne h0

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.spectral_characterization_of_complex_unitary_operators' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectral_characterization_of_complex_unitary_operators

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.spectral_characterization_of_complex_unitary_operators_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectral_characterization_of_complex_unitary_operators_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4
