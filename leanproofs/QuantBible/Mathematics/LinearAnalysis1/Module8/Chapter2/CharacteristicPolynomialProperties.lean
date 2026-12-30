import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8 - Operators on Complex Vector Spaces, Chapter 2
# Target: Proposition 1–4: Degree, Monicity, Spectral Zero-Set, Upper-Triangular Form,
  and Similarity Invariance of the Characteristic Polynomial
# Markdown Proof: [[Proof of Degree, Monicity, and Spectral Zero-Set of the
  Characteristic Polynomial]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 8
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The characteristic polynomial is represented by Mathlib's canonical `LinearMap.charpoly`.
  Additional Lean-only technical typeclasses:
  `[AddCommGroup V]`, `[Module ℂ V]`, `[FiniteDimensional ℂ V]`.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module8.Chapter2

open Polynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

section Proposition1

/--
Proposition 1 (Monicity and Degree): For any linear operator `T` on a
finite-dimensional complex vector space `V`, its characteristic polynomial
`T.charpoly` is monic and has degree equal to `Module.finrank ℂ V`.
-/
theorem charpoly_monic_and_degree (T : Module.End ℂ V) :
    T.charpoly.Monic ∧ T.charpoly.natDegree = Module.finrank ℂ V := by
  have h_monic : T.charpoly.Monic := T.charpoly_monic
  have h_deg : T.charpoly.natDegree = Module.finrank ℂ V := T.charpoly_natDegree
  exact ⟨h_monic, h_deg⟩

end Proposition1

section Proposition2

/--
Proposition 2 (Spectral Zero-Set): A complex scalar `lam` is a root of the
characteristic polynomial `T.charpoly` if and only if `lam` is an eigenvalue of `T`.
-/
theorem charpoly_isRoot_iff_hasEigenvalue (T : Module.End ℂ V) (lam : ℂ) :
    T.charpoly.IsRoot lam ↔ T.HasEigenvalue lam := by
  let b := Module.Free.chooseBasis ℂ V
  have h_mat : T.charpoly = (LinearMap.toMatrix b b T).charpoly :=
    LinearMap.charpoly_def T
  rw [Polynomial.IsRoot.def, h_mat, Matrix.eval_charpoly]
  have h_det :
      (Matrix.scalar _ lam - LinearMap.toMatrix b b T).det =
        LinearMap.det (lam • (LinearMap.id : Module.End ℂ V) - T) := by
    rw [← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    simp [map_sub, map_smul, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [h_det, LinearMap.det_eq_zero_iff_ker_ne_bot]
  constructor
  · intro h_ker
    rw [Submodule.ne_bot_iff] at h_ker
    obtain ⟨v, hv_ker, hv_ne⟩ := h_ker
    have hv_eig : T v = lam • v := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, sub_eq_zero] at hv_ker
      exact hv_ker.symm
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨by
      rw [Module.End.mem_eigenspace_iff]; exact hv_eig, hv_ne⟩
  · intro h_eig
    obtain ⟨v, hv⟩ := h_eig.exists_hasEigenvector
    rw [Submodule.ne_bot_iff]
    refine ⟨v, ?_, hv.2⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero]
    exact hv.apply_eq_smul.symm

end Proposition2

section Proposition3

/--
Proposition 3 (Upper-Triangular Diagonal Formula): If a matrix `A` over `ℂ`
indexed by `Fin n` is upper triangular (`∀ i j, j < i → A i j = 0`), then its
characteristic polynomial equals the product `∏ k : Fin n, (X - C (A k k))`.
-/
theorem charpoly_of_upperTriangular
    {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ)
    (h_ut : ∀ i j : Fin n, j < i → A i j = 0) :
    A.charpoly = ∏ k : Fin n, (X - C (A k k)) := by
  have h_block : (Matrix.charmatrix A).BlockTriangular id := by
    intro i j hij
    have h_ne : i ≠ j := ne_of_gt hij
    simp [Matrix.charmatrix, h_ne, h_ut i j hij]
  calc
    A.charpoly = (Matrix.charmatrix A).det := rfl
    _ = ∏ k : Fin n, (Matrix.charmatrix A) k k :=
      Matrix.det_of_isUpperTriangular h_block
    _ = ∏ k : Fin n, (X - C (A k k)) := by
      refine Finset.prod_congr rfl ?_
      intro k _
      simp [Matrix.charmatrix]

end Proposition3

section Proposition4

/--
Proposition 4a (Similarity Invariance): For any linear operator `T` on `V` and
any invertible linear operator `S : V ≃ₗ[ℂ] V`, the conjugate operator
`S.conj T` has the same characteristic polynomial as `T`.
-/
theorem charpoly_conj_eq (T : Module.End ℂ V) (S : V ≃ₗ[ℂ] V) :
    (S.conj T).charpoly = T.charpoly := by
  let b := Module.Free.chooseBasis ℂ V
  have h_s : (S.conj T) = S.toLinearMap.comp (T.comp S.symm.toLinearMap) := rfl
  rw [LinearMap.charpoly_def (S.conj T), LinearMap.charpoly_def T, h_s]
  have h_mul :
      LinearMap.toMatrix b b (S.toLinearMap.comp (T.comp S.symm.toLinearMap)) =
        LinearMap.toMatrix b b S.toLinearMap *
          (LinearMap.toMatrix b b T * LinearMap.toMatrix b b S.symm.toLinearMap) := by
    simp [LinearMap.toMatrix_comp b b b]
  rw [h_mul, Matrix.charpoly_mul_comm]
  have h_inv :
      LinearMap.toMatrix b b S.symm.toLinearMap *
        LinearMap.toMatrix b b S.toLinearMap = 1 := by
    rw [← LinearMap.toMatrix_comp b b b]
    have : S.symm.toLinearMap.comp S.toLinearMap = LinearMap.id := by
      ext v; simp
    rw [this, LinearMap.toMatrix_id]
  rw [Matrix.mul_assoc, h_inv, Matrix.mul_one]

end Proposition4

section Witness

/--
Non-vacuity and non-degeneracy witness matching the Markdown example:
`V = ℂ³` with the upper-triangular matrix `A = [[1, 1, 0], [0, 1, 0], [0, 0, 2]]`.
Certifies that `A` is upper triangular, non-scalar, has distinct diagonal entries,
and satisfies `A.charpoly = (X - 1)^2 * (X - 2)`.
-/
lemma charpoly_properties_witness :
    ∃ A : Matrix (Fin 3) (Fin 3) ℂ,
      (∀ i j : Fin 3, j < i → A i j = 0) ∧
      A 0 1 ≠ 0 ∧
      A 0 0 ≠ A 2 2 ∧
      A.charpoly = ∏ k : Fin 3, (X - C (A k k)) := by
  let A : Matrix (Fin 3) (Fin 3) ℂ :=
    !![(1 : ℂ), 1, 0;
       0, 1, 0;
       0, 0, 2]
  have h_ut : ∀ i j : Fin 3, j < i → A i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [A]
  refine ⟨A, h_ut, ?_, ?_, charpoly_of_upperTriangular A h_ut⟩
  · simp [A]
  · simp [A]

end Witness

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter2.charpoly_monic_and_degree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms charpoly_monic_and_degree

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter2.charpoly_isRoot_iff_hasEigenvalue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms charpoly_isRoot_iff_hasEigenvalue

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter2.charpoly_of_upperTriangular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms charpoly_of_upperTriangular

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter2.charpoly_conj_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms charpoly_conj_eq

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter2.charpoly_properties_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms charpoly_properties_witness

end QuantBible.LinearAnalysis1.Module8.Chapter2
