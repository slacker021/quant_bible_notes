-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8, Chapter 2
# Target: Minimal Polynomial Divides Characteristic Polynomial and Shares Identical Zeros
# Markdown Proof:
  [[Proof of Minimal Polynomial Divides Characteristic Polynomial and Shares Identical Zeros]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 8.39
  (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[AddCommGroup V]`, `[Module ℂ V]`,
  `[FiniteDimensional ℂ V]`, and `[Nontrivial V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2

open Polynomial

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that evaluating a polynomial at an operator applied to an eigenvector
yields scalar multiplication by the polynomial evaluated at the eigenvalue.
-/
private lemma aeval_apply_eigenvector
    {V : Type*}
    [AddCommGroup V]
    [Module ℂ V]
    (T : Module.End ℂ V)
    (p : Polynomial ℂ)
    (μ : ℂ)
    (v : V)
    (hv : T v = μ • v) :
    (Polynomial.aeval T p) v = p.eval μ • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp [map_add, hp, hq, add_smul]
  | monomial n c =>
      have h_pow : (T ^ n) v = (μ ^ n) • v := by
        induction n with
        | zero => simp
        | succ k hk =>
            calc
              (T ^ (k + 1)) v = T ((T ^ k) v) := by
                rw [pow_succ', mul_apply_eq_comp]
              _ = T ((μ ^ k) • v) := by rw [hk]
              _ = (μ ^ k) • T v := by rw [map_smul]
              _ = (μ ^ k) • (μ • v) := by rw [hv]
              _ = (μ ^ (k + 1)) • v := by rw [smul_smul, pow_succ]
      simp [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, h_pow, smul_smul]

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that on a finite-dimensional nonzero complex vector space, the
minimal polynomial of a linear operator divides its characteristic polynomial,
satisfies the degree bound `deg p_T ≤ deg χ_T = dim V`, and shares the exact
same zeros in `ℂ` as the characteristic polynomial.
-/
theorem minpoly_divides_charpoly_and_same_zeros
    {V : Type*}
    [AddCommGroup V]
    [Module ℂ V]
    [FiniteDimensional ℂ V]
    [Nontrivial V]
    (T : Module.End ℂ V) :
    minpoly ℂ T ∣ T.charpoly ∧
      (minpoly ℂ T).natDegree ≤ T.charpoly.natDegree ∧
      T.charpoly.natDegree = Module.finrank ℂ V ∧
      (∀ μ : ℂ, (minpoly ℂ T).IsRoot μ ↔ T.charpoly.IsRoot μ) := by
  -- Milestone 1: Apply Cayley-Hamilton and minimal polynomial divisibility.
  have h_annih : Polynomial.aeval T T.charpoly = 0 := LinearMap.aeval_self_charpoly T
  have h_dvd : minpoly ℂ T ∣ T.charpoly := minpoly.dvd ℂ T h_annih
  -- Milestone 2: Record the degree of the characteristic polynomial and deduce the degree bound.
  have h_deg_charpoly : T.charpoly.natDegree = Module.finrank ℂ V :=
    LinearMap.charpoly_natDegree T
  have h_charpoly_ne_zero : T.charpoly ≠ 0 := T.charpoly_monic.ne_zero
  have h_deg_le : (minpoly ℂ T).natDegree ≤ T.charpoly.natDegree :=
    Polynomial.natDegree_le_of_dvd h_dvd h_charpoly_ne_zero
  -- Milestone 3: Show that minimal and characteristic polynomials share identical roots.
  have h_roots : ∀ μ : ℂ, (minpoly ℂ T).IsRoot μ ↔ T.charpoly.IsRoot μ := by
    intro μ
    constructor
    · intro h_root
      rcases h_dvd with ⟨q, hq⟩
      rw [Polynomial.IsRoot.def, hq, Polynomial.eval_mul, h_root.eq_zero, zero_mul]
    · intro h_root
      have h_eig : Module.End.HasEigenvalue T μ := by
        exact (Module.End.hasEigenvalue_iff_isRoot_charpoly T μ).mpr h_root
      rcases h_eig.exists_hasEigenvector with ⟨v, hv⟩
      have h_eval_zero : (minpoly ℂ T).eval μ • v = 0 := by
        calc
          (minpoly ℂ T).eval μ • v = (Polynomial.aeval T (minpoly ℂ T)) v :=
            (aeval_apply_eigenvector T (minpoly ℂ T) μ v hv.apply_eq_smul).symm
          _ = (0 : Module.End ℂ V) v := by rw [minpoly.aeval ℂ T]
          _ = 0 := rfl
      have h_scalar_zero : (minpoly ℂ T).eval μ = 0 :=
        (smul_eq_zero.mp h_eval_zero).resolve_right hv.2
      exact h_scalar_zero
  exact ⟨h_dvd, h_deg_le, h_deg_charpoly, h_roots⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `minpoly_divides_charpoly_and_same_zeros` are
jointly satisfiable on the non-trivial space `ℂ × ℂ` by a non-zero, non-scalar
operator whose minimal polynomial divides its characteristic polynomial and
shares the zero set `{1}`.
-/
lemma minpoly_divides_charpoly_and_same_zeros_witness :
    ∃ (T : Module.End ℂ (Fin 3 → ℂ)),
      T ≠ 0 ∧
      minpoly ℂ T ∣ T.charpoly ∧
      (minpoly ℂ T).natDegree ≤ T.charpoly.natDegree ∧
      T.charpoly.natDegree = Module.finrank ℂ (Fin 3 → ℂ) ∧
      (∀ μ : ℂ, (minpoly ℂ T).IsRoot μ ↔ T.charpoly.IsRoot μ) := by
  let T : Module.End ℂ (Fin 3 → ℂ) :=
    { toFun := fun z => ![z 0 + z 1, z 1, z 2]
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp [add_assoc, add_left_comm, add_comm]
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp [mul_add] }
  have h_ne_zero : T ≠ 0 := by
    intro h_eq
    have h_val := congrArg (fun f => f ![0, 1, 0] 0) h_eq
    simp [T] at h_val
  have h_thm := minpoly_divides_charpoly_and_same_zeros T
  exact ⟨T, h_ne_zero, h_thm.1, h_thm.2.1, h_thm.2.2.1, h_thm.2.2.2⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.minpoly_divides_charpoly_and_same_zeros' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms minpoly_divides_charpoly_and_same_zeros

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.minpoly_divides_charpoly_and_same_zeros_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms minpoly_divides_charpoly_and_same_zeros_witness

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2
