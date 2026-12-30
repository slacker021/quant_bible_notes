-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Volume: Linear Analysis 1
# Chapter: Module 5, Chapter 5 - Commuting Operators
# Target: Proposition: Subspace Invariance under Commuting Operators
# Markdown Proof: [[Proof of Subspace Invariance under Commuting Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 5
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter5

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that an operator commuting with `S` also commutes with every polynomial `p(S)`.
-/
private lemma commute_aeval
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {S T : V →ₗ[F] V} (h_comm : S * T = T * S) (p : Polynomial F) :
    Polynomial.aeval S p * T = T * Polynomial.aeval S p := by
  have hS : Commute S T := h_comm
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, add_mul, mul_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    have hC : Commute (algebraMap F (V →ₗ[F] V) a) T := Algebra.commutes a T
    exact (hC.mul_left (hS.pow_left n)).eq

-- Zone 5: Primary Target Theorem
/--
If `S` and `T` commute, then `T` leaves invariant every eigenspace `E(μ, S)`,
every polynomial null space `ker p(S)`, and every polynomial range `range p(S)`.
-/
theorem subspace_invariance_under_commuting_operators
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {S T : V →ₗ[F] V} (h_comm : S * T = T * S)
    (μ : F) (p : Polynomial F) :
    (∀ v ∈ Module.End.eigenspace S μ, T v ∈ Module.End.eigenspace S μ) ∧
    (∀ v ∈ LinearMap.ker (Polynomial.aeval S p), T v ∈ LinearMap.ker (Polynomial.aeval S p)) ∧
    (∀ w ∈ LinearMap.range (Polynomial.aeval S p), T w ∈ LinearMap.range (Polynomial.aeval S p)) := by
  have h_poly_comm : Polynomial.aeval S p * T = T * Polynomial.aeval S p :=
    commute_aeval h_comm p
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    calc
      S (T v) = (S * T) v := rfl
      _ = (T * S) v := by rw [h_comm]
      _ = T (S v) := rfl
      _ = T (μ • v) := by rw [hv]
      _ = μ • T v := map_smul T μ v
  · intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    calc
      (Polynomial.aeval S p) (T v) = (Polynomial.aeval S p * T) v := rfl
      _ = (T * Polynomial.aeval S p) v := by rw [h_poly_comm]
      _ = T ((Polynomial.aeval S p) v) := rfl
      _ = T 0 := by rw [hv]
      _ = 0 := map_zero T
  · intro w hw
    obtain ⟨v, rfl⟩ := hw
    refine ⟨T v, ?_⟩
    calc
      (Polynomial.aeval S p) (T v) = (Polynomial.aeval S p * T) v := rfl
      _ = (T * Polynomial.aeval S p) v := by rw [h_poly_comm]
      _ = T ((Polynomial.aeval S p) v) := rfl

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises are jointly satisfiable on `ℚ²` with distinct non-scalar
commuting operators.
-/
lemma subspace_invariance_witness :
    ∃ (S T : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)),
      S * T = T * S ∧
      S ≠ T ∧
      (∀ v ∈ Module.End.eigenspace S (1 : ℚ), T v ∈ Module.End.eigenspace S (1 : ℚ)) := by
  let S : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun v => ![v 0, 0]
      map_add' := by intro x y; ext i; fin_cases i <;> simp
      map_smul' := by intro c x; ext i; fin_cases i <;> simp }
  let T : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun v => ![0, v 1]
      map_add' := by intro x y; ext i; fin_cases i <;> simp
      map_smul' := by intro c x; ext i; fin_cases i <;> simp }
  have h_comm : S * T = T * S := by
    ext v i; fin_cases i <;> simp [S, T]
  refine ⟨S, T, h_comm, ?_, (subspace_invariance_under_commuting_operators h_comm 1 0).1⟩
  intro h_eq
  have h_val := congr_arg (fun f : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) => f ![1, 0] 0) h_eq
  norm_num [S, T] at h_val

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter5.subspace_invariance_under_commuting_operators' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subspace_invariance_under_commuting_operators

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter5.subspace_invariance_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subspace_invariance_witness

end QuantBible.LinearAnalysis1.Module5.Chapter5
