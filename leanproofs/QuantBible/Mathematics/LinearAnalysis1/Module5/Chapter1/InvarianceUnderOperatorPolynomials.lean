import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 5 - Eigenvalues and Eigenvectors
# Chapter: Chapter 1 - Invariant Subspaces
# Target: Proposition: Invariance of Null Spaces, Ranges, and Subspaces
# Markdown Proof: [[Proof of Invariance of Null Spaces, Ranges, and Subspaces ...]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 5
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from `ℝ`/`ℂ` to an arbitrary `[Field K]` with `[AddCommGroup V]` and `[Module K V]`.
  Operator polynomial evaluation `p(T)` is represented canonically as `Polynomial.aeval T p`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1

open Polynomial

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that polynomial evaluations of the same linear operator commute.
-/
private lemma aeval_comm (T : Module.End K V) (p q : K[X]) :
    (aeval T p) * (aeval T q) = (aeval T q) * (aeval T p) := by
  calc
    (aeval T p) * (aeval T q) = aeval T (p * q) := by rw [map_mul]
    _ = aeval T (q * p) := by rw [mul_comm]
    _ = (aeval T q) * (aeval T p) := by rw [map_mul]

/--
Shows by induction that a `T`-invariant subspace is invariant under every
nonnegative power `T ^ k`.
-/
private lemma pow_maps_to_of_invariant
    (T : Module.End K V)
    (U : Submodule K V)
    (h_inv : ∀ u ∈ U, T u ∈ U)
    (k : ℕ) :
    ∀ u ∈ U, (T ^ k) u ∈ U := by
  induction k with
  | zero =>
    intro u hu
    simpa using hu
  | succ k ih =>
    intro u hu
    have h_step : (T ^ (k + 1)) u = T ((T ^ k) u) := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [h_step]
    exact h_inv ((T ^ k) u) (ih u hu)

/--
Shows by induction that an eigenvector of `T` with eigenvalue `μ` satisfies
`(T ^ k) v = μ ^ k • v` for every nonnegative integer `k`.
-/
private lemma pow_apply_eigenvector
    (T : Module.End K V)
    (μ : K)
    (v : V)
    (h_eig : T v = μ • v)
    (k : ℕ) :
    (T ^ k) v = (μ ^ k) • v := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    calc
      (T ^ (k + 1)) v = T ((T ^ k) v) := by rw [pow_succ', mul_apply_eq_comp]
      _ = T ((μ ^ k) • v) := by rw [ih]
      _ = (μ ^ k) • T v := by rw [map_smul]
      _ = (μ ^ k) • (μ • v) := by rw [h_eig]
      _ = (μ ^ (k + 1)) • v := by rw [smul_smul, pow_succ]

-- Zone 5: Primary Target Theorems

section Part1

/--
Proves that the null space of `p(T)` is invariant under `q(T)` for every
polynomial `q`.
-/
theorem ker_aeval_invariant_under_aeval
    (T : Module.End K V)
    (p q : K[X]) :
    ∀ u ∈ LinearMap.ker (aeval T p), (aeval T q) u ∈ LinearMap.ker (aeval T p) := by
  intro u hu
  rw [LinearMap.mem_ker] at hu ⊢
  have h_comm := congrArg (fun S : Module.End K V => S u) (aeval_comm T p q)
  calc
    (aeval T p) ((aeval T q) u) = ((aeval T p) * (aeval T q)) u := rfl
    _ = ((aeval T q) * (aeval T p)) u := h_comm
    _ = (aeval T q) ((aeval T p) u) := rfl
    _ = (aeval T q) 0 := by rw [hu]
    _ = 0 := map_zero (aeval T q)

/--
Proves that the null space of `p(T)` is invariant under `T`.
-/
theorem ker_aeval_invariant
    (T : Module.End K V)
    (p : K[X]) :
    ∀ u ∈ LinearMap.ker (aeval T p), T u ∈ LinearMap.ker (aeval T p) := by
  intro u hu
  have h := ker_aeval_invariant_under_aeval T p X u hu
  simpa using h

/--
Proves that the range of `p(T)` is invariant under `q(T)` for every
polynomial `q`.
-/
theorem range_aeval_invariant_under_aeval
    (T : Module.End K V)
    (p q : K[X]) :
    ∀ u ∈ LinearMap.range (aeval T p), (aeval T q) u ∈ LinearMap.range (aeval T p) := by
  intro u hu
  rcases hu with ⟨v, rfl⟩
  have h_comm := congrArg (fun S : Module.End K V => S v) (aeval_comm T q p)
  refine ⟨(aeval T q) v, ?_⟩
  calc
    (aeval T p) ((aeval T q) v) = ((aeval T p) * (aeval T q)) v := rfl
    _ = ((aeval T q) * (aeval T p)) v := h_comm.symm
    _ = (aeval T q) ((aeval T p) v) := rfl

/--
Proves that the range of `p(T)` is invariant under `T`.
-/
theorem range_aeval_invariant
    (T : Module.End K V)
    (p : K[X]) :
    ∀ u ∈ LinearMap.range (aeval T p), T u ∈ LinearMap.range (aeval T p) := by
  intro u hu
  have h := range_aeval_invariant_under_aeval T p X u hu
  simpa using h

end Part1

section Part2

/--
Proves that any `T`-invariant subspace `U` is invariant under `p(T)` for every
polynomial `p`.
-/
theorem invariant_subspace_aeval
    (T : Module.End K V)
    (U : Submodule K V)
    (p : K[X])
    (h_inv : ∀ u ∈ U, T u ∈ U) :
    ∀ u ∈ U, (aeval T p) u ∈ U := by
  intro u hu
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    have h_eq : (aeval T (p₁ + p₂)) u = (aeval T p₁) u + (aeval T p₂) u := by
      rw [map_add, LinearMap.add_apply]
    rw [h_eq]
    exact U.add_mem ih₁ ih₂
  | monomial n a =>
    have h_eq : (aeval T (monomial n a)) u = a • (T ^ n) u := by
      rw [aeval_monomial, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one,
          LinearMap.smul_apply, one_apply_eq_self]
    rw [h_eq]
    exact U.smul_mem a (pow_maps_to_of_invariant T U h_inv n u hu)

end Part2

section Part3

/--
Proves that if `v` satisfies `T v = μ • v`, then `p(T) v = p(μ) • v` for every
polynomial `p`.
-/
theorem aeval_apply_eigenvector
    (T : Module.End K V)
    (p : K[X])
    (μ : K)
    (v : V)
    (h_eig : T v = μ • v) :
    (aeval T p) v = (eval μ p) • v := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    calc
      (aeval T (p₁ + p₂)) v = (aeval T p₁) v + (aeval T p₂) v := by
        rw [map_add, LinearMap.add_apply]
      _ = (eval μ p₁) • v + (eval μ p₂) • v := by rw [ih₁, ih₂]
      _ = (eval μ p₁ + eval μ p₂) • v := by rw [add_smul]
      _ = (eval μ (p₁ + p₂)) • v := by rw [eval_add]
  | monomial n a =>
    calc
      (aeval T (monomial n a)) v
          = a • (T ^ n) v := by
            rw [aeval_monomial, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one,
                LinearMap.smul_apply, one_apply_eq_self]
      _ = a • ((μ ^ n) • v) := by rw [pow_apply_eigenvector T μ v h_eig n]
      _ = (a * μ ^ n) • v := by rw [smul_smul]
      _ = (eval μ (monomial n a)) • v := by rw [eval_monomial]

/--
Proves that if `p(T) = 0` and `v ≠ 0` is an eigenvector of `T` corresponding to
`μ`, then `p(μ) = 0`.
-/
theorem eval_eq_zero_of_aeval_eq_zero
    (T : Module.End K V)
    (p : K[X])
    (μ : K)
    (v : V)
    (h_ne : v ≠ 0)
    (h_eig : T v = μ • v)
    (h_zero : aeval T p = 0) :
    eval μ p = 0 := by
  have h_smul : (eval μ p) • v = 0 := by
    calc
      (eval μ p) • v = (aeval T p) v := (aeval_apply_eigenvector T p μ v h_eig).symm
      _ = (0 : Module.End K V) v := by rw [h_zero]
      _ = 0 := rfl
  exact (smul_eq_zero.mp h_smul).resolve_right h_ne

end Part3

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of all three parts are jointly satisfiable on
`K × K` with `T (x₁, x₂) = (x₁, 2 * x₂)`, `p(z) = z - 1`, `U = span {(1, 0)}`,
and `v = (0, 1)`.
-/
lemma invariance_under_operator_polynomials_witness :
    ∃ (T : Module.End ℝ (ℝ × ℝ))
      (p : ℝ[X])
      (U : Submodule ℝ (ℝ × ℝ))
      (μ : ℝ)
      (v : ℝ × ℝ),
      (∀ u ∈ U, T u ∈ U) ∧
      v ≠ 0 ∧
      T v = μ • v ∧
      (aeval T p) v = (eval μ p) • v ∧
      (∃ u ∈ U, u ≠ 0) := by
  let T : Module.End ℝ (ℝ × ℝ) :=
    { toFun := fun x => (x.1, 2 * x.2)
      map_add' := fun x y => by
        ext <;> simp; ring
      map_smul' := fun c x => by
        ext <;> simp; ring }
  let p : ℝ[X] := X - 1
  let U : Submodule ℝ (ℝ × ℝ) := Submodule.span ℝ {((1 : ℝ), (0 : ℝ))}
  let v : ℝ × ℝ := (0, 1)
  have h_inv : ∀ u ∈ U, T u ∈ U := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      simp only [Set.mem_singleton_iff] at hx
      subst hx
      have h_eq : T (1, 0) = (1, 0) := by
        ext <;> simp [T]
      rw [h_eq]
      exact Submodule.subset_span (Set.mem_singleton _)
    | zero =>
      rw [map_zero]
      exact U.zero_mem
    | add x y _ _ ihx ihy =>
      rw [map_add]
      exact U.add_mem ihx ihy
    | smul c x _ ihx =>
      rw [map_smul]
      exact U.smul_mem c ihx
  have h_ne : v ≠ 0 := by
    intro h
    have : (1 : ℝ) = 0 := congrArg Prod.snd h
    norm_num at this
  have h_eig : T v = (2 : ℝ) • v := by
    ext <;> simp [T, v]
  have h_eval : (aeval T p) v = (eval (2 : ℝ) p) • v :=
    aeval_apply_eigenvector T p 2 v h_eig
  have h_u_ne : ∃ u ∈ U, u ≠ 0 := by
    refine ⟨(1, 0), Submodule.subset_span (Set.mem_singleton _), ?_⟩
    intro h
    have : (1 : ℝ) = 0 := congrArg Prod.fst h
    norm_num at this
  exact ⟨T, p, U, 2, v, h_inv, h_ne, h_eig, h_eval, h_u_ne⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.ker_aeval_invariant_under_aeval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ker_aeval_invariant_under_aeval

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.ker_aeval_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ker_aeval_invariant

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.range_aeval_invariant_under_aeval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms range_aeval_invariant_under_aeval

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.range_aeval_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms range_aeval_invariant

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.invariant_subspace_aeval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invariant_subspace_aeval

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.aeval_apply_eigenvector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aeval_apply_eigenvector

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.eval_eq_zero_of_aeval_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eval_eq_zero_of_aeval_eq_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.invariance_under_operator_polynomials_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invariance_under_operator_polynomials_witness

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1
