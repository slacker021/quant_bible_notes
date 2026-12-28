-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.IdentificationOfEigenvaluesWithZerosOfTheMinimalPolynomial

/-!
# Volume: Linear Analysis 1
# Chapter: Module 5, Chapter 2 — The Minimal Polynomial
# Target: Theorem: Minimal Polynomial Divisibility for Restrictions and Quotients
# Markdown Proof: [[Proof of Minimal Polynomial Divisibility for Restrictions and Quotients]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 5
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `F` is generalized from `ℝ` and `ℂ` to any `[Field F]`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`,
  `[Module F V]`, `[FiniteDimensional F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2

open Polynomial

-- Zone 4: Preliminary Polynomial Identities for T|_U and T/U
/--
The quotient operator `T/U` induced on `V ⧸ U` by a linear operator `T : Module.End F V`
leaving the subspace `U` invariant.
-/
abbrev quotientOp
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (U : Submodule F V) (hU : ∀ u ∈ U, T u ∈ U) :
    Module.End F (V ⧸ U) :=
  U.mapQ U T (fun u hu => hU u hu)

/--
For any `k : ℕ` and `u : U`, `((T|_U)^k u : V) = T^k u`.
-/
private lemma restrict_pow_apply
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (U : Submodule F V) (hU : ∀ u ∈ U, T u ∈ U)
    (k : ℕ) (u : U) :
    (((T.restrict hU) ^ k) u : V) = (T ^ k) (u : V) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change (T.restrict hU (((T.restrict hU) ^ k) u) : V) = T ((T ^ k) (u : V))
    rw [LinearMap.restrict_coe_apply, ih]

/--
For any `k : ℕ` and `v : V`, `(T/U)^k (mkQ v) = mkQ (T^k v)`.
-/
private lemma quotientOp_pow_mkQ
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (U : Submodule F V) (hU : ∀ u ∈ U, T u ∈ U)
    (k : ℕ) (v : V) :
    ((quotientOp T U hU) ^ k) (U.mkQ v) = U.mkQ ((T ^ k) v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change (quotientOp T U hU) (((quotientOp T U hU) ^ k) (U.mkQ v)) = U.mkQ (T ((T ^ k) v))
    rw [ih]
    exact Submodule.mapQ_apply U U T _

/--
For any polynomial `q : F[X]` and `u : U`, `(q(T|_U) u : V) = q(T) u`.
-/
private lemma aeval_restrict_apply
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (U : Submodule F V) (hU : ∀ u ∈ U, T u ∈ U)
    (q : F[X]) (u : U) :
    ((aeval (T.restrict hU) q) u : V) = (aeval T q) (u : V) := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    simp [map_add, h₁, h₂]
  | monomial k a =>
    simp [aeval_monomial, Algebra.algebraMap_eq_smul_one, restrict_pow_apply T U hU k u]

/--
For any polynomial `q : F[X]` and `v : V`, `q(T/U) (mkQ v) = mkQ (q(T) v)`.
-/
private lemma aeval_quotientOp_mkQ
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (U : Submodule F V) (hU : ∀ u ∈ U, T u ∈ U)
    (q : F[X]) (v : V) :
    (aeval (quotientOp T U hU) q) (U.mkQ v) = U.mkQ ((aeval T q) v) := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, h₁, h₂]
  | monomial k a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, map_smul, smul_mul_assoc, one_mul,
      LinearMap.smul_apply]
    rw [quotientOp_pow_mkQ T U hU k v]

-- Zone 5: Primary Target Theorem
/--
For a linear operator `T` on a finite-dimensional vector space `V` over a field `F` and a
`T`-invariant subspace `U`:
1. `minpoly F (T|_U) ∣ minpoly F T`,
2. `minpoly F (T/U) ∣ minpoly F T`,
3. `minpoly F T ∣ minpoly F (T|_U) * minpoly F (T/U)`,
4. `lam` is an eigenvalue of `T` iff `lam` is an eigenvalue of `T|_U` or `T/U`.
-/
theorem minimal_polynomial_divisibility_for_restrictions_and_quotients
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : Module.End F V) (U : Submodule F V) (hU : ∀ u ∈ U, T u ∈ U) :
    minpoly F (T.restrict hU) ∣ minpoly F T ∧
    minpoly F (quotientOp T U hU) ∣ minpoly F T ∧
    minpoly F T ∣ minpoly F (T.restrict hU) * minpoly F (quotientOp T U hU) ∧
    (∀ lam : F,
      (∃ v : V, v ≠ 0 ∧ T v = lam • v) ↔
      (∃ u : U, u ≠ 0 ∧ T.restrict hU u = lam • u) ∨
      (∃ w : V ⧸ U, w ≠ 0 ∧ quotientOp T U hU w = lam • w)) := by
  have h_part1 : minpoly F (T.restrict hU) ∣ minpoly F T := by
    apply minpoly.dvd F (T.restrict hU)
    ext u
    rw [aeval_restrict_apply T U hU (minpoly F T) u, minpoly.aeval F T]
    rfl
  have h_part2 : minpoly F (quotientOp T U hU) ∣ minpoly F T := by
    apply minpoly.dvd F (quotientOp T U hU)
    ext v
    change (aeval (quotientOp T U hU) (minpoly F T)) (U.mkQ v) = 0
    rw [aeval_quotientOp_mkQ T U hU (minpoly F T) v, minpoly.aeval F T]
    simp
  have h_part3 : minpoly F T ∣ minpoly F (T.restrict hU) * minpoly F (quotientOp T U hU) := by
    apply minpoly.dvd F T
    ext v
    have hq_zero : U.mkQ ((aeval T (minpoly F (quotientOp T U hU))) v) = 0 := by
      rw [← aeval_quotientOp_mkQ T U hU (minpoly F (quotientOp T U hU)) v,
        minpoly.aeval F (quotientOp T U hU)]
      rfl
    have hu_mem : (aeval T (minpoly F (quotientOp T U hU))) v ∈ U :=
      (Submodule.Quotient.mk_eq_zero U).mp hq_zero
    let u : U := ⟨(aeval T (minpoly F (quotientOp T U hU))) v, hu_mem⟩
    rw [map_mul, Module.End.mul_apply]
    change (aeval T (minpoly F (T.restrict hU))) (u : V) = 0
    rw [← aeval_restrict_apply T U hU (minpoly F (T.restrict hU)) u,
      minpoly.aeval F (T.restrict hU)]
    rfl
  have h_part4 : ∀ lam : F,
      (∃ v : V, v ≠ 0 ∧ T v = lam • v) ↔
      (∃ u : U, u ≠ 0 ∧ T.restrict hU u = lam • u) ∨
      (∃ w : V ⧸ U, w ≠ 0 ∧ quotientOp T U hU w = lam • w) := by
    intro lam
    rw [eigenvalues_iff_minpoly_eval_eq_zero T lam,
      eigenvalues_iff_minpoly_eval_eq_zero (T.restrict hU) lam,
      eigenvalues_iff_minpoly_eval_eq_zero (quotientOp T U hU) lam]
    constructor
    · intro hT
      rcases h_part3 with ⟨s, hs⟩
      have := congrArg (Polynomial.eval lam) hs
      simp [Polynomial.eval_mul, hT] at this
      exact this
    · rintro (hR | hQ)
      · rcases h_part1 with ⟨s, hs⟩
        have := congrArg (Polynomial.eval lam) hs
        simp [Polynomial.eval_mul, hR] at this
        exact this
      · rcases h_part2 with ⟨s, hs⟩
        have := congrArg (Polynomial.eval lam) hs
        simp [Polynomial.eval_mul, hQ] at this
        exact this
  exact ⟨h_part1, h_part2, h_part3, h_part4⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Explicit non-degenerate witness on `Fin 3 → ℝ` with upper-triangular operator
`T(x₀, x₁, x₂) = (x₀, 2x₁ + x₂, 2x₂)` and `T`-invariant subspace `U = {x | x 2 = 0}`.
-/
lemma minimal_polynomial_divisibility_for_restrictions_and_quotients_witness :
    ∃ (T : Module.End ℝ (Fin 3 → ℝ)) (U : Submodule ℝ (Fin 3 → ℝ))
      (hU : ∀ u ∈ U, T u ∈ U),
      T ≠ 0 ∧
      U ≠ ⊥ ∧
      U ≠ ⊤ ∧
      minpoly ℝ (T.restrict hU) ∣ minpoly ℝ T ∧
      minpoly ℝ (quotientOp T U hU) ∣ minpoly ℝ T ∧
      minpoly ℝ T ∣ minpoly ℝ (T.restrict hU) * minpoly ℝ (quotientOp T U hU) ∧
      (∀ lam : ℝ,
        (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ T v = lam • v) ↔
        (∃ u : U, u ≠ 0 ∧ T.restrict hU u = lam • u) ∨
        (∃ w : (Fin 3 → ℝ) ⧸ U, w ≠ 0 ∧ quotientOp T U hU w = lam • w)) := by
  let T : Module.End ℝ (Fin 3 → ℝ) :=
    { toFun := fun x i =>
        match i with
        | 0 => x 0
        | 1 => 2 * x 1 + x 2
        | 2 => 2 * x 2
      map_add' := fun x y => by
        funext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by
        funext i; fin_cases i <;> simp <;> ring }
  let U : Submodule ℝ (Fin 3 → ℝ) :=
    { carrier := {x | x 2 = 0}
      zero_mem' := by simp
      add_mem' := by intro x y hx hy; simp_all
      smul_mem' := by intro c x hx; simp_all }
  have hU : ∀ u ∈ U, T u ∈ U := by
    intro u hu
    change 2 * u 2 = 0
    have : u 2 = 0 := hu
    rw [this, mul_zero]
  have hT_ne : T ≠ 0 := by
    intro h0
    have hv := congr_fun (congr_arg (fun f : Module.End ℝ (Fin 3 → ℝ) => f (fun _ => 1)) h0) 0
    simp [T] at hv
  have hU_ne_bot : U ≠ ⊥ := by
    intro hbot
    let e0 : Fin 3 → ℝ := ![1, 0, 0]
    have he0 : e0 ∈ U := by simp [U, e0]
    rw [hbot] at he0
    have := congr_fun he0 0
    simp [e0] at this
  have hU_ne_top : U ≠ ⊤ := by
    intro htop
    let e2 : Fin 3 → ℝ := ![0, 0, 1]
    have he2 : e2 ∈ U := by rw [htop]; trivial
    simp [U, e2] at he2
  exact ⟨T, U, hU, hT_ne, hU_ne_bot, hU_ne_top,
    minimal_polynomial_divisibility_for_restrictions_and_quotients T U hU⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.minimal_polynomial_divisibility_for_restrictions_and_quotients' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms minimal_polynomial_divisibility_for_restrictions_and_quotients

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.minimal_polynomial_divisibility_for_restrictions_and_quotients_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms minimal_polynomial_divisibility_for_restrictions_and_quotients_witness

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2
