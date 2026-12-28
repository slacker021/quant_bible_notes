-- Zone 1: Targeted Imports
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 5, Chapter 1 — Invariant Subspaces
# Target: Proposition: Algebraic Properties of Operator Polynomial Evaluation
# Markdown Proof: [[Proof of Algebraic Properties of Operator Polynomial Evaluation]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 5
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `F` is generalized from `ℝ` and `ℂ` to any `[Field F]`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter1

-- Zone 4: Private Algebraic Helper Lemmas
/--
Proves by induction on the exponent `k` that similarity conjugation by a
two-sided invertible operator commutes with operator powers.
-/
private lemma conj_pow_eq
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T S S_inv : Module.End F V)
    (h_left : S_inv * S = 1)
    (h_right : S * S_inv = 1)
    (k : ℕ) :
    (S * T * S_inv) ^ k = S * T ^ k * S_inv := by
  induction k with
  | zero =>
    calc
      (S * T * S_inv) ^ 0 = 1 := pow_zero (S * T * S_inv)
      _ = S * S_inv := h_right.symm
      _ = S * 1 * S_inv := by rw [mul_one]
      _ = S * T ^ 0 * S_inv := by rw [pow_zero]
  | succ k ih =>
    calc
      (S * T * S_inv) ^ (k + 1)
          = (S * T * S_inv) ^ k * (S * T * S_inv) := pow_succ (S * T * S_inv) k
      _ = (S * T ^ k * S_inv) * (S * T * S_inv) := by rw [ih]
      _ = S * T ^ k * (S_inv * S) * T * S_inv := by simp only [mul_assoc]
      _ = S * T ^ k * 1 * T * S_inv := by rw [h_left]
      _ = S * (T ^ k * T) * S_inv := by simp only [mul_one, mul_assoc]
      _ = S * T ^ (k + 1) * S_inv := by rw [pow_succ]

-- Zone 5: Primary Target Theorems
/--
Part 1 (Additivity): Operator polynomial evaluation preserves polynomial addition.
-/
theorem operator_poly_eval_add
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V)
    (p q : Polynomial F) :
    Polynomial.aeval T (p + q) = Polynomial.aeval T p + Polynomial.aeval T q := by
  calc
    Polynomial.aeval T (p + q)
        = Polynomial.aeval T p + Polynomial.aeval T q := map_add (Polynomial.aeval T) p q

/--
Part 1 (Homogeneity): Operator polynomial evaluation preserves scalar multiplication.
-/
theorem operator_poly_eval_smul
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V)
    (c : F)
    (p : Polynomial F) :
    Polynomial.aeval T (c • p) = c • Polynomial.aeval T p := by
  calc
    Polynomial.aeval T (c • p)
        = c • Polynomial.aeval T p := map_smul (Polynomial.aeval T) c p

/--
Part 2 (Multiplicativity and Commutativity): Operator polynomial evaluation
preserves polynomial multiplication, and evaluations of any two polynomials at
the same operator commute.
-/
theorem operator_poly_eval_mul_and_comm
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V)
    (p q : Polynomial F) :
    Polynomial.aeval T (p * q) = Polynomial.aeval T p * Polynomial.aeval T q ∧
    Polynomial.aeval T p * Polynomial.aeval T q = Polynomial.aeval T q * Polynomial.aeval T p := by
  have h_mul : Polynomial.aeval T (p * q) = Polynomial.aeval T p * Polynomial.aeval T q :=
    map_mul (Polynomial.aeval T) p q
  have h_comm :
      Polynomial.aeval T p * Polynomial.aeval T q =
      Polynomial.aeval T q * Polynomial.aeval T p := by
    calc
      Polynomial.aeval T p * Polynomial.aeval T q
          = Polynomial.aeval T (p * q) := h_mul.symm
      _ = Polynomial.aeval T (q * p) := by rw [mul_comm]
      _ = Polynomial.aeval T q * Polynomial.aeval T p := map_mul (Polynomial.aeval T) q p
  exact ⟨h_mul, h_comm⟩

/--
Part 3 (Similarity Equivariance): For any invertible operator `S` with two-sided
inverse `S_inv`, evaluating a polynomial at `S * T * S_inv` equals conjugating
the evaluation of `p` at `T` by `S`.
-/
theorem operator_poly_eval_conj
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T S S_inv : Module.End F V)
    (h_left : S_inv * S = 1)
    (h_right : S * S_inv = 1)
    (p : Polynomial F) :
    Polynomial.aeval (S * T * S_inv) p = S * Polynomial.aeval T p * S_inv := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    calc
      Polynomial.aeval (S * T * S_inv) (p + q)
          = Polynomial.aeval (S * T * S_inv) p + Polynomial.aeval (S * T * S_inv) q :=
            map_add (Polynomial.aeval (S * T * S_inv)) p q
      _ = S * Polynomial.aeval T p * S_inv + S * Polynomial.aeval T q * S_inv := by
            rw [hp, hq]
      _ = S * (Polynomial.aeval T p + Polynomial.aeval T q) * S_inv := by
            rw [mul_add, add_mul]
      _ = S * Polynomial.aeval T (p + q) * S_inv := by
            rw [map_add]
  | monomial k a =>
    have h_pow : (S * T * S_inv) ^ k = S * T ^ k * S_inv :=
      conj_pow_eq T S S_inv h_left h_right k
    calc
      Polynomial.aeval (S * T * S_inv) (Polynomial.monomial k a)
          = algebraMap F (Module.End F V) a * (S * T * S_inv) ^ k :=
            Polynomial.aeval_monomial (S * T * S_inv)
      _ = a • (S * T * S_inv) ^ k := (Algebra.smul_def a _).symm
      _ = a • (S * T ^ k * S_inv) := by rw [h_pow]
      _ = S * (a • T ^ k) * S_inv := by
            rw [mul_smul_comm, smul_mul_assoc]
      _ = S * (algebraMap F (Module.End F V) a * T ^ k) * S_inv := by
            rw [Algebra.smul_def]
      _ = S * Polynomial.aeval T (Polynomial.monomial k a) * S_inv := by
            rw [Polynomial.aeval_monomial]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of all three parts are jointly satisfied on the
coordinate space `Fin 2 → ℝ` with diagonal operator `T(x₁, x₂) = (x₁, 2x₂)`,
invertible shear `S(x₁, x₂) = (x₁ + x₂, x₂)`, and non-constant polynomials
`p(z) = z - 1` and `q(z) = z - 2`.
-/
lemma operator_poly_eval_witness :
    ∃ (T S S_inv : Module.End ℝ (Fin 2 → ℝ)) (p q : Polynomial ℝ),
      S_inv * S = 1 ∧
      S * S_inv = 1 ∧
      T ≠ 0 ∧
      S ≠ 1 ∧
      p ≠ 0 ∧
      q ≠ 0 ∧
      Polynomial.aeval T (p * q) = 0 ∧
      Polynomial.aeval T (p * q) = Polynomial.aeval T p * Polynomial.aeval T q ∧
      Polynomial.aeval (S * T * S_inv) p = S * Polynomial.aeval T p * S_inv := by
  let T : Module.End ℝ (Fin 2 → ℝ) :=
    { toFun := fun x i => if i = 0 then x 0 else 2 * x 1
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp <;> ring }
  let S : Module.End ℝ (Fin 2 → ℝ) :=
    { toFun := fun x i => if i = 0 then x 0 + x 1 else x 1
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp <;> ring }
  let S_inv : Module.End ℝ (Fin 2 → ℝ) :=
    { toFun := fun x i => if i = 0 then x 0 - x 1 else x 1
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp <;> ring }
  let p : Polynomial ℝ := Polynomial.X - 1
  let q : Polynomial ℝ := Polynomial.X - 2
  have h_left : S_inv * S = 1 := by
    ext x i
    fin_cases i <;> simp [S, S_inv, mul_apply_eq_comp]
  have h_right : S * S_inv = 1 := by
    ext x i
    fin_cases i <;> simp [S, S_inv, mul_apply_eq_comp]
  have h_T_ne : T ≠ 0 := by
    intro h
    have h0 := congr_fun (congr_arg (fun f : Module.End ℝ (Fin 2 → ℝ) => f (fun _ => 1)) h) 0
    simp [T] at h0
  have h_S_ne : S ≠ 1 := by
    intro h
    have h0 := congr_fun (congr_arg (fun f : Module.End ℝ (Fin 2 → ℝ) => f (fun _ => 1)) h) 0
    norm_num [S] at h0
  have h_p_ne : p ≠ 0 := by
    intro h
    have h0 := congr_arg (fun r : Polynomial ℝ => Polynomial.eval 0 r) h
    norm_num [p] at h0
  have h_q_ne : q ≠ 0 := by
    intro h
    have h0 := congr_arg (fun r : Polynomial ℝ => Polynomial.eval 0 r) h
    norm_num [q] at h0
  have h_ann : Polynomial.aeval T (p * q) = 0 := by
    ext x i
    fin_cases i <;> simp [T, p, q, map_mul, map_sub, map_one, map_ofNat, mul_apply_eq_comp]
      <;> ring
  have h_mul : Polynomial.aeval T (p * q) = Polynomial.aeval T p * Polynomial.aeval T q :=
    (operator_poly_eval_mul_and_comm T p q).1
  have h_conj : Polynomial.aeval (S * T * S_inv) p = S * Polynomial.aeval T p * S_inv :=
    operator_poly_eval_conj T S S_inv h_left h_right p
  exact ⟨T, S, S_inv, p, q, h_left, h_right, h_T_ne, h_S_ne, h_p_ne, h_q_ne, h_ann, h_mul, h_conj⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.operator_poly_eval_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms operator_poly_eval_add

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.operator_poly_eval_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms operator_poly_eval_smul

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.operator_poly_eval_mul_and_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms operator_poly_eval_mul_and_comm

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.operator_poly_eval_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms operator_poly_eval_conj

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.operator_poly_eval_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms operator_poly_eval_witness

end QuantBible.LinearAnalysis1.Module5.Chapter1
