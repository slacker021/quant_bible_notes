-- Zone 1: Targeted Imports
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Volume: Linear Analysis 1
# Chapter: Module 5, Chapter 1 - Invariant Subspaces
# Target: Proposition: Exponent Laws for Linear Operators
# Markdown Proof: [[Proof of Exponent Laws for Linear Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 5.A
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from ℝ or ℂ to an arbitrary `[Field F]`.
  An invertible operator `T ∈ ℒ(V)` is represented canonically as a unit
  `T : (Module.End F V)ˣ`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter1

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a linear operator commutes with its own nonnegative integer powers,
matching the auxiliary induction step in Part 1 of the Markdown proof.
-/
private lemma pow_comm_self
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (T : Module.End F V) (k : ℕ) :
    T ^ k * T = T * T ^ k := by
  induction k with
  | zero =>
    simp [pow_zero, one_mul, mul_one]
  | succ k ih =>
    calc
      T ^ (k + 1) * T = (T * T ^ k) * T := by rw [pow_succ']
      _ = T * (T ^ k * T) := by rw [mul_assoc]
      _ = T * (T * T ^ k) := by rw [ih]
      _ = T * T ^ (k + 1) := by rw [← pow_succ']

-- Zone 5: Primary Target Theorems
section Part1

/--
Establishes the product law `T ^ m * T ^ n = T ^ (m + n)` for any linear operator
`T ∈ ℒ(V)` and arbitrary nonnegative integer exponents `m, n : ℕ`.
-/
theorem exponent_law_pow_add
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (T : Module.End F V) (m n : ℕ) :
    T ^ m * T ^ n = T ^ (m + n) := by
  induction n with
  | zero =>
    calc
      T ^ m * T ^ 0 = T ^ m * 1 := by rw [pow_zero]
      _ = T ^ m := by rw [mul_one]
      _ = T ^ (m + 0) := by rw [Nat.add_zero]
  | succ n ih =>
    have h_comm : T * T ^ n = T ^ n * T := (pow_comm_self T n).symm
    calc
      T ^ m * T ^ (n + 1) = T ^ m * (T * T ^ n) := by rw [pow_succ']
      _ = T ^ m * (T ^ n * T) := by rw [h_comm]
      _ = (T ^ m * T ^ n) * T := by rw [mul_assoc]
      _ = T ^ (m + n) * T := by rw [ih]
      _ = T ^ (m + n + 1) := by rw [← pow_succ]
      _ = T ^ (m + (n + 1)) := by rw [Nat.add_assoc]

/--
Establishes the power-of-power law `(T ^ m) ^ n = T ^ (m * n)` for any linear operator
`T ∈ ℒ(V)` and arbitrary nonnegative integer exponents `m, n : ℕ`.
-/
theorem exponent_law_pow_mul
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (T : Module.End F V) (m n : ℕ) :
    (T ^ m) ^ n = T ^ (m * n) := by
  induction n with
  | zero =>
    calc
      (T ^ m) ^ 0 = 1 := by rw [pow_zero]
      _ = T ^ 0 := by rw [pow_zero]
      _ = T ^ (m * 0) := by rw [Nat.mul_zero]
  | succ n ih =>
    calc
      (T ^ m) ^ (n + 1) = T ^ m * (T ^ m) ^ n := by rw [pow_succ']
      _ = T ^ m * T ^ (m * n) := by rw [ih]
      _ = T ^ (m + m * n) := by rw [exponent_law_pow_add]
      _ = T ^ (m * n + m) := by rw [Nat.add_comm]
      _ = T ^ (m * (n + 1)) := by rw [Nat.mul_succ]

end Part1

section Part2

/--
Establishes the inverse-of-power law `(T ^ m)⁻¹ = T ^ (-m)` for any invertible
linear operator `T` and arbitrary integer exponent `m : ℤ`.
-/
theorem exponent_law_zpow_inv
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (T : (Module.End F V)ˣ) (m : ℤ) :
    (T ^ m)⁻¹ = T ^ (-m) := by
  exact (zpow_neg T m).symm

/--
Establishes the product law `T ^ m * T ^ n = T ^ (m + n)` for any invertible
linear operator `T` and arbitrary integer exponents `m, n : ℤ`.
-/
theorem exponent_law_zpow_add
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (T : (Module.End F V)ˣ) (m n : ℤ) :
    T ^ m * T ^ n = T ^ (m + n) := by
  exact (zpow_add T m n).symm

/--
Establishes the power-of-power law `(T ^ m) ^ n = T ^ (m * n)` for any invertible
linear operator `T` and arbitrary integer exponents `m, n : ℤ`.
-/
theorem exponent_law_zpow_mul
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (T : (Module.End F V)ˣ) (m n : ℤ) :
    (T ^ m) ^ n = T ^ (m * n) := by
  exact (zpow_mul T m n).symm

end Part2

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the scaling operator `T(x) = 2x` on `ℝ` is a non-degenerate
invertible linear operator satisfying all exponent laws from Parts 1 and 2
simultaneously.
-/
lemma exponent_laws_witness :
    ∃ (T : (Module.End ℝ ℝ)ˣ),
      (T : Module.End ℝ ℝ) 1 ≠ (T : Module.End ℝ ℝ) 0 ∧
      (T : Module.End ℝ ℝ) ≠ 1 ∧
      (∀ m n : ℕ, (T : Module.End ℝ ℝ) ^ m * (T : Module.End ℝ ℝ) ^ n =
        (T : Module.End ℝ ℝ) ^ (m + n)) ∧
      (∀ m n : ℕ, ((T : Module.End ℝ ℝ) ^ m) ^ n = (T : Module.End ℝ ℝ) ^ (m * n)) ∧
      (∀ m : ℤ, (T ^ m)⁻¹ = T ^ (-m)) ∧
      (∀ m n : ℤ, T ^ m * T ^ n = T ^ (m + n)) ∧
      (∀ m n : ℤ, (T ^ m) ^ n = T ^ (m * n)) := by
  let f : Module.End ℝ ℝ := (2 : ℝ) • LinearMap.id
  let g : Module.End ℝ ℝ := (2⁻¹ : ℝ) • LinearMap.id
  have hfg : f * g = 1 := by
    apply LinearMap.ext
    intro x
    change (2 : ℝ) * ((2 : ℝ)⁻¹ * x) = x
    rw [← mul_assoc]
    norm_num
  have hgf : g * f = 1 := by
    apply LinearMap.ext
    intro x
    change (2 : ℝ)⁻¹ * ((2 : ℝ) * x) = x
    rw [← mul_assoc]
    norm_num
  let T : (Module.End ℝ ℝ)ˣ := ⟨f, g, hfg, hgf⟩
  refine ⟨T, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (2 : ℝ) * 1 ≠ (2 : ℝ) * 0
    norm_num
  · intro h_eq
    have h_val : (T : Module.End ℝ ℝ) 1 = (1 : Module.End ℝ ℝ) 1 :=
      congrFun (congrArg DFunLike.coe h_eq) 1
    change (2 : ℝ) * 1 = 1 at h_val
    norm_num at h_val
  · intro m n
    exact exponent_law_pow_add (T : Module.End ℝ ℝ) m n
  · intro m n
    exact exponent_law_pow_mul (T : Module.End ℝ ℝ) m n
  · intro m
    exact exponent_law_zpow_inv T m
  · intro m n
    exact exponent_law_zpow_add T m n
  · intro m n
    exact exponent_law_zpow_mul T m n

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.exponent_law_pow_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exponent_law_pow_add

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.exponent_law_pow_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exponent_law_pow_mul

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.exponent_law_zpow_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exponent_law_zpow_inv

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.exponent_law_zpow_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exponent_law_zpow_add

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.exponent_law_zpow_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exponent_law_zpow_mul

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.exponent_laws_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exponent_laws_witness

end QuantBible.LinearAnalysis1.Module5.Chapter1
