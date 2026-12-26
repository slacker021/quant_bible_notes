-- Zone 1: Targeted Imports
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Rat.Defs

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 1 - Formal Vector Spaces
# Chapter: Chapter 1
# Target: Propositions 1–8: Algebraic Properties of Fⁿ
# Markdown Proof: [[Proof of Algebraic Properties of Fn]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., Chapter 1, Section 1.B
# Signature Fidelity Note: Every proposition mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `F ∈ {ℝ, ℂ}` to any `[Field F]`, which subsumes both
  `ℝ` and `ℂ`. Coordinate tuples are represented canonically as `Fin n → F`.
  Additional Lean-only technical typeclasses: `[Field F]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1

variable {F : Type*} [Field F] {n : ℕ}

section Proposition1
/--
Establishes commutativity of coordinatewise vector addition on `Fin n → F`.
-/
theorem fn_add_comm
    (x y : Fin n → F) :
    x + y = y + x := by
  funext k
  calc
    (x + y) k = x k + y k := rfl
    _ = y k + x k := add_comm (x k) (y k)
    _ = (y + x) k := rfl
end Proposition1

section Proposition2
/--
Establishes associativity of coordinatewise vector addition on `Fin n → F`.
-/
theorem fn_add_assoc
    (x y z : Fin n → F) :
    (x + y) + z = x + (y + z) := by
  funext k
  calc
    ((x + y) + z) k = (x k + y k) + z k := rfl
    _ = x k + (y k + z k) := add_assoc (x k) (y k) (z k)
    _ = (x + (y + z)) k := rfl
end Proposition2

section Proposition3
/--
Establishes that the zero vector `0 : Fin n → F` is a right additive identity.
-/
theorem fn_add_zero
    (x : Fin n → F) :
    x + 0 = x := by
  funext k
  calc
    (x + 0) k = x k + (0 : F) := rfl
    _ = x k := add_zero (x k)

/--
Establishes that the zero vector `0 : Fin n → F` is a left additive identity.
-/
theorem fn_zero_add
    (x : Fin n → F) :
    0 + x = x := by
  calc
    0 + x = x + 0 := fn_add_comm 0 x
    _ = x := fn_add_zero x
end Proposition3

section Proposition4
/--
Establishes that `-x` is a right additive inverse of `x` in `Fin n → F`.
-/
theorem fn_add_neg_cancel
    (x : Fin n → F) :
    x + (-x) = 0 := by
  funext k
  calc
    (x + (-x)) k = x k + (-x k) := rfl
    _ = (0 : F) := add_neg_cancel (x k)

/--
Establishes that `-x` is a left additive inverse of `x` in `Fin n → F`.
-/
theorem fn_neg_add_cancel
    (x : Fin n → F) :
    (-x) + x = 0 := by
  calc
    (-x) + x = x + (-x) := fn_add_comm (-x) x
    _ = 0 := fn_add_neg_cancel x

/--
Establishes uniqueness of the additive inverse in `Fin n → F`.
-/
theorem fn_neg_unique
    (x w : Fin n → F)
    (h_inv : x + w = 0) :
    w = -x := by
  funext k
  have h_coord : x k + w k = 0 := congr_fun h_inv k
  calc
    w k = -x k + (x k + w k) := by rw [← add_assoc, neg_add_cancel, zero_add]
    _ = -x k + 0 := by rw [h_coord]
    _ = -x k := add_zero (-x k)
end Proposition4

section Proposition5
/--
Establishes associativity of scalar multiplication on `Fin n → F`.
-/
theorem fn_mul_smul
    (a b : F)
    (x : Fin n → F) :
    (a * b) • x = a • (b • x) := by
  funext k
  calc
    ((a * b) • x) k = (a * b) * x k := rfl
    _ = a * (b * x k) := mul_assoc a b (x k)
    _ = (a • (b • x)) k := rfl
end Proposition5

section Proposition6
/--
Establishes that the scalar multiplicative identity `1 : F` acts as the identity on `Fin n → F`.
-/
theorem fn_one_smul
    (x : Fin n → F) :
    (1 : F) • x = x := by
  funext k
  calc
    ((1 : F) • x) k = (1 : F) * x k := rfl
    _ = x k := one_mul (x k)
end Proposition6

section Proposition7
/--
Establishes distributivity of scalar multiplication over vector addition on `Fin n → F`.
-/
theorem fn_smul_add
    (c : F)
    (x y : Fin n → F) :
    c • (x + y) = c • x + c • y := by
  funext k
  calc
    (c • (x + y)) k = c * (x k + y k) := rfl
    _ = c * x k + c * y k := mul_add c (x k) (y k)
    _ = (c • x + c • y) k := rfl
end Proposition7

section Proposition8
/--
Establishes distributivity of scalar multiplication over scalar addition on `Fin n → F`.
-/
theorem fn_add_smul
    (a b : F)
    (x : Fin n → F) :
    (a + b) • x = a • x + b • x := by
  funext k
  calc
    ((a + b) • x) k = (a + b) * x k := rfl
    _ = a * x k + b * x k := add_mul a b (x k)
    _ = (a • x + b • x) k := rfl
end Proposition8

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies non-emptiness and non-degeneracy at the minimal boundary `n = 1` over `ℚ`:
`Fin 1 → ℚ` contains distinct vectors `0` and `fun _ => 1`.
-/
lemma fn_algebraic_properties_witness :
    ∃ (n : ℕ) (x y : Fin n → ℚ), 1 ≤ n ∧ x ≠ y := by
  refine ⟨1, fun _ => 0, fun _ => 1, le_rfl, ?_⟩
  intro h_eq
  have h_zero_eq_one : (0 : ℚ) = 1 := congr_fun h_eq ⟨0, Nat.zero_lt_one⟩
  exact absurd h_zero_eq_one (by decide)

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1.fn_add_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fn_add_comm

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1.fn_add_assoc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fn_add_assoc

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1.fn_add_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fn_add_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1.fn_zero_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fn_zero_add

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1.fn_add_neg_cancel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fn_add_neg_cancel

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1.fn_neg_add_cancel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fn_neg_add_cancel

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1.fn_neg_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fn_neg_unique

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1.fn_mul_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fn_mul_smul

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1.fn_one_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fn_one_smul

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1.fn_smul_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fn_smul_add

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1.fn_add_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fn_add_smul

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1.fn_algebraic_properties_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fn_algebraic_properties_witness

end QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1
