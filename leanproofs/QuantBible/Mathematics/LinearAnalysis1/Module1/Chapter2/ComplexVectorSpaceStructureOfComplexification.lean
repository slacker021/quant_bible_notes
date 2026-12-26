-- Zone 1: Targeted Imports (Anchored to lakefile.toml)
import Mathlib.Algebra.Module.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Abel

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 1 - Formal Vector Spaces
# Chapter: Chapter 2
# Target: Theorem: Complex Vector Space Structure of Complexification
# Markdown Proof: [[Proof of Complex Vector Space Structure of Complexification]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th Ed., 2024,
  Exercise 1B.8 / Chapter 9A (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The real vector space `V` is modeled with canonical Mathlib typeclasses `[AddCommGroup V]`
  and `[Module ℝ V]`. The complexification `Complexification V` wraps ordered pairs `(u, v)`
  in a dedicated structure to avoid overriding canonical `Prod` typeclass instances.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
Represents the complexification $V_{\mathbb{C}}$ of a real vector space $V$ as
ordered pairs `(re, im)` written formally as $u + iv$.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th Edition, 2024,
Chapter 9A, ISBN: `978-3-031-41025-3`.
-/
@[ext]
structure Complexification (V : Type*) where
  re : V
  im : V

/--
Verifies that `Complexification V` is in canonical bijection with the Cartesian
product `V × V` under projection to real and imaginary components.
-/
def complexificationEquivProd (V : Type*) : Complexification V ≃ V × V where
  toFun z := (z.re, z.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv z := by cases z; rfl
  right_inv p := by cases p; rfl

section AddOperations

variable {V : Type*} [AddCommGroup V]

/-- Zero element $0_V + i 0_V$ of `Complexification V`. -/
instance : Zero (Complexification V) where
  zero := ⟨0, 0⟩

/-- Componentwise addition $(u_1 + iv_1) + (u_2 + iv_2) = (u_1 + u_2) + i(v_1 + v_2)$. -/
instance : Add (Complexification V) where
  add z₁ z₂ := ⟨z₁.re + z₂.re, z₁.im + z₂.im⟩

/-- Componentwise negation $-(u + iv) = (-u) + i(-v)$. -/
instance : Neg (Complexification V) where
  neg z := ⟨-z.re, -z.im⟩

@[simp]
lemma complexification_zero_re : (0 : Complexification V).re = 0 := rfl

@[simp]
lemma complexification_zero_im : (0 : Complexification V).im = 0 := rfl

@[simp]
lemma complexification_add_re (z₁ z₂ : Complexification V) :
    (z₁ + z₂).re = z₁.re + z₂.re := rfl

@[simp]
lemma complexification_add_im (z₁ z₂ : Complexification V) :
    (z₁ + z₂).im = z₁.im + z₂.im := rfl

@[simp]
lemma complexification_neg_re (z : Complexification V) :
    (-z).re = -z.re := rfl

@[simp]
lemma complexification_neg_im (z : Complexification V) :
    (-z).im = -z.im := rfl

/--
Additive commutative group structure on `Complexification V`.
-/
instance complexificationAddCommGroup : AddCommGroup (Complexification V) where
  add_assoc z₁ z₂ z₃ := by
    ext
    · exact add_assoc z₁.re z₂.re z₃.re
    · exact add_assoc z₁.im z₂.im z₃.im
  zero_add z := by
    ext
    · exact zero_add z.re
    · exact zero_add z.im
  add_zero z := by
    ext
    · exact add_zero z.re
    · exact add_zero z.im
  add_comm z₁ z₂ := by
    ext
    · exact add_comm z₁.re z₂.re
    · exact add_comm z₁.im z₂.im
  neg_add_cancel z := by
    ext
    · exact neg_add_cancel z.re
    · exact neg_add_cancel z.im
  nsmul := nsmulRec
  zsmul := zsmulRec

/--
Canonical real embedding $\iota : V \to V_{\mathbb{C}}$ defined by $\iota(u) = u + i 0_V$.
-/
def realEmbedding (u : V) : Complexification V :=
  ⟨u, 0⟩

/--
Shows that the canonical real embedding preserves vector addition.
-/
theorem realEmbedding_add (u₁ u₂ : V) :
    realEmbedding (u₁ + u₂) = realEmbedding u₁ + realEmbedding u₂ := by
  ext
  · rfl
  · simp [realEmbedding]

/--
Shows that the canonical real embedding $\iota : V \to V_{\mathbb{C}}$ is injective.
-/
theorem realEmbedding_injective : Function.Injective (realEmbedding (V := V)) := by
  intro u₁ u₂ h
  exact congrArg Complexification.re h

end AddOperations

section ScalarOperations

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Complex scalar multiplication $(a + bi)(u + iv) = (au - bv) + i(av + bu)$. -/
instance : SMul ℂ (Complexification V) where
  smul c z := ⟨c.re • z.re - c.im • z.im, c.re • z.im + c.im • z.re⟩

@[simp]
lemma complexification_smul_re (c : ℂ) (z : Complexification V) :
    (c • z).re = c.re • z.re - c.im • z.im := rfl

@[simp]
lemma complexification_smul_im (c : ℂ) (z : Complexification V) :
    (c • z).im = c.re • z.im + c.im • z.re := rfl

-- Zone 4: Private Algebraic Helper Lemmas
/--
Verifies the real component of scalar multiplication associativity in `V`.
-/
private lemma helper_mul_smul_re (c d : ℂ) (u v : V) :
    (c * d).re • u - (c * d).im • v =
      c.re • (d.re • u - d.im • v) - c.im • (d.re • v + d.im • u) := by
  calc
    (c * d).re • u - (c * d).im • v
      = (c.re * d.re - c.im * d.im) • u - (c.re * d.im + c.im * d.re) • v := by
          simp [Complex.mul_re, Complex.mul_im]
    _ = ((c.re * d.re) • u - (c.im * d.im) • u) - ((c.re * d.im) • v + (c.im * d.re) • v) := by
          rw [sub_smul, add_smul]
    _ = (c.re • (d.re • u) - c.im • (d.im • u)) - (c.re • (d.im • v) + c.im • (d.re • v)) := by
          simp [mul_smul]
    _ = (c.re • (d.re • u) - c.re • (d.im • v)) - (c.im • (d.re • v) + c.im • (d.im • u)) := by
          abel
    _ = c.re • (d.re • u - d.im • v) - c.im • (d.re • v + d.im • u) := by
          rw [smul_sub, smul_add]

/--
Verifies the imaginary component of scalar multiplication associativity in `V`.
-/
private lemma helper_mul_smul_im (c d : ℂ) (u v : V) :
    (c * d).re • v + (c * d).im • u =
      c.re • (d.re • v + d.im • u) + c.im • (d.re • u - d.im • v) := by
  calc
    (c * d).re • v + (c * d).im • u
      = (c.re * d.re - c.im * d.im) • v + (c.re * d.im + c.im * d.re) • u := by
          simp [Complex.mul_re, Complex.mul_im]
    _ = ((c.re * d.re) • v - (c.im * d.im) • v) + ((c.re * d.im) • u + (c.im * d.re) • u) := by
          rw [sub_smul, add_smul]
    _ = (c.re • (d.re • v) - c.im • (d.im • v)) + (c.re • (d.im • u) + c.im • (d.re • u)) := by
          simp [mul_smul]
    _ = (c.re • (d.re • v) + c.re • (d.im • u)) + (c.im • (d.re • u) - c.im • (d.im • v)) := by
          abel
    _ = c.re • (d.re • v + d.im • u) + c.im • (d.re • u - d.im • v) := by
          rw [smul_add, smul_sub]

-- Zone 5: Primary Target Theorems and Instances
/--
Complex vector space (`Module ℂ`) structure on `Complexification V`.
-/
instance complexificationModuleComplex : Module ℂ (Complexification V) where
  one_smul z := by
    ext
    · simp [one_smul, zero_smul]
    · simp [one_smul, zero_smul]
  mul_smul c d z := by
    ext
    · exact helper_mul_smul_re c d z.re z.im
    · exact helper_mul_smul_im c d z.re z.im
  smul_zero c := by
    ext
    · simp [smul_zero]
    · simp [smul_zero]
  smul_add c z₁ z₂ := by
    ext
    · simp [smul_add]
      abel
    · simp [smul_add]
      abel
  add_smul c₁ c₂ z := by
    ext
    · simp [add_smul]
      abel
    · simp [add_smul]
      abel
  zero_smul z := by
    ext
    · simp [zero_smul]
    · simp [zero_smul]

/--
Shows that the canonical real embedding preserves real scalar multiplication
under the inclusion $\mathbb{R} \hookrightarrow \mathbb{C}$.
-/
theorem realEmbedding_smul (a : ℝ) (u : V) :
    realEmbedding (a • u) = (a : ℂ) • realEmbedding u := by
  ext
  · simp [realEmbedding]
  · simp [realEmbedding]

end ScalarOperations

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that `Complexification ℝ` is a non-degenerate complex vector space
with distinct elements $1 + i0 \neq 0 + i0$, and that the real embedding maps
distinct real elements to distinct elements of the complexification.
-/
lemma complexification_nondegenerate_witness :
    ∃ z₁ z₂ : Complexification ℝ,
      z₁ ≠ z₂ ∧
      realEmbedding (1 : ℝ) ≠ realEmbedding (0 : ℝ) := by
  refine ⟨⟨1, 0⟩, ⟨0, 0⟩, ?_, ?_⟩
  · intro h
    have hre : (1 : ℝ) = 0 := congrArg Complexification.re h
    norm_num at hre
  · intro h
    have hre : (1 : ℝ) = 0 := realEmbedding_injective h
    norm_num at hre

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.complexificationEquivProd' does not depend on any axioms
-/
#guard_msgs in
#print axioms complexificationEquivProd

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.complexificationAddCommGroup' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms complexificationAddCommGroup

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.complexificationModuleComplex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complexificationModuleComplex

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.realEmbedding_add' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms realEmbedding_add

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.realEmbedding_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms realEmbedding_smul

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.realEmbedding_injective' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms realEmbedding_injective

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.complexification_nondegenerate_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complexification_nondegenerate_witness

end QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2
