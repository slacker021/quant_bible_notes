import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic

/-!
# Vector Space Structure of Function Spaces

Formalization of:
`Proof of Vector Space Structure of Function Spaces.md` (Linear Analysis 1, Module 1, Chapter 2).

Let `𝔽` be a field (in particular `ℝ` or `ℂ`), `S` a non-empty type, and `V` a vector space
over `𝔽`. We show that the function space `S → V` carries a vector space structure over `𝔽`
under pointwise addition and pointwise scalar multiplication, verify each axiom explicitly from
the corresponding axiom in `V`, prove non-emptiness and non-degeneracy (when `V` is nontrivial),
and specialize to `S → 𝔽` and the sequence space `ℕ → 𝔽`.
-/

namespace QuantBible.LinearAnalysis1.Module1.Chapter2

section GeneralFunctionSpace

variable {𝔽 : Type*} [Field 𝔽] {S : Type*} {V : Type*} [AddCommGroup V] [Module 𝔽 V]

/-- Non-emptiness of `S → V` witnessed by the constant zero function `fun _ => 0`. -/
theorem function_space_nonempty : Nonempty (S → V) :=
  ⟨fun _ => 0⟩

/-- Pointwise addition on `S → V` is well-defined and agrees with Mathlib's `Pi.add`. -/
@[simp] theorem pointwise_add_apply (f g : S → V) (x : S) : (f + g) x = f x + g x := rfl

/-- Pointwise scalar multiplication on `S → V` agrees with Mathlib's `Pi.smul`. -/
@[simp] theorem pointwise_smul_apply (a : 𝔽) (f : S → V) (x : S) : (a • f) x = a • f x := rfl

/-- Pointwise zero function on `S → V`. -/
@[simp] theorem pointwise_zero_apply (x : S) : (0 : S → V) x = 0 := rfl

/-- Pointwise negation on `S → V`. -/
@[simp] theorem pointwise_neg_apply (f : S → V) (x : S) : (-f) x = -f x := rfl

/-- 1. Commutativity of pointwise addition: `f + g = g + f`. -/
theorem function_space_add_comm (f g : S → V) : f + g = g + f := by
  funext x
  exact add_comm (f x) (g x)

/-- 2a. Associativity of pointwise addition: `(f + g) + h = f + (g + h)`. -/
theorem function_space_add_assoc (f g h : S → V) : (f + g) + h = f + (g + h) := by
  funext x
  exact add_assoc (f x) (g x) (h x)

/-- 2b. Associativity of pointwise scalar multiplication: `(a * b) • f = a • (b • f)`. -/
theorem function_space_mul_smul (a b : 𝔽) (f : S → V) : (a * b) • f = a • (b • f) := by
  funext x
  exact mul_smul a b (f x)

/-- 3. Additive identity: `f + 0 = f`. -/
theorem function_space_add_zero (f : S → V) : f + 0 = f := by
  funext x
  exact add_zero (f x)

/-- 4. Additive inverse: `f + (-f) = 0`. -/
theorem function_space_add_neg_cancel (f : S → V) : f + (-f) = 0 := by
  funext x
  exact add_neg_cancel (f x)

/-- 5. Multiplicative identity: `1 • f = f`. -/
theorem function_space_one_smul (f : S → V) : (1 : 𝔽) • f = f := by
  funext x
  exact one_smul 𝔽 (f x)

/-- 6a. Distributivity over vector addition: `a • (f + g) = a • f + a • g`. -/
theorem function_space_smul_add (a : 𝔽) (f g : S → V) : a • (f + g) = a • f + a • g := by
  funext x
  exact smul_add a (f x) (g x)

/-- 6b. Distributivity over scalar addition: `(a + b) • f = a • f + b • f`. -/
theorem function_space_add_smul (a b : 𝔽) (f : S → V) : (a + b) • f = a • f + b • f := by
  funext x
  exact add_smul a b (f x)

/-- Non-degeneracy: if `S` is non-empty and `V` has a nonzero vector `v₀`, then the constant
function `fun _ => v₀` is distinct from the zero function `0 : S → V`. -/
theorem function_space_nontrivial [Nonempty S] [Nontrivial V] :
    ∃ f : S → V, f ≠ 0 := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  refine ⟨fun _ => v₀, ?_⟩
  intro h
  have hs : v₀ = 0 := congrFun h s₀
  exact hv₀ hs

/-- `S → V` forms a vector space (`AddCommGroup` + `Module 𝔽`) under pointwise operations. -/
theorem vectorSpaceStructureOfFunctionSpaces :
    Nonempty (AddCommGroup (S → V)) ∧ Nonempty (Module 𝔽 (S → V)) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩⟩

end GeneralFunctionSpace

section Specializations

/-- Specialization to scalar-valued function spaces `S → 𝔽`. -/
theorem scalar_function_space_module (𝔽 : Type*) [Field 𝔽] (S : Type*) :
    Nonempty (AddCommGroup (S → 𝔽)) ∧ Nonempty (Module 𝔽 (S → 𝔽)) :=
  vectorSpaceStructureOfFunctionSpaces

/-- Specialization to the sequence space `ℕ → 𝔽` (representing `𝔽^∞`). -/
theorem sequence_space_module (𝔽 : Type*) [Field 𝔽] :
    Nonempty (AddCommGroup (ℕ → 𝔽)) ∧ Nonempty (Module 𝔽 (ℕ → 𝔽)) :=
  vectorSpaceStructureOfFunctionSpaces

/-- Concrete witness: `ℕ → ℝ` is a nontrivial real vector space. -/
theorem witness_real_sequence_space_nontrivial : ∃ f : ℕ → ℝ, f ≠ 0 :=
  function_space_nontrivial

/-- Concrete witness: `ℕ → ℂ` is a nontrivial complex vector space. -/
theorem witness_complex_sequence_space_nontrivial : ∃ f : ℕ → ℂ, f ≠ 0 :=
  function_space_nontrivial

end Specializations

end QuantBible.LinearAnalysis1.Module1.Chapter2
