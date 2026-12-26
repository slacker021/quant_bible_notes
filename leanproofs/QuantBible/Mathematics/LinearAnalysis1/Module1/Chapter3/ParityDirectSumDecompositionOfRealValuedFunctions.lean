-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Linear Analysis 1 / Module 1 - Formal Vector Spaces
# Chapter: Chapter 3
# Target: Propositions 1 and 2: Parity Direct-Sum Decomposition of Real-Valued Functions
# Markdown Proof: [[Proof of Parity Direct-Sum Decomposition of Real-Valued Functions]]
# Primary Source: Linear Analysis 1, Module 1, Chapter 3 (Quant's Bible)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The function space `ℝ → ℝ` carries the canonical `AddCommGroup` and `Module ℝ`
  instances from Mathlib. Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module1.Chapter3

-- Zone 3: Canonical Definitions
/--
Defines the subspace of even real-valued functions on `ℝ`, whose carrier is
`{f : ℝ → ℝ | ∀ x : ℝ, f (-x) = f x}`.
-/
def evenSubspace : Submodule ℝ (ℝ → ℝ) where
  carrier := {f : ℝ → ℝ | ∀ x : ℝ, f (-x) = f x}
  zero_mem' := by
    intro x
    rfl
  add_mem' := by
    intro f g hf hg x
    calc
      (f + g) (-x) = f (-x) + g (-x) := rfl
      _ = f x + g x := by rw [hf x, hg x]
      _ = (f + g) x := rfl
  smul_mem' := by
    intro a f hf x
    calc
      (a • f) (-x) = a * f (-x) := rfl
      _ = a * f x := by rw [hf x]
      _ = (a • f) x := rfl

/--
Defines the subspace of odd real-valued functions on `ℝ`, whose carrier is
`{f : ℝ → ℝ | ∀ x : ℝ, f (-x) = -f x}`.
-/
def oddSubspace : Submodule ℝ (ℝ → ℝ) where
  carrier := {f : ℝ → ℝ | ∀ x : ℝ, f (-x) = -f x}
  zero_mem' := by
    intro x
    simp
  add_mem' := by
    intro f g hf hg x
    calc
      (f + g) (-x) = f (-x) + g (-x) := rfl
      _ = (-f x) + (-g x) := by rw [hf x, hg x]
      _ = -(f x + g x) := by ring
      _ = -(f + g) x := rfl
  smul_mem' := by
    intro a f hf x
    calc
      (a • f) (-x) = a * f (-x) := rfl
      _ = a * (-f x) := by rw [hf x]
      _ = -(a * f x) := by ring
      _ = -(a • f) x := rfl

-- Zone 4: Proposition 1 (Subspace Verification)
section Proposition1

/--
Verifies membership of the even part `x ↦ (f x + f (-x)) / 2` in `evenSubspace`.
-/
private lemma even_part_mem (f : ℝ → ℝ) :
    (fun x : ℝ => (f x + f (-x)) / 2) ∈ evenSubspace := by
  intro x
  have h_neg : -(-x) = x := neg_neg x
  calc
    (f (-x) + f (-(-x))) / 2 = (f (-x) + f x) / 2 := by rw [h_neg]
    _ = (f x + f (-x)) / 2 := by ring

/--
Verifies membership of the odd part `x ↦ (f x - f (-x)) / 2` in `oddSubspace`.
-/
private lemma odd_part_mem (f : ℝ → ℝ) :
    (fun x : ℝ => (f x - f (-x)) / 2) ∈ oddSubspace := by
  intro x
  have h_neg : -(-x) = x := neg_neg x
  calc
    (f (-x) - f (-(-x))) / 2 = (f (-x) - f x) / 2 := by rw [h_neg]
    _ = -((f x - f (-x)) / 2) := by ring

/--
Confirms that the even and odd subsets satisfy the three subspace conditions:
containing the zero function, closure under addition, and closure under scalar
multiplication.
-/
theorem parity_subspaces_criterion :
    (0 : ℝ → ℝ) ∈ evenSubspace ∧
    (∀ f g, f ∈ evenSubspace → g ∈ evenSubspace → f + g ∈ evenSubspace) ∧
    (∀ (a : ℝ) f, f ∈ evenSubspace → a • f ∈ evenSubspace) ∧
    (0 : ℝ → ℝ) ∈ oddSubspace ∧
    (∀ f g, f ∈ oddSubspace → g ∈ oddSubspace → f + g ∈ oddSubspace) ∧
    (∀ (a : ℝ) f, f ∈ oddSubspace → a • f ∈ oddSubspace) := by
  refine ⟨evenSubspace.zero_mem, ?_, ?_, oddSubspace.zero_mem, ?_, ?_⟩
  · intro f g hf hg
    exact evenSubspace.add_mem hf hg
  · intro a f hf
    exact evenSubspace.smul_mem a hf
  · intro f g hf hg
    exact oddSubspace.add_mem hf hg
  · intro a f hf
    exact oddSubspace.smul_mem a hf

/--
Certifies that both `evenSubspace` and `oddSubspace` are non-empty and contain
non-constant functions (`x ↦ x ^ 2` and `x ↦ x`, respectively).
-/
lemma parity_subspaces_witness :
    (∃ f ∈ evenSubspace, ∃ x₁ x₂ : ℝ, f x₁ ≠ f x₂) ∧
    (∃ g ∈ oddSubspace, ∃ x₁ x₂ : ℝ, g x₁ ≠ g x₂) := by
  constructor
  · refine ⟨fun x : ℝ => x ^ 2, ?_, 0, 1, by norm_num⟩
    intro x
    ring
  · refine ⟨fun x : ℝ => x, ?_, 0, 1, by norm_num⟩
    intro x
    rfl

end Proposition1

-- Zone 5: Proposition 2 (Direct-Sum Decomposition)
section Proposition2

/--
Establishes that every real-valued function on `ℝ` is the sum of an even
function and an odd function, so `evenSubspace ⊔ oddSubspace = ⊤`.
-/
theorem parity_sum_eq_top :
    evenSubspace ⊔ oddSubspace = ⊤ := by
  refine le_antisymm le_top ?_
  intro f _
  have h_two : (2 : ℝ) ≠ 0 := by norm_num
  let f_e : ℝ → ℝ := fun x => (f x + f (-x)) / 2
  let f_o : ℝ → ℝ := fun x => (f x - f (-x)) / 2
  have h_fe : f_e ∈ evenSubspace := even_part_mem f
  have h_fo : f_o ∈ oddSubspace := odd_part_mem f
  have h_sum : f_e + f_o = f := by
    funext x
    calc
      f_e x + f_o x = (f x + f (-x)) / 2 + (f x - f (-x)) / 2 := rfl
      _ = (2 * f x) / 2 := by ring
      _ = f x := mul_div_cancel_left₀ (f x) h_two
  rw [← h_sum]
  exact Submodule.add_mem_sup h_fe h_fo

/--
Establishes that the only function that is both even and odd is the zero
function, so `evenSubspace ⊓ oddSubspace = ⊥`.
-/
theorem parity_inf_eq_bot :
    evenSubspace ⊓ oddSubspace = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro f hf
  rcases hf with ⟨h_even, h_odd⟩
  rw [Submodule.mem_bot]
  funext x
  have h_two : (2 : ℝ) ≠ 0 := by norm_num
  have h_eq : f x = -f x := by
    calc
      f x = f (-x) := (h_even x).symm
      _ = -f x := h_odd x
  have h_double_zero : (2 : ℝ) * f x = 0 := by
    calc
      (2 : ℝ) * f x = f x + f x := by ring
      _ = (-f x) + f x := by rw [← h_eq]
      _ = 0 := neg_add_cancel (f x)
  exact (mul_eq_zero.mp h_double_zero).resolve_left h_two

/--
Establishes the parity direct-sum decomposition `ℝ^ℝ = V_e ⊕ V_o`, expressed
as `IsCompl evenSubspace oddSubspace`.
-/
theorem parity_direct_sum_decomposition :
    IsCompl evenSubspace oddSubspace := by
  exact ⟨disjoint_iff.mpr parity_inf_eq_bot, codisjoint_iff.mpr parity_sum_eq_top⟩

end Proposition2

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module1.Chapter3.parity_subspaces_criterion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms parity_subspaces_criterion

/--
info: 'QuantBible.LinearAnalysis1.Module1.Chapter3.parity_subspaces_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms parity_subspaces_witness

/--
info: 'QuantBible.LinearAnalysis1.Module1.Chapter3.parity_sum_eq_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms parity_sum_eq_top

/--
info: 'QuantBible.LinearAnalysis1.Module1.Chapter3.parity_inf_eq_bot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms parity_inf_eq_bot

/--
info: 'QuantBible.LinearAnalysis1.Module1.Chapter3.parity_direct_sum_decomposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms parity_direct_sum_decomposition

end QuantBible.LinearAnalysis1.Module1.Chapter3
