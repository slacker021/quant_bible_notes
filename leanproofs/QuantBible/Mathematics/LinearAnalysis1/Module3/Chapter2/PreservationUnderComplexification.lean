-- Zone 1: Targeted Imports
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 2
# Target: Propositions 1, 2, and 3: Linearity, Injectivity, and Surjectivity under Complexification
# Markdown Proof:
  [[Proof of Preservation of Linearity Injectivity and Surjectivity under Complexification]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Chapter 3 / Complexification (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses:
  `[AddCommGroup V]`, `[Module ℝ V]`, `[AddCommGroup W]`, `[Module ℝ W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter2

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
Represents the complexification `V_ℂ` of a real vector space `V`, whose elements
correspond to ordered pairs `(u, v) ∈ V × V` written formally as `u + iv`.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
Definition of Complexification of a Vector Space, DOI: `10.1007/978-3-031-41026-0`.
-/
@[ext]
structure Complexification (V : Type*) where
  /-- Real component `u` of `u + iv`. -/
  re : V
  /-- Imaginary component `v` of `u + iv`. -/
  im : V

namespace Complexification

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

instance : Zero (Complexification V) := ⟨⟨0, 0⟩⟩
instance : Add (Complexification V) := ⟨fun z₁ z₂ => ⟨z₁.re + z₂.re, z₁.im + z₂.im⟩⟩
instance : Neg (Complexification V) := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub (Complexification V) := ⟨fun z₁ z₂ => ⟨z₁.re - z₂.re, z₁.im - z₂.im⟩⟩
instance : SMul ℕ (Complexification V) := ⟨fun n z => ⟨n • z.re, n • z.im⟩⟩
instance : SMul ℤ (Complexification V) := ⟨fun n z => ⟨n • z.re, n • z.im⟩⟩

instance : AddCommGroup (Complexification V) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul := (· • ·)
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' n a := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _

instance : SMul ℂ (Complexification V) :=
  ⟨fun c z => ⟨c.re • z.re - c.im • z.im, c.re • z.im + c.im • z.re⟩⟩

instance : Module ℂ (Complexification V) where
  one_smul z := by
    ext
    · change (1 : ℝ) • z.re - (0 : ℝ) • z.im = z.re
      simp
    · change (1 : ℝ) • z.im + (0 : ℝ) • z.re = z.im
      simp
  mul_smul c₁ c₂ z := by
    ext
    · change (c₁.re * c₂.re - c₁.im * c₂.im) • z.re - (c₁.re * c₂.im + c₁.im * c₂.re) • z.im =
        c₁.re • (c₂.re • z.re - c₂.im • z.im) - c₁.im • (c₂.re • z.im + c₂.im • z.re)
      simp only [sub_smul, add_smul, smul_sub, smul_add, mul_smul]
      abel
    · change (c₁.re * c₂.re - c₁.im * c₂.im) • z.im + (c₁.re * c₂.im + c₁.im * c₂.re) • z.re =
        c₁.re • (c₂.re • z.im + c₂.im • z.re) + c₁.im • (c₂.re • z.re - c₂.im • z.im)
      simp only [sub_smul, add_smul, smul_sub, smul_add, mul_smul]
      abel
  smul_zero c := by
    ext
    · change c.re • (0 : V) - c.im • (0 : V) = 0
      simp
    · change c.re • (0 : V) + c.im • (0 : V) = 0
      simp
  smul_add c z₁ z₂ := by
    ext
    · change c.re • (z₁.re + z₂.re) - c.im • (z₁.im + z₂.im) =
        (c.re • z₁.re - c.im • z₁.im) + (c.re • z₂.re - c.im • z₂.im)
      simp only [smul_add]
      abel
    · change c.re • (z₁.im + z₂.im) + c.im • (z₁.re + z₂.re) =
        (c.re • z₁.im + c.im • z₁.re) + (c.re • z₂.im + c.im • z₂.re)
      simp only [smul_add]
      abel
  add_smul c₁ c₂ z := by
    ext
    · change (c₁.re + c₂.re) • z.re - (c₁.im + c₂.im) • z.im =
        (c₁.re • z.re - c₁.im • z.im) + (c₂.re • z.re - c₂.im • z.im)
      simp only [add_smul]
      abel
    · change (c₁.re + c₂.re) • z.im + (c₁.im + c₂.im) • z.re =
        (c₁.re • z.im + c₁.im • z.re) + (c₂.re • z.im + c₂.im • z.re)
      simp only [add_smul]
      abel
  zero_smul z := by
    ext
    · change (0 : ℝ) • z.re - (0 : ℝ) • z.im = 0
      simp
    · change (0 : ℝ) • z.im + (0 : ℝ) • z.re = 0
      simp

end Complexification

/--
Defines the complexification `T_ℂ` of a real-linear map `T : V →ₗ[ℝ] W` by
applying `T` componentwise to the real and imaginary parts.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
Definition of Complexification of an Operator, DOI: `10.1007/978-3-031-41026-0`.
-/
def complexifyMap {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (T : V →ₗ[ℝ] W) : Complexification V →ₗ[ℂ] Complexification W where
  toFun z := ⟨T z.re, T z.im⟩
  map_add' z₁ z₂ := by
    ext
    · exact T.map_add z₁.re z₂.re
    · exact T.map_add z₁.im z₂.im
  map_smul' c z := by
    ext
    · change T (c.re • z.re - c.im • z.im) = c.re • T z.re - c.im • T z.im
      rw [T.map_sub, T.map_smul, T.map_smul]
    · change T (c.re • z.im + c.im • z.re) = c.re • T z.im + c.im • T z.re
      rw [T.map_add, T.map_smul, T.map_smul]

/--
Verifies that `complexifyMap` reduces to the identity map on `Complexification V`
when applied to the real identity map.
-/
lemma complexify_map_id_bridge {V : Type*} [AddCommGroup V] [Module ℝ V]
    (z : Complexification V) :
    complexifyMap (LinearMap.id : V →ₗ[ℝ] V) z = z := by
  rfl

-- Zone 5: Primary Target Theorems
section Propositions

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/--
Proposition 1: The complexified map `T_ℂ` is complex-linear, satisfying both
additivity and complex homogeneity.
-/
theorem proposition_1 (T : V →ₗ[ℝ] W) :
    (∀ z₁ z₂ : Complexification V,
      complexifyMap T (z₁ + z₂) = complexifyMap T z₁ + complexifyMap T z₂) ∧
    (∀ (c : ℂ) (z : Complexification V),
      complexifyMap T (c • z) = c • complexifyMap T z) := by
  constructor
  · intro z₁ z₂
    exact (complexifyMap T).map_add z₁ z₂
  · intro c z
    exact (complexifyMap T).map_smul c z

/--
Proposition 2: The complexified map `T_ℂ` is injective if and only if `T` is
injective.
-/
theorem proposition_2 (T : V →ₗ[ℝ] W) :
    Function.Injective (complexifyMap T) ↔ Function.Injective T := by
  constructor
  · -- Forward direction: T_ℂ injective implies T injective.
    intro h_inj u₁ u₂ h_eq
    have h_pair : complexifyMap T ⟨u₁, 0⟩ = complexifyMap T ⟨u₂, 0⟩ := by
      ext
      · exact h_eq
      · rfl
    have h_arg : (⟨u₁, 0⟩ : Complexification V) = ⟨u₂, 0⟩ := h_inj h_pair
    exact congrArg Complexification.re h_arg
  · -- Converse direction: T injective implies T_ℂ injective.
    intro h_inj z₁ z₂ h_eq
    have h_re : T z₁.re = T z₂.re := congrArg Complexification.re h_eq
    have h_im : T z₁.im = T z₂.im := congrArg Complexification.im h_eq
    ext
    · exact h_inj h_re
    · exact h_inj h_im

/--
Proposition 3: The range of `T_ℂ` equals `W_ℂ` if and only if the range of `T`
equals `W`.
-/
theorem proposition_3 (T : V →ₗ[ℝ] W) :
    LinearMap.range (complexifyMap T) = ⊤ ↔ LinearMap.range T = ⊤ := by
  constructor
  · -- Forward direction: range T_ℂ = W_ℂ implies range T = W.
    intro h_range
    ext w
    constructor
    · intro _; trivial
    · intro _
      have h_mem : (⟨w, 0⟩ : Complexification W) ∈ LinearMap.range (complexifyMap T) := by
        rw [h_range]
        trivial
      obtain ⟨z, hz⟩ := h_mem
      refine ⟨z.re, ?_⟩
      exact congrArg Complexification.re hz
  · -- Converse direction: range T = W implies range T_ℂ = W_ℂ.
    intro h_range
    ext y
    constructor
    · intro _; trivial
    · intro _
      have h_re_mem : y.re ∈ LinearMap.range T := by
        rw [h_range]
        trivial
      have h_im_mem : y.im ∈ LinearMap.range T := by
        rw [h_range]
        trivial
      obtain ⟨u, hu⟩ := h_re_mem
      obtain ⟨v, hv⟩ := h_im_mem
      refine ⟨⟨u, v⟩, ?_⟩
      ext
      · exact hu
      · exact hv

end Propositions

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that `V = W = ℝ` with `T = LinearMap.id` supplies a non-degenerate
witness satisfying the conclusions of Propositions 1, 2, and 3 simultaneously.
-/
lemma preservation_under_complexification_witness :
    ∃ (T : ℝ →ₗ[ℝ] ℝ),
      Function.Injective (complexifyMap T) ∧
      LinearMap.range (complexifyMap T) = ⊤ ∧
      (∃ z₁ z₂ : Complexification ℝ, z₁ ≠ z₂) := by
  refine ⟨LinearMap.id, ?_, ?_, ?_⟩
  · exact (proposition_2 (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).mpr Function.injective_id
  · exact (proposition_3 (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).mpr LinearMap.range_id
  · refine ⟨⟨0, 0⟩, ⟨1, 0⟩, ?_⟩
    intro h_eq
    have h_re : (0 : ℝ) = 1 := congrArg Complexification.re h_eq
    norm_num at h_re

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.complexify_map_id_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complexify_map_id_bridge

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.proposition_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms proposition_1

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.proposition_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms proposition_2

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.proposition_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms proposition_3

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.preservation_under_complexification_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms preservation_under_complexification_witness

end QuantBible.LinearAnalysis1.Module3.Chapter2
