-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Prod
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1 (Module 1 - Formal Vector Spaces)
# Chapter: Chapter 3
# Target: Theorem: Intersection Criterion for Direct Sums of Two Subspaces
# Markdown Proof: [[Proof of Intersection Criterion for Direct Sums of Two Subspaces]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Proposition 1.46
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The direct-sum hypothesis is expressed via its equivalent zero-representation
  criterion for two subspaces (`∀ u ∈ U, ∀ w ∈ W, u + w = 0 → u = 0 ∧ w = 0`), and
  the intersection condition $U \cap W = \{0_V\}$ is expressed canonically as
  `U ⊓ W = ⊥`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, and
  `[Module F V]`, generalizing $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ to an
  arbitrary field.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module1.Chapter3

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that the sum of two subspaces `U` and `W` of a vector space `V` over a
field `F` satisfies the zero-representation criterion for a direct sum if and only if
their intersection is trivial (`U ⊓ W = ⊥`).
-/
theorem intersection_criterion_for_direct_sums
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (U W : Submodule F V) :
    (∀ u ∈ U, ∀ w ∈ W, u + w = 0 → u = 0 ∧ w = 0) ↔ U ⊓ W = ⊥ := by
  constructor
  · -- Forward direction: zero-representation criterion implies trivial intersection.
    intro h_direct
    rw [eq_bot_iff]
    intro v hv
    -- Milestone 1: Extract membership of `v` in `U` and `W`.
    have hvU : v ∈ U := hv.1
    have hvW : v ∈ W := hv.2
    -- Milestone 2: Because `W` is a subspace, `-v` lies in `W`.
    have h_neg_vW : -v ∈ W := W.neg_mem hvW
    -- Milestone 3: Write `0` as `v + (-v)` and invoke the zero-representation criterion.
    have h_sum_zero : v + (-v) = 0 := add_neg_cancel v
    have h_zero_pair : v = 0 ∧ -v = 0 := h_direct v hvU (-v) h_neg_vW h_sum_zero
    exact (Submodule.mem_bot F).mpr h_zero_pair.1
  · -- Converse direction: trivial intersection implies zero-representation criterion.
    intro h_inter u hu w hw h_sum
    -- Milestone 1: Add `-w` to both sides of `u + w = 0` to obtain `u = -w`.
    have h_eq_neg : u = -w := by
      calc
        u = u + 0 := (add_zero u).symm
        _ = u + (w + (-w)) := by rw [add_neg_cancel w]
        _ = u + w + (-w) := (add_assoc u w (-w)).symm
        _ = 0 + (-w) := by rw [h_sum]
        _ = -w := zero_add (-w)
    -- Milestone 2: Because `W` is a subspace, `-w` lies in `W`, hence `u ∈ U ⊓ W`.
    have h_neg_wW : -w ∈ W := W.neg_mem hw
    have huW : u ∈ W := by
      rw [h_eq_neg]
      exact h_neg_wW
    have hu_inter : u ∈ U ⊓ W := ⟨hu, huW⟩
    -- Milestone 3: Trivial intersection forces `u = 0`.
    have hu_zero : u = 0 := by
      rw [h_inter] at hu_inter
      exact (Submodule.mem_bot F).mp hu_inter
    -- Milestone 4: Substitute `u = 0` back into `u + w = 0` to force `w = 0`.
    have hw_zero : w = 0 := by
      calc
        w = 0 + w := (zero_add w).symm
        _ = u + w := by rw [hu_zero]
        _ = 0 := h_sum
    exact ⟨hu_zero, hw_zero⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the coordinate axes in `ℝ × ℝ` form a non-degenerate witness
satisfying all hypotheses of `intersection_criterion_for_direct_sums` simultaneously,
with both subspaces containing non-zero vectors.
-/
lemma intersection_criterion_for_direct_sums_witness :
    ∃ (U W : Submodule ℝ (ℝ × ℝ)),
      (∀ u ∈ U, ∀ w ∈ W, u + w = 0 → u = 0 ∧ w = 0) ∧
      U ⊓ W = ⊥ ∧
      (∃ u ∈ U, u ≠ 0) ∧
      (∃ w ∈ W, w ≠ 0) := by
  let U : Submodule ℝ (ℝ × ℝ) :=
    { carrier := {p : ℝ × ℝ | p.2 = 0}
      add_mem' := fun {a b} ha hb => by
        change a.2 + b.2 = 0
        rw [show a.2 = 0 from ha, show b.2 = 0 from hb, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c {a} ha => by
        change c * a.2 = 0
        rw [show a.2 = 0 from ha, mul_zero] }
  let W : Submodule ℝ (ℝ × ℝ) :=
    { carrier := {p : ℝ × ℝ | p.1 = 0}
      add_mem' := fun {a b} ha hb => by
        change a.1 + b.1 = 0
        rw [show a.1 = 0 from ha, show b.1 = 0 from hb, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c {a} ha => by
        change c * a.1 = 0
        rw [show a.1 = 0 from ha, mul_zero] }
  refine ⟨U, W, ?_, ?_, ?_, ?_⟩
  · intro u hu w hw h_sum
    have hu1 : u.1 = 0 := by
      have hfst : u.1 + w.1 = 0 := congrArg Prod.fst h_sum
      have hw1 : w.1 = 0 := hw
      simpa [hw1] using hfst
    have hw2 : w.2 = 0 := by
      have hsnd : u.2 + w.2 = 0 := congrArg Prod.snd h_sum
      have hu2 : u.2 = 0 := hu
      simpa [hu2] using hsnd
    exact ⟨Prod.ext hu1 hu, Prod.ext hw hw2⟩
  · rw [eq_bot_iff]
    intro v hv
    exact (Submodule.mem_bot ℝ).mpr (Prod.ext hv.2 hv.1)
  · refine ⟨((1 : ℝ), (0 : ℝ)), rfl, ?_⟩
    intro h
    have h1 : (1 : ℝ) = 0 := congrArg Prod.fst h
    norm_num at h1
  · refine ⟨((0 : ℝ), (1 : ℝ)), rfl, ?_⟩
    intro h
    have h1 : (1 : ℝ) = 0 := congrArg Prod.snd h
    norm_num at h1

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.LinearAnalysis1.Module1.Chapter3.intersection_criterion_for_direct_sums' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms intersection_criterion_for_direct_sums

/--
info: 'QuantBible.LinearAnalysis1.Module1.Chapter3.intersection_criterion_for_direct_sums_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms intersection_criterion_for_direct_sums_witness

end QuantBible.LinearAnalysis1.Module1.Chapter3
