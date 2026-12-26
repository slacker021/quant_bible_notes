-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1 (Module 2 - Finite-Dimensional Vector Spaces)
# Chapter: Chapter 1
# Target: Theorem: Span is the Smallest Containing Subspace
# Markdown Proof: [[Proof that Span is the Smallest Containing Subspace]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Section 2.A, Theorem 2.6 (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `ℝ` and `ℂ` to any `[Field 𝔽]` to state the
  result at the highest valid coordinate-free abstraction. Additional Lean-only
  technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
Constructs the carrier set of the linear span of a finite list `v : Fin m → V`
in a vector space `V` over `𝔽`:
`{ u ∈ V | ∃ a : Fin m → 𝔽, ∑ k, a k • v k = u }`.
When `m = 0`, the empty sum evaluates to `0`, recovering `{0}`.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
Definition 2.4 (Span), ISBN: `978-3-031-41025-3`.
-/
def spanCarrier
    (𝔽 : Type*) [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {m : ℕ}
    (v : Fin m → V) : Set V :=
  { u : V | ∃ a : Fin m → 𝔽, (∑ k : Fin m, a k • v k) = u }

/--
Verifies that `spanCarrier 𝔽 v` satisfies the subspace criterion (zero membership,
closure under addition, and closure under scalar multiplication) and therefore
forms a `Submodule 𝔽 V`.
-/
def spanSubmodule
    (𝔽 : Type*) [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {m : ℕ}
    (v : Fin m → V) : Submodule 𝔽 V where
  carrier := spanCarrier 𝔽 v
  zero_mem' := by
    refine ⟨fun _ => 0, ?_⟩
    simp
  add_mem' := by
    intro u w hu hw
    rcases hu with ⟨a, ha⟩
    rcases hw with ⟨b, hb⟩
    refine ⟨fun k => a k + b k, ?_⟩
    calc
      ∑ k : Fin m, (a k + b k) • v k
          = ∑ k : Fin m, (a k • v k + b k • v k) := by
              congr 1
              ext k
              exact add_smul (a k) (b k) (v k)
      _ = (∑ k : Fin m, a k • v k) + (∑ k : Fin m, b k • v k) := by
              exact Finset.sum_add_distrib
      _ = u + w := by
              rw [ha, hb]
  smul_mem' := by
    intro c u hu
    rcases hu with ⟨a, ha⟩
    refine ⟨fun k => c * a k, ?_⟩
    calc
      ∑ k : Fin m, (c * a k) • v k
          = ∑ k : Fin m, c • (a k • v k) := by
              congr 1
              ext k
              exact mul_smul c (a k) (v k)
      _ = c • (∑ k : Fin m, a k • v k) := by
              exact (Finset.smul_sum).symm
      _ = c • u := by
              rw [ha]

/--
Verifies the boundary case `m = 0`: the span of the empty list equals the zero
subspace `⊥ = {0}`.
-/
lemma span_empty_eq_bot
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (v : Fin 0 → V) :
    spanSubmodule 𝔽 v = ⊥ := by
  ext u
  constructor
  · intro hu
    rcases hu with ⟨a, ha⟩
    have h_zero : u = 0 := by
      simpa using ha.symm
    simp [h_zero]
  · intro hu
    have h_zero : u = 0 := by simpa using hu
    rw [h_zero]
    exact (spanSubmodule 𝔽 v).zero_mem

/--
Verifies that `spanSubmodule 𝔽 v` agrees with Mathlib's canonical
`Submodule.span 𝔽 (Set.range v)`.
-/
lemma span_submodule_eq_submodule_span
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {m : ℕ}
    (v : Fin m → V) :
    spanSubmodule 𝔽 v = Submodule.span 𝔽 (Set.range v) := by
  apply le_antisymm
  · intro u hu
    rcases hu with ⟨a, ha⟩
    rw [← ha]
    apply Submodule.sum_mem
    intro k _
    exact Submodule.smul_mem _ (a k) (Submodule.subset_span ⟨k, rfl⟩)
  · apply Submodule.span_le.mpr
    intro u hu
    rcases hu with ⟨j, rfl⟩
    classical
    refine ⟨fun k => if k = j then (1 : 𝔽) else 0, ?_⟩
    simp [Finset.sum_ite_eq']

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows by induction on the index finset that a finite sum of vectors each
belonging to a subspace `W` belongs to `W`.
-/
private lemma finset_sum_mem_submodule
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (W : Submodule 𝔽 V)
    {ι : Type*}
    (s : Finset ι)
    (w : ι → V)
    (h_mem : ∀ k ∈ s, w k ∈ W) :
    (∑ k ∈ s, w k) ∈ W := by
  exact W.sum_mem h_mem

-- Zone 5: Primary Target Theorem
/--
Establishes that for any non-negative integer `m` and any finite list
`v : Fin m → V` in a vector space `V` over a field `𝔽`, `spanSubmodule v` is a
subspace of `V` that contains every vector `v j` and is contained in every
subspace `W` of `V` containing all `v k`.
-/
theorem span_is_smallest_containing_subspace
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (m : ℕ)
    (v : Fin m → V) :
    (∀ j : Fin m, v j ∈ spanSubmodule 𝔽 v) ∧
    (∀ W : Submodule 𝔽 V, (∀ k : Fin m, v k ∈ W) → spanSubmodule 𝔽 v ≤ W) := by
  constructor
  · -- Containment of each generating vector `v j ∈ spanSubmodule v`.
    intro j
    classical
    refine ⟨fun k => if k = j then (1 : 𝔽) else 0, ?_⟩
    simp [Finset.sum_ite_eq']
  · -- Minimality among containing subspaces.
    intro W h_mem u hu
    rcases hu with ⟨a, ha⟩
    have h_scaled_in_W : ∀ k ∈ (Finset.univ : Finset (Fin m)), a k • v k ∈ W := by
      intro k _
      exact W.smul_mem (a k) (h_mem k)
    have h_sum_in_W : (∑ k : Fin m, a k • v k) ∈ W :=
      finset_sum_mem_submodule W Finset.univ (fun k => a k • v k) h_scaled_in_W
    rwa [ha] at h_sum_in_W

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses are jointly satisfiable by the standard basis
`v₁ = (1, 0)`, `v₂ = (0, 1)` in `ℝ²` with ambient subspace `W = ⊤`, yielding a
non-trivial span.
-/
lemma span_is_smallest_containing_subspace_witness :
    ∃ (m : ℕ) (v : Fin m → (Fin 2 → ℝ)) (W : Submodule ℝ (Fin 2 → ℝ)),
      0 < m ∧
      (∀ k : Fin m, v k ∈ W) ∧
      (spanSubmodule ℝ v : Set (Fin 2 → ℝ)).Nonempty ∧
      (∃ x ∈ spanSubmodule ℝ v, ∃ y ∈ spanSubmodule ℝ v, x ≠ y) := by
  let v : Fin 2 → (Fin 2 → ℝ) := fun k i =>
    if k = i then (1 : ℝ) else 0
  refine ⟨2, v, ⊤, by norm_num, fun _ => trivial, ?_, ?_⟩
  · exact ⟨0, (spanSubmodule ℝ v).zero_mem⟩
  · refine ⟨0, (spanSubmodule ℝ v).zero_mem, v 0, ?_, ?_⟩
    · exact (span_is_smallest_containing_subspace 2 v).1 0
    · intro h_eq
      have h0 : (0 : ℝ) = (v 0) 0 := congrFun h_eq 0
      simp [v] at h0

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.span_empty_eq_bot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms span_empty_eq_bot

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.span_submodule_eq_submodule_span' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms span_submodule_eq_submodule_span

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.span_is_smallest_containing_subspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms span_is_smallest_containing_subspace

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.span_is_smallest_containing_subspace_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms span_is_smallest_containing_subspace_witness

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1
