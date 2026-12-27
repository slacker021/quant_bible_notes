-- Zone 1: Targeted Imports
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 / Chapter 5 - Products and Quotients of Vector Spaces
# Target: Product-Space Characterization of Direct Sums
# Markdown Proof: [[Proof of Product-Space Characterization of Direct Sums]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 3E
#   (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized to any `[Field 𝔽]` (covering both `ℝ` and `ℂ`),
  the product `V_1 × ⋯ × V_m` is represented as `∀ k : Fin m, U k`, and the sum
  subspace `V_1 + ⋯ + V_m` is represented as the submodule supremum `⨆ k : Fin m, U k`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, and
  `[Module 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter5

section ProductSpaceDirectSums

/--
Defines the canonical linear map `Γ : (∀ k : Fin m, U k) →ₗ[𝔽] (⨆ k : Fin m, U k)`
sending a tuple `(v_0, ..., v_{m-1})` of elements in the subspaces `U k` to their sum
`∑ k, v_k` in `⨆ k : Fin m, U k`.
-/
def directSumMap
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {m : ℕ}
    (U : Fin m → Submodule 𝔽 V) :
    (∀ k : Fin m, U k) →ₗ[𝔽] ↥(⨆ k : Fin m, U k) where
  toFun v :=
    ⟨∑ k : Fin m, (v k : V),
      Submodule.sum_mem _ fun k _ => Submodule.mem_iSup_of_mem k (v k).property⟩
  map_add' u v := by
    apply Subtype.ext
    change ∑ k : Fin m, ((u k : V) + (v k : V)) =
      (∑ k : Fin m, (u k : V)) + (∑ k : Fin m, (v k : V))
    exact Finset.sum_add_distrib
  map_smul' a v := by
    apply Subtype.ext
    change ∑ k : Fin m, a • (v k : V) = a • ∑ k : Fin m, (v k : V)
    exact (Finset.smul_sum).symm

/--
Verifies that `directSumMap` acts as the identity inclusion on a single subspace (`m = 1`).
-/
lemma direct_sum_map_bridge
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (U : Fin 1 → Submodule 𝔽 V)
    (v : ∀ k : Fin 1, U k) :
    (directSumMap U v : V) = (v 0 : V) := by
  change ∑ k : Fin 1, (v k : V) = (v 0 : V)
  exact Fin.sum_univ_one (fun k => (v k : V))

/--
For a positive integer `m` and subspaces `U 0, ..., U (m - 1)` of a vector space `V`
over a field `𝔽`, the summation map `directSumMap U` is surjective; the zero-representation
criterion for direct sums holds if and only if `directSumMap U` is injective; and
`directSumMap U` is injective if and only if it is bijective.
-/
theorem product_space_direct_sums
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {m : ℕ} (hm : 0 < m)
    (U : Fin m → Submodule 𝔽 V) :
    Function.Surjective (directSumMap U) ∧
    ((∀ v : ∀ k : Fin m, U k, ∑ k : Fin m, (v k : V) = 0 → v = 0) ↔
      Function.Injective (directSumMap U)) ∧
    (Function.Injective (directSumMap U) ↔ Function.Bijective (directSumMap U)) := by
  have _ : 0 < m := hm
  -- Milestone 1: Surjectivity of `directSumMap U` onto `⨆ k, U k`.
  have h_surj : Function.Surjective (directSumMap U) := by
    let rangeSub : Submodule 𝔽 V :=
      { carrier := {w | ∃ v : ∀ k : Fin m, U k, ∑ k : Fin m, (v k : V) = w}
        add_mem' := by
          rintro x y ⟨u, hu⟩ ⟨v, hv⟩
          refine ⟨u + v, ?_⟩
          calc
            ∑ k : Fin m, ((u + v) k : V)
                = ∑ k : Fin m, ((u k : V) + (v k : V)) := rfl
            _ = (∑ k : Fin m, (u k : V)) + (∑ k : Fin m, (v k : V)) := Finset.sum_add_distrib
            _ = x + y := by rw [hu, hv]
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro a x ⟨v, hv⟩
          refine ⟨a • v, ?_⟩
          calc
            ∑ k : Fin m, ((a • v) k : V)
                = ∑ k : Fin m, a • (v k : V) := rfl
            _ = a • ∑ k : Fin m, (v k : V) := (Finset.smul_sum).symm
            _ = a • x := by rw [hv] }
    have h_le : ⨆ k : Fin m, U k ≤ rangeSub := by
      refine iSup_le fun k x hx => ?_
      classical
      refine ⟨fun j => if h : j = k then ⟨x, h ▸ hx⟩ else 0, ?_⟩
      trans ∑ j : Fin m, if j = k then x else 0
      · refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : j = k
        · subst h; simp
        · simp [h]
      · simp
    intro ⟨w, hw⟩
    obtain ⟨v, hv⟩ := h_le hw
    exact ⟨v, Subtype.ext hv⟩
  -- Milestone 2: Null-space criterion relates zero-representation to injectivity.
  have h_zero_iff_inj :
      (∀ v : ∀ k : Fin m, U k, ∑ k : Fin m, (v k : V) = 0 → v = 0) ↔
        Function.Injective (directSumMap U) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    constructor
    · intro h v hv
      have hsum : ∑ k : Fin m, (v k : V) = 0 := congrArg Subtype.val hv
      exact h v hsum
    · intro h v hsum
      have hv : directSumMap U v = 0 := Subtype.ext hsum
      exact h v hv
  -- Milestone 3: Surjectivity implies injectivity is equivalent to bijectivity.
  have h_inj_iff_bij :
      Function.Injective (directSumMap U) ↔ Function.Bijective (directSumMap U) := by
    constructor
    · intro h_inj
      exact ⟨h_inj, h_surj⟩
    · intro h_bij
      exact h_bij.1
  exact ⟨h_surj, h_zero_iff_inj, h_inj_iff_bij⟩

/--
Certifies that the hypotheses of `product_space_direct_sums` are jointly satisfiable
by the non-degenerate witness `V = Fin 2 → ℝ`, `m = 2`, with the coordinate axes
`U 0 = {(x, 0) : x ∈ ℝ}` and `U 1 = {(0, y) : y ∈ ℝ}`, where `directSumMap U` is bijective.
-/
lemma product_space_direct_sums_witness :
    ∃ (U : Fin 2 → Submodule ℝ (Fin 2 → ℝ)),
      (∀ k : Fin 2, U k ≠ ⊥) ∧
      Function.Bijective (directSumMap U) := by
  let U : Fin 2 → Submodule ℝ (Fin 2 → ℝ) := fun k =>
    if k = 0 then
      { carrier := {w | w 1 = 0}
        add_mem' := fun {a b} ha hb => by
          change a 1 + b 1 = 0
          rw [show a 1 = 0 from ha, show b 1 = 0 from hb, add_zero]
        zero_mem' := rfl
        smul_mem' := fun c {x} ha => by
          change c * x 1 = 0
          rw [show x 1 = 0 from ha, mul_zero] }
    else
      { carrier := {w | w 0 = 0}
        add_mem' := fun {a b} ha hb => by
          change a 0 + b 0 = 0
          rw [show a 0 = 0 from ha, show b 0 = 0 from hb, add_zero]
        zero_mem' := rfl
        smul_mem' := fun c {x} ha => by
          change c * x 0 = 0
          rw [show x 0 = 0 from ha, mul_zero] }
  have h_nontriv : ∀ k : Fin 2, U k ≠ ⊥ := by
    intro k hk
    match k with
    | ⟨0, _⟩ =>
      have hmem : (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) ∈ U ⟨0, by decide⟩ := by
        change (if (1 : Fin 2) = 0 then (1 : ℝ) else 0) = 0
        simp
      rw [hk] at hmem
      have h0 : (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) 0 = 0 := congrFun hmem 0
      simp at h0
    | ⟨1, _⟩ =>
      have hmem : (fun i : Fin 2 => if i = 1 then (1 : ℝ) else 0) ∈ U ⟨1, by decide⟩ := by
        change (if (0 : Fin 2) = 1 then (1 : ℝ) else 0) = 0
        simp
      rw [hk] at hmem
      have h1 : (fun i : Fin 2 => if i = 1 then (1 : ℝ) else 0) 1 = 0 := congrFun hmem 1
      simp at h1
  have h_main := product_space_direct_sums (𝔽 := ℝ) (V := Fin 2 → ℝ) (m := 2) (by decide) U
  have h_zero : ∀ v : ∀ k : Fin 2, U k, ∑ k : Fin 2, (v k : Fin 2 → ℝ) = 0 → v = 0 := by
    intro v hsum
    funext k
    apply Subtype.ext
    funext i
    have h0 : (v 0 : Fin 2 → ℝ) 0 + (v 1 : Fin 2 → ℝ) 0 = 0 := by
      have := congrFun hsum 0
      simpa [Fin.sum_univ_two] using this
    have h1 : (v 0 : Fin 2 → ℝ) 1 + (v 1 : Fin 2 → ℝ) 1 = 0 := by
      have := congrFun hsum 1
      simpa [Fin.sum_univ_two] using this
    have hv0_1 : (v 0 : Fin 2 → ℝ) 1 = 0 := (v 0).property
    have hv1_0 : (v 1 : Fin 2 → ℝ) 0 = 0 := (v 1).property
    match k, i with
    | ⟨0, _⟩, ⟨0, _⟩ => change (v 0 : Fin 2 → ℝ) 0 = 0; linarith
    | ⟨0, _⟩, ⟨1, _⟩ => exact hv0_1
    | ⟨1, _⟩, ⟨0, _⟩ => exact hv1_0
    | ⟨1, _⟩, ⟨1, _⟩ => change (v 1 : Fin 2 → ℝ) 1 = 0; linarith
  have h_inj : Function.Injective (directSumMap U) := h_main.2.1.mp h_zero
  exact ⟨U, h_nontriv, h_main.2.2.mp h_inj⟩

end ProductSpaceDirectSums

-- Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.direct_sum_map_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms direct_sum_map_bridge

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.product_space_direct_sums' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms product_space_direct_sums

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.product_space_direct_sums_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms product_space_direct_sums_witness

end QuantBible.LinearAnalysis1.Module3.Chapter5
