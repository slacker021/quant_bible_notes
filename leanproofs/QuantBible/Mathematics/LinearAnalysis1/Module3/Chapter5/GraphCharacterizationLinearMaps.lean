import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.NormNum

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3, Chapter 5 - Products and Quotients of Vector Spaces
# Target: Theorem: Graph Characterization of Linear Maps
# Markdown Proof: [[Proof of Graph Characterization of Linear Maps]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 3E
  (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: The Markdown statement assumes a scalar field
  $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$, arbitrary vector spaces $V$ and $W$ over
  $\mathbb{F}$, and a function $T : V \to W$. This formalization generalizes the scalar
  field to an arbitrary `Field F`. Additional Lean-only technical typeclasses: `[Field F]`,
  `[AddCommGroup V]`, `[Module F V]`, `[AddCommGroup W]`, `[Module F W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- Using canonical Mathlib definitions `Set.range`, `Submodule`, and `LinearMap`.

-- Zone 4: Private Algebraic Helper Lemmas
-- No auxiliary private lemmas are required for this derivation.

-- Zone 5: Primary Target Theorem
/--
Characterizes linearity of a function $T : V \to W$ between vector spaces over a field $F$
by whether its graph $G = \{(v, T v) \in V \times W : v \in V\}$ is a subspace of $V \times W$.
-/
theorem graph_characterization_linear_maps
    {F V W : Type*}
    [Field F]
    [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]
    (T : V → W) :
    (∃ L : V →ₗ[F] W, ∀ v : V, L v = T v) ↔
      ∃ S : Submodule F (V × W),
        (S : Set (V × W)) = {p : V × W | ∃ v : V, p = (v, T v)} := by
  let G : Set (V × W) := {p : V × W | ∃ v : V, p = (v, T v)}
  constructor
  · -- Forward direction: if T is linear, then its graph G is a subspace of V × W.
    rintro ⟨L, hL⟩
    have h_zero : (0 : V × W) ∈ G := by
      refine ⟨0, ?_⟩
      have h_map_zero : T 0 = 0 := by
        calc
          T 0 = L 0 := (hL 0).symm
          _ = 0 := L.map_zero
      ext
      · rfl
      · exact h_map_zero.symm
    have h_add : ∀ {p q : V × W}, p ∈ G → q ∈ G → p + q ∈ G := by
      rintro p q ⟨u, rfl⟩ ⟨v, rfl⟩
      refine ⟨u + v, ?_⟩
      have h_map_add : T (u + v) = T u + T v := by
        calc
          T (u + v) = L (u + v) := (hL (u + v)).symm
          _ = L u + L v := L.map_add u v
          _ = T u + T v := by rw [hL u, hL v]
      ext
      · rfl
      · exact h_map_add.symm
    have h_smul : ∀ (c : F) {p : V × W}, p ∈ G → c • p ∈ G := by
      rintro c p ⟨v, rfl⟩
      refine ⟨c • v, ?_⟩
      have h_map_smul : T (c • v) = c • T v := by
        calc
          T (c • v) = L (c • v) := (hL (c • v)).symm
          _ = c • L v := L.map_smul c v
          _ = c • T v := by rw [hL v]
      ext
      · rfl
      · exact h_map_smul.symm
    exact ⟨
      { carrier := G
        zero_mem' := h_zero
        add_mem' := h_add
        smul_mem' := h_smul },
      rfl⟩
  · -- Converse direction: if the graph G is a subspace of V × W, then T is linear.
    rintro ⟨S, hS⟩
    have h_mem : ∀ v : V, (v, T v) ∈ S := by
      intro v
      have h_in_G : (v, T v) ∈ G := ⟨v, rfl⟩
      have h_in_coe : (v, T v) ∈ (S : Set (V × W)) := hS.symm ▸ h_in_G
      exact h_in_coe
    have h_add : ∀ u v : V, T (u + v) = T u + T v := by
      intro u v
      have h_sum_mem : (u, T u) + (v, T v) ∈ S := S.add_mem (h_mem u) (h_mem v)
      have h_sum_in_G : (u + v, T u + T v) ∈ G := by
        have h_coe : (u, T u) + (v, T v) ∈ (S : Set (V × W)) := h_sum_mem
        rw [hS] at h_coe
        exact h_coe
      rcases h_sum_in_G with ⟨x, hx⟩
      have h_fst : u + v = x := congrArg Prod.fst hx
      have h_snd : T u + T v = T x := congrArg Prod.snd hx
      calc
        T (u + v) = T x := by rw [h_fst]
        _ = T u + T v := h_snd.symm
    have h_smul : ∀ (c : F) (v : V), T (c • v) = c • T v := by
      intro c v
      have h_scaled_mem : c • (v, T v) ∈ S := S.smul_mem c (h_mem v)
      have h_scaled_in_G : (c • v, c • T v) ∈ G := by
        have h_coe : c • (v, T v) ∈ (S : Set (V × W)) := h_scaled_mem
        rw [hS] at h_coe
        exact h_coe
      rcases h_scaled_in_G with ⟨y, hy⟩
      have h_fst : c • v = y := congrArg Prod.fst hy
      have h_snd : c • T v = T y := congrArg Prod.snd hy
      calc
        T (c • v) = T y := by rw [h_fst]
        _ = c • T v := h_snd.symm
    exact ⟨
      { toFun := T
        map_add' := h_add
        map_smul' := fun c v => h_smul c v },
      fun _ => rfl⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the theorem holds on the non-degenerate witness $V = W = \mathbb{Q}$ with the
identity map $T(x) = x$, whose graph is a non-trivial subspace of $\mathbb{Q} \times \mathbb{Q}$.
-/
lemma graph_characterization_linear_maps_witness :
    ∃ (T : ℚ → ℚ),
      (∃ x₁ x₂ : ℚ, T x₁ ≠ T x₂) ∧
      (∃ L : ℚ →ₗ[ℚ] ℚ, ∀ v : ℚ, L v = T v) ∧
      (∃ S : Submodule ℚ (ℚ × ℚ),
        (S : Set (ℚ × ℚ)) = {p : ℚ × ℚ | ∃ v : ℚ, p = (v, T v)}) := by
  have h_lin : ∃ L : ℚ →ₗ[ℚ] ℚ, ∀ v : ℚ, L v = id v := ⟨LinearMap.id, fun _ => rfl⟩
  have h_sub : ∃ S : Submodule ℚ (ℚ × ℚ),
      (S : Set (ℚ × ℚ)) = {p : ℚ × ℚ | ∃ v : ℚ, p = (v, id v)} :=
    (graph_characterization_linear_maps (F := ℚ) id).mp h_lin
  exact ⟨id, ⟨0, 1, by norm_num⟩, h_lin, h_sub⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.graph_characterization_linear_maps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms graph_characterization_linear_maps

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.graph_characterization_linear_maps_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms graph_characterization_linear_maps_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5
