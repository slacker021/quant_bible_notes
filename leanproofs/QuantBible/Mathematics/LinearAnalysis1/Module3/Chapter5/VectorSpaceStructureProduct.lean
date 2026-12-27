-- Zone 1: Targeted Imports
import Mathlib.Algebra.Module.Pi
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 / Chapter 5 - Products and Quotients of Vector Spaces
# Target: Vector Space Structure of the Product of Vector Spaces
# Markdown Proof: [[Proof of Vector Space Structure of the Product of Vector Spaces]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 3E
#   (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized to any `[Field 𝔽]` (covering both `ℝ` and `ℂ`),
  and the finite product `V_1 × ⋯ × V_m` is represented as `∀ k : Fin m, V k`
  with componentwise addition and scalar multiplication.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[∀ k, AddCommGroup (V k)]`,
  and `[∀ k, Module 𝔽 (V k)]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter5

section VectorSpaceStructureProduct

/--
For a positive integer `m` and vector spaces `V 0, ..., V (m - 1)` over a field `𝔽`,
the Cartesian product `∀ k : Fin m, V k` equipped with componentwise addition and scalar
multiplication satisfies all six vector space axioms, with additive identity
`fun k => (0 : V k)` and additive inverse `fun k => -v k` for every `v`.
-/
theorem vector_space_structure_product
    {𝔽 : Type*} [Field 𝔽]
    {m : ℕ} (hm : 0 < m)
    (V : Fin m → Type*)
    [∀ k, AddCommGroup (V k)]
    [∀ k, Module 𝔽 (V k)] :
    (∀ u v : ∀ k : Fin m, V k, u + v = v + u) ∧
    (∀ u v w : ∀ k : Fin m, V k, (u + v) + w = u + (v + w)) ∧
    (∀ (a b : 𝔽) (v : ∀ k : Fin m, V k), (a * b) • v = a • (b • v)) ∧
    (∀ v : ∀ k : Fin m, V k, v + (fun k => (0 : V k)) = v) ∧
    (∀ v : ∀ k : Fin m, V k, v + (fun k => -v k) = fun k => (0 : V k)) ∧
    (∀ v : ∀ k : Fin m, V k, (1 : 𝔽) • v = v) ∧
    (∀ (a : 𝔽) (u v : ∀ k : Fin m, V k), a • (u + v) = a • u + a • v) ∧
    (∀ (a b : 𝔽) (v : ∀ k : Fin m, V k), (a + b) • v = a • v + b • v) := by
  have _ : 0 < m := hm
  -- (1) Commutativity of addition.
  have h_comm : ∀ u v : ∀ k : Fin m, V k, u + v = v + u := by
    intro u v
    funext k
    exact add_comm (u k) (v k)
  -- (2) Associativity of addition.
  have h_add_assoc : ∀ u v w : ∀ k : Fin m, V k, (u + v) + w = u + (v + w) := by
    intro u v w
    funext k
    exact add_assoc (u k) (v k) (w k)
  -- (3) Associativity of scalar multiplication.
  have h_mul_smul : ∀ (a b : 𝔽) (v : ∀ k : Fin m, V k), (a * b) • v = a • (b • v) := by
    intro a b v
    funext k
    exact mul_smul a b (v k)
  -- (4) Additive identity.
  have h_add_zero : ∀ v : ∀ k : Fin m, V k, v + (fun k => (0 : V k)) = v := by
    intro v
    funext k
    exact add_zero (v k)
  -- (5) Additive inverse.
  have h_add_neg : ∀ v : ∀ k : Fin m, V k, v + (fun k => -v k) = fun k => (0 : V k) := by
    intro v
    funext k
    exact add_neg_cancel (v k)
  -- (6) Multiplicative identity.
  have h_one_smul : ∀ v : ∀ k : Fin m, V k, (1 : 𝔽) • v = v := by
    intro v
    funext k
    exact one_smul 𝔽 (v k)
  -- (7) Distributivity over vector addition.
  have h_smul_add : ∀ (a : 𝔽) (u v : ∀ k : Fin m, V k), a • (u + v) = a • u + a • v := by
    intro a u v
    funext k
    exact smul_add a (u k) (v k)
  -- (8) Distributivity over scalar addition.
  have h_add_smul : ∀ (a b : 𝔽) (v : ∀ k : Fin m, V k), (a + b) • v = a • v + b • v := by
    intro a b v
    funext k
    exact add_smul a b (v k)
  exact ⟨h_comm, h_add_assoc, h_mul_smul, h_add_zero, h_add_neg, h_one_smul, h_smul_add, h_add_smul⟩

/--
Certifies that the hypotheses of `vector_space_structure_product` are jointly satisfiable
by the explicit non-degenerate witness `m = 2`, `V 0 = ℝ`, `V 1 = Fin 2 → ℝ`, with
distinct vectors `u = (1, (1, 0))` and `v = (0, (0, 1))`.
-/
lemma vector_space_structure_product_witness :
    ∃ (m : ℕ) (V : Fin m → Type)
      (_ : ∀ k, AddCommGroup (V k)) (_ : ∀ k, Module ℝ (V k)),
      0 < m ∧
      (∀ k : Fin m, Nontrivial (V k)) ∧
      (∃ u v : ∀ k : Fin m, V k, u ≠ v ∧ u + v = v + u) := by
  let V : Fin 2 → Type := fun k => if k = 0 then ℝ else (Fin 2 → ℝ)
  let h_add : ∀ k, AddCommGroup (V k) := by
    intro k
    match k with
    | ⟨0, _⟩ => change AddCommGroup ℝ; infer_instance
    | ⟨1, _⟩ => change AddCommGroup (Fin 2 → ℝ); infer_instance
  have h_mod : ∀ k, Module ℝ (V k) := by
    intro k
    match k with
    | ⟨0, _⟩ => change Module ℝ ℝ; infer_instance
    | ⟨1, _⟩ => change Module ℝ (Fin 2 → ℝ); infer_instance
  have h_nontriv : ∀ k : Fin 2, Nontrivial (V k) := by
    intro k
    match k with
    | ⟨0, _⟩ => change Nontrivial ℝ; infer_instance
    | ⟨1, _⟩ => change Nontrivial (Fin 2 → ℝ); infer_instance
  let u : ∀ k : Fin 2, V k := fun k =>
    match k with
    | ⟨0, _⟩ => (1 : ℝ)
    | ⟨1, _⟩ => fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0
  let v : ∀ k : Fin 2, V k := fun k =>
    match k with
    | ⟨0, _⟩ => (0 : ℝ)
    | ⟨1, _⟩ => fun i : Fin 2 => if i = 1 then (1 : ℝ) else 0
  have h_uv_ne : u ≠ v := by
    intro h
    have h0 : u 0 = v 0 := congrFun h 0
    change (1 : ℝ) = 0 at h0
    norm_num at h0
  have h_axioms := @vector_space_structure_product ℝ _ 2 (by decide) V h_add h_mod
  exact ⟨2, V, h_add, h_mod, by decide, h_nontriv, u, v, h_uv_ne, h_axioms.1 u v⟩

end VectorSpaceStructureProduct

-- Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.vector_space_structure_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vector_space_structure_product

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.vector_space_structure_product_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vector_space_structure_product_witness

end QuantBible.LinearAnalysis1.Module3.Chapter5
