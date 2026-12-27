-- Zone 1: Targeted Imports
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.EqualityDisjointnessTranslates

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 5
# Target: Propositions 1–4: Structural Properties of Translates and Linear Solution Sets
# Markdown Proof: [[Proof of Structural Properties of Translates and Linear Solution Sets]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Sec. 3E
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The Markdown statement restricts the scalar field to `ℝ` or `ℂ`; the formalization
  generalizes to an arbitrary field `𝔽` (`[Field 𝔽]`, with `[NeZero (2 : 𝔽)]` in
  Proposition 3 to reflect `char 𝔽 ≠ 2`) and arbitrary vector spaces `V`, `W` over `𝔽`
  (`[AddCommGroup V] [Module 𝔽 V]`, `[AddCommGroup W] [Module 𝔽 W]`).
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[NeZero (2 : 𝔽)]`,
  `[AddCommGroup V]`, `[Module 𝔽 V]`, `[AddCommGroup W]`, `[Module 𝔽 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter5

-- Zone 5: Primary Target Theorems

-- Proposition 1
/--
If two translates `v + U` and `x + W` of subspaces `U` and `W` of `V` are equal,
then the underlying subspaces coincide: `U = W`.
-/
theorem equal_translates_same_subspace
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (U W : Submodule 𝔽 V)
    (v x : V)
    (h_eq : {z : V | ∃ u ∈ U, z = v + u} = {z : V | ∃ w ∈ W, z = x + w}) :
    U = W := by
  -- Milestone 1: Since `0 ∈ U`, `v ∈ v + U = x + W`, so `v - x ∈ W`.
  have hv_mem : v ∈ {z : V | ∃ u ∈ U, z = v + u} :=
    ⟨0, U.zero_mem, by rw [add_zero]⟩
  rw [h_eq] at hv_mem
  rcases hv_mem with ⟨w₀, hw₀, hv_eq⟩
  have h_vx_mem : v - x ∈ W := by
    have h_diff : v - x = w₀ := by
      calc
        v - x = (x + w₀) - x := by rw [hv_eq]
        _ = w₀ := by abel
    rw [h_diff]
    exact hw₀
  -- Milestone 2: Apply equality criterion for translates to obtain `v + U = v + W`.
  have h_vw : {z : V | ∃ w ∈ W, z = v + w} = {z : V | ∃ w ∈ W, z = x + w} :=
    (equality_disjointness_translates W v x).1.mp h_vx_mem
  have h_same_base : {z : V | ∃ u ∈ U, z = v + u} = {z : V | ∃ w ∈ W, z = v + w} :=
    h_eq.trans h_vw.symm
  -- Milestone 3: Double inclusion via additive cancellation.
  ext u
  constructor
  · intro hu
    have h_in : v + u ∈ {z : V | ∃ u' ∈ U, z = v + u'} := ⟨u, hu, rfl⟩
    rw [h_same_base] at h_in
    rcases h_in with ⟨w, hw, h_add⟩
    have h_uw : u = w := add_left_cancel h_add
    rw [h_uw]
    exact hw
  · intro hw
    have h_in : v + u ∈ {z : V | ∃ w' ∈ W, z = v + w'} := ⟨u, hw, rfl⟩
    rw [← h_same_base] at h_in
    rcases h_in with ⟨u', hu', h_add⟩
    have h_uu' : u = u' := add_left_cancel h_add
    rw [h_uu']
    exact hu'

-- Proposition 2(a)
/--
For any linear map `T : V →ₗ[𝔽] W` and vector `c : W`, the solution set
`{x : V | T x = c}` is either empty or a translate of `LinearMap.ker T`.
-/
theorem solution_set_empty_or_translate
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {W : Type*} [AddCommGroup W] [Module 𝔽 W]
    (T : V →ₗ[𝔽] W)
    (c : W) :
    {x : V | T x = c} = ∅ ∨
      ∃ x₀ : V, {x : V | T x = c} = {z : V | ∃ u ∈ LinearMap.ker T, z = x₀ + u} := by
  by_cases h_empty : {x : V | T x = c} = ∅
  · exact Or.inl h_empty
  · right
    have h_ne : {x : V | T x = c}.Nonempty := Set.nonempty_iff_ne_empty.mpr h_empty
    rcases h_ne with ⟨x₀, hx₀⟩
    refine ⟨x₀, ?_⟩
    ext x
    constructor
    · intro hx
      refine ⟨x - x₀, ?_, ?_⟩
      · rw [LinearMap.mem_ker, map_sub, hx, hx₀, sub_self]
      · abel
    · rintro ⟨u, hu, rfl⟩
      rw [LinearMap.mem_ker] at hu
      change T (x₀ + u) = c
      rw [map_add, hx₀, hu, add_zero]

-- Proposition 2(b)
/--
The solution set of a finite system of `m` linear equations in `n` unknowns over `𝔽`
is either empty or a translate of the kernel of the associated linear map.
-/
theorem linear_system_solution_set_empty_or_translate
    {𝔽 : Type*} [Field 𝔽]
    (m n : ℕ)
    (A : Fin m → Fin n → 𝔽)
    (c : Fin m → 𝔽) :
    let T : (Fin n → 𝔽) →ₗ[𝔽] (Fin m → 𝔽) :=
      { toFun := fun x j => ∑ k : Fin n, A j k * x k
        map_add' := by
          intro x y
          funext j
          change (∑ k : Fin n, A j k * (x k + y k)) =
            (∑ k : Fin n, A j k * x k) + (∑ k : Fin n, A j k * y k)
          simp_rw [mul_add, Finset.sum_add_distrib]
        map_smul' := by
          intro a x
          funext j
          change (∑ k : Fin n, A j k * (a * x k)) = a * (∑ k : Fin n, A j k * x k)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring }
    {x : Fin n → 𝔽 | ∀ j : Fin m, (∑ k : Fin n, A j k * x k) = c j} = ∅ ∨
      ∃ x₀ : Fin n → 𝔽,
        {x : Fin n → 𝔽 | ∀ j : Fin m, (∑ k : Fin n, A j k * x k) = c j} =
          {z : Fin n → 𝔽 | ∃ u ∈ LinearMap.ker T, z = x₀ + u} := by
  intro T
  have h_set_eq :
      {x : Fin n → 𝔽 | ∀ j : Fin m, (∑ k : Fin n, A j k * x k) = c j} =
        {x : Fin n → 𝔽 | T x = c} := by
    ext x
    constructor
    · intro hx
      funext j
      exact hx j
    · intro hx j
      exact congrFun hx j
  rw [h_set_eq]
  exact solution_set_empty_or_translate T c

-- Proposition 3
/--
A nonempty subset `A` of a vector space `V` over a field `𝔽` with `2 ≠ 0` is a
translate of some subspace of `V` if and only if it is closed under all affine
combinations `λ • v + (1 - λ) • w`.
-/
theorem nonempty_translate_iff_affine_closed
    {𝔽 : Type*} [Field 𝔽] [NeZero (2 : 𝔽)]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (A : Set V)
    (h_ne : A.Nonempty) :
    (∃ (a : V) (U : Submodule 𝔽 V), A = {z : V | ∃ u ∈ U, z = a + u}) ↔
      ∀ v ∈ A, ∀ w ∈ A, ∀ lam : 𝔽, lam • v + (1 - lam) • w ∈ A := by
  constructor
  · -- Forward direction: translate implies affine closure.
    rintro ⟨a, U, rfl⟩ v hv w hw lam
    rcases hv with ⟨u₁, hu₁, rfl⟩
    rcases hw with ⟨u₂, hu₂, rfl⟩
    refine ⟨lam • u₁ + (1 - lam) • u₂,
      U.add_mem (U.smul_mem lam hu₁) (U.smul_mem (1 - lam) hu₂), ?_⟩
    calc
      lam • (a + u₁) + (1 - lam) • (a + u₂)
          = (lam • a + (1 - lam) • a) + (lam • u₁ + (1 - lam) • u₂) := by
              rw [smul_add, smul_add]; abel
      _ = (lam + (1 - lam)) • a + (lam • u₁ + (1 - lam) • u₂) := by
              rw [← add_smul]
      _ = (1 : 𝔽) • a + (lam • u₁ + (1 - lam) • u₂) := by
              ring_nf
      _ = a + (lam • u₁ + (1 - lam) • u₂) := by
              rw [one_smul]
  · -- Converse direction: affine closure implies translate of `U = {x - a | x ∈ A}`.
    intro h_aff
    rcases h_ne with ⟨a, ha⟩
    have h_two_ne : (2 : 𝔽) ≠ 0 := NeZero.ne (2 : 𝔽)
    let U : Submodule 𝔽 V :=
      { carrier := {u : V | ∃ x ∈ A, u = x - a}
        zero_mem' := ⟨a, ha, by abel⟩
        add_mem' := by
          intro u₁ u₂ hu₁ hu₂
          rcases hu₁ with ⟨x₁, hx₁, rfl⟩
          rcases hu₂ with ⟨x₂, hx₂, rfl⟩
          -- Midpoint `m = (1/2) x₁ + (1 - 1/2) x₂ ∈ A`.
          have h_mid : ((2 : 𝔽)⁻¹) • x₁ + (1 - (2 : 𝔽)⁻¹) • x₂ ∈ A :=
            h_aff x₁ hx₁ x₂ hx₂ (2 : 𝔽)⁻¹
          -- Reflect across `a` using `λ = 2` to get `(x₁ + x₂) - a ∈ A`.
          have h_sum_sub :
              (2 : 𝔽) • (((2 : 𝔽)⁻¹) • x₁ + (1 - (2 : 𝔽)⁻¹) • x₂) +
                (1 - (2 : 𝔽)) • a ∈ A :=
            h_aff _ h_mid a ha 2
          have h_half : (1 : 𝔽) - (2 : 𝔽)⁻¹ = (2 : 𝔽)⁻¹ := by
            field_simp [h_two_ne]
            ring
          have h_two_inv : (2 : 𝔽) * (2 : 𝔽)⁻¹ = 1 := mul_inv_cancel₀ h_two_ne
          have h_eq_mem : (x₁ + x₂) - a =
              (2 : 𝔽) • (((2 : 𝔽)⁻¹) • x₁ + (1 - (2 : 𝔽)⁻¹) • x₂) +
                (1 - (2 : 𝔽)) • a := by
            calc
              (x₁ + x₂) - a
                  = (1 : 𝔽) • x₁ + (1 : 𝔽) • x₂ + (-1 : 𝔽) • a := by
                      rw [one_smul, one_smul, neg_one_smul]; abel
              _ = ((2 : 𝔽) * (2 : 𝔽)⁻¹) • x₁ + ((2 : 𝔽) * (2 : 𝔽)⁻¹) • x₂ +
                    (1 - (2 : 𝔽)) • a := by
                      rw [h_two_inv]; norm_num
              _ = (2 : 𝔽) • (((2 : 𝔽)⁻¹) • x₁ + (2 : 𝔽)⁻¹ • x₂) + (1 - (2 : 𝔽)) • a := by
                      rw [smul_add, mul_smul, mul_smul]
              _ = (2 : 𝔽) • (((2 : 𝔽)⁻¹) • x₁ + (1 - (2 : 𝔽)⁻¹) • x₂) +
                    (1 - (2 : 𝔽)) • a := by
                      rw [← h_half]
          refine ⟨(x₁ + x₂) - a, ?_, ?_⟩
          · rw [h_eq_mem]
            exact h_sum_sub
          · abel
        smul_mem' := by
          intro lam u hu
          rcases hu with ⟨x, hx, rfl⟩
          refine ⟨lam • x + (1 - lam) • a, h_aff x hx a ha lam, ?_⟩
          calc
            lam • (x - a) = lam • x - lam • a := by rw [smul_sub]
            _ = lam • x + (1 - lam) • a - a := by
                  rw [sub_smul, one_smul]; abel }
    refine ⟨a, U, ?_⟩
    ext x
    constructor
    · intro hx
      exact ⟨x - a, ⟨x, hx, rfl⟩, by abel⟩
    · rintro ⟨u, ⟨y, hy, rfl⟩, rfl⟩
      have h_eq : a + (y - a) = y := by abel
      rw [h_eq]
      exact hy

-- Proposition 4
/--
The intersection of two translates `v + U₁` and `w + U₂` of subspaces `U₁, U₂` of `V`
is either empty or a translate of their intersection `U₁ ⊓ U₂`.
-/
theorem intersection_translates_empty_or_translate
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (U₁ U₂ : Submodule 𝔽 V)
    (v w : V) :
    ({z : V | ∃ u ∈ U₁, z = v + u} ∩ {z : V | ∃ u ∈ U₂, z = w + u}) = ∅ ∨
      ∃ z : V,
        ({z' : V | ∃ u ∈ U₁, z' = v + u} ∩ {z' : V | ∃ u ∈ U₂, z' = w + u}) =
          {z' : V | ∃ u ∈ U₁ ⊓ U₂, z' = z + u} := by
  by_cases h_empty :
      ({z : V | ∃ u ∈ U₁, z = v + u} ∩ {z : V | ∃ u ∈ U₂, z = w + u}) = ∅
  · exact Or.inl h_empty
  · right
    have h_ne :
        ({z : V | ∃ u ∈ U₁, z = v + u} ∩ {z : V | ∃ u ∈ U₂, z = w + u}).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr h_empty
    rcases h_ne with ⟨z, hz₁, hz₂⟩
    have h_eq₁ : {y : V | ∃ u ∈ U₁, y = v + u} = {y : V | ∃ u ∈ U₁, y = z + u} :=
      (equality_disjointness_translates U₁ v z).2.2.mp ⟨z, hz₁, ⟨0, U₁.zero_mem, by rw [add_zero]⟩⟩
    have h_eq₂ : {y : V | ∃ u ∈ U₂, y = w + u} = {y : V | ∃ u ∈ U₂, y = z + u} :=
      (equality_disjointness_translates U₂ w z).2.2.mp ⟨z, hz₂, ⟨0, U₂.zero_mem, by rw [add_zero]⟩⟩
    refine ⟨z, ?_⟩
    rw [h_eq₁, h_eq₂]
    ext y
    constructor
    · rintro ⟨⟨u₁, hu₁, hy₁⟩, ⟨u₂, hu₂, hy₂⟩⟩
      have h_u_eq : u₁ = u₂ := add_left_cancel (hy₁.symm.trans hy₂)
      refine ⟨u₁, ⟨hu₁, ?_⟩, hy₁⟩
      rw [h_u_eq]
      exact hu₂
    · rintro ⟨u, ⟨hu₁, hu₂⟩, rfl⟩
      exact ⟨⟨u, hu₁, rfl⟩, ⟨u, hu₂, rfl⟩⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of Propositions 1–4 are jointly satisfiable on the
non-degenerate coordinate space `V = ℝ × ℝ`, `W = ℝ` with `T(x₁, x₂) = x₁`,
`U₁ = {(0, y)}`, `U₂ = {(x, 0)}`, `v = (1, 0)`, and `w = (0, 1)`.
-/
lemma structural_properties_translates_witness :
    ∃ (T : (ℝ × ℝ) →ₗ[ℝ] ℝ) (U₁ U₂ : Submodule ℝ (ℝ × ℝ)) (v w : ℝ × ℝ),
      v ≠ w ∧
      {x : ℝ × ℝ | T x = (1 : ℝ)} = {z : ℝ × ℝ | ∃ u ∈ U₁, z = v + u} ∧
      ({z : ℝ × ℝ | ∃ u ∈ U₁, z = v + u} ∩ {z : ℝ × ℝ | ∃ u ∈ U₂, z = w + u}) =
        {((1 : ℝ), (1 : ℝ))} := by
  let T : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
  let U₁ : Submodule ℝ (ℝ × ℝ) :=
    { carrier := {p | p.1 = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb => by
        change a.1 + b.1 = 0; rw [ha, hb, add_zero]
      smul_mem' := fun c {a} ha => by
        change c * a.1 = 0; rw [ha, mul_zero] }
  let U₂ : Submodule ℝ (ℝ × ℝ) :=
    { carrier := {p | p.2 = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb => by
        change a.2 + b.2 = 0; rw [ha, hb, add_zero]
      smul_mem' := fun c {a} ha => by
        change c * a.2 = 0; rw [ha, mul_zero] }
  let v : ℝ × ℝ := (1, 0)
  let w : ℝ × ℝ := (0, 1)
  have h_ne : v ≠ w := by
    intro h
    have h1 : (1 : ℝ) = 0 := congrArg Prod.fst h
    norm_num at h1
  have h_sol : {x : ℝ × ℝ | T x = (1 : ℝ)} = {z : ℝ × ℝ | ∃ u ∈ U₁, z = v + u} := by
    ext ⟨x₁, x₂⟩
    constructor
    · intro hx
      change x₁ = 1 at hx
      refine ⟨(0, x₂), rfl, ?_⟩
      ext <;> simp [v, hx]
    · rintro ⟨⟨u₁, u₂⟩, hu, h_eq⟩
      change u₁ = 0 at hu
      have h1 : x₁ = 1 + u₁ := congrArg Prod.fst h_eq
      change x₁ = 1
      rw [h1, hu, add_zero]
  have h_inter :
      ({z : ℝ × ℝ | ∃ u ∈ U₁, z = v + u} ∩ {z : ℝ × ℝ | ∃ u ∈ U₂, z = w + u}) =
        {((1 : ℝ), (1 : ℝ))} := by
    ext ⟨x₁, x₂⟩
    constructor
    · rintro ⟨⟨⟨u₁, u₂⟩, hu₁, h₁⟩, ⟨⟨w₁, w₂⟩, hw₂, h₂⟩⟩
      change u₁ = 0 at hu₁
      change w₂ = 0 at hw₂
      have hx₁ : x₁ = 1 := by
        have := congrArg Prod.fst h₁
        simp [v, hu₁] at this
        exact this
      have hx₂ : x₂ = 1 := by
        have := congrArg Prod.snd h₂
        simp [w, hw₂] at this
        exact this
      simp [hx₁, hx₂]
    · intro h
      have h_eq : (x₁, x₂) = (1, 1) := h
      rw [h_eq]
      exact ⟨⟨(0, 1), rfl, by ext <;> simp [v]⟩, ⟨(1, 0), rfl, by ext <;> simp [w]⟩⟩
  exact ⟨T, U₁, U₂, v, w, h_ne, h_sol, h_inter⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.equal_translates_same_subspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equal_translates_same_subspace

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.solution_set_empty_or_translate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms solution_set_empty_or_translate

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.linear_system_solution_set_empty_or_translate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linear_system_solution_set_empty_or_translate

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.nonempty_translate_iff_affine_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonempty_translate_iff_affine_closed

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.intersection_translates_empty_or_translate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms intersection_translates_empty_or_translate

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.structural_properties_translates_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms structural_properties_translates_witness

end QuantBible.LinearAnalysis1.Module3.Chapter5
