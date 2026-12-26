-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Volume: Linear Analysis 1
# Chapter: Module 2 - Finite-Dimensional Vector Spaces - Chapter 2
# Target: Theorem: Uniqueness of Basis Classification
# Markdown Proof: [[Proof of Uniqueness of Basis Classification]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 2B
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from `𝔽 ∈ {ℝ, ℂ}` to an arbitrary field `[Field 𝔽]` with `1 + 1 ≠ 0`
  (satisfied by both `ℝ` and `ℂ`) and an arbitrary vector space
  `[AddCommGroup V] [Module 𝔽 V]` (not assumed to be finite-dimensional).
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2

open BigOperators

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
Defines the finite-list basis predicate mirroring the Markdown definition of a basis
as a finite list of vectors in `V` that is linearly independent and spans `V`.

**Reference:** Axler, *Linear Algebra Done Right*, 4th ed., 2024, Definition 2.27,
ISBN: 978-3-031-41025-3.
-/
def IsFiniteBasis
    (𝔽 : Type*) [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (b : List V) : Prop :=
  LinearIndependent 𝔽 (fun i : Fin b.length => b[i]) ∧
    Submodule.span 𝔽 {v : V | v ∈ b} = ⊤

/--
Verifies that the empty list is a finite basis if and only if the ambient vector space
contains only the zero vector.
-/
lemma is_finite_basis_nil_iff
    (𝔽 : Type*) [Field 𝔽]
    (V : Type*) [AddCommGroup V] [Module 𝔽 V] :
    IsFiniteBasis 𝔽 ([] : List V) ↔ ∀ v : V, v = 0 := by
  constructor
  · intro ⟨_, h_span⟩ v
    have h_mem : v ∈ Submodule.span 𝔽 {x : V | x ∈ ([] : List V)} := by
      rw [h_span]
      trivial
    have h_empty : {x : V | x ∈ ([] : List V)} = ∅ := by
      ext x
      simp
    rw [h_empty, Submodule.span_empty] at h_mem
    exact h_mem
  · intro h_zero
    constructor
    · rw [Fintype.linearIndependent_iff]
      intro g _ i
      exact Fin.elim0 i
    · apply le_antisymm le_top
      intro v _
      rw [h_zero v]
      exact Submodule.zero_mem _

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a linearly independent list cannot have the zero vector as its first entry.
-/
private lemma head_ne_zero_of_linear_independent
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (v₁ : V) (rest : List V)
    (h_li : LinearIndependent 𝔽 (fun i : Fin (v₁ :: rest).length => (v₁ :: rest)[i])) :
    v₁ ≠ 0 := by
  intro h_zero
  let g : Fin (v₁ :: rest).length → 𝔽 := fun i => if i.val = 0 then 1 else 0
  have h_sum : ∑ i : Fin (v₁ :: rest).length, g i • (v₁ :: rest)[i] = 0 := by
    dsimp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp [g, h_zero]
  have h_g0 : g ⟨0, Nat.zero_lt_succ rest.length⟩ = 0 :=
    (Fintype.linearIndependent_iff.mp h_li) g h_sum ⟨0, Nat.zero_lt_succ rest.length⟩
  simp [g] at h_g0

/--
Shows that scaling the first entry of a linearly independent list by a nonzero scalar
preserves linear independence.
-/
private lemma linear_independent_smul_head
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (lam : 𝔽) (h_lam : lam ≠ 0)
    (v₁ : V) (rest : List V)
    (h_li : LinearIndependent 𝔽 (fun i : Fin (v₁ :: rest).length => (v₁ :: rest)[i])) :
    LinearIndependent 𝔽
      (fun i : Fin ((lam • v₁) :: rest).length => ((lam • v₁) :: rest)[i]) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let g' : Fin (v₁ :: rest).length → 𝔽 := fun i => if i.val = 0 then g i * lam else g i
  have h_sum : ∑ i : Fin (v₁ :: rest).length, g' i • (v₁ :: rest)[i] = 0 := by
    have h_eq :
        ∑ i : Fin (v₁ :: rest).length, g' i • (v₁ :: rest)[i] =
          ∑ i : Fin ((lam • v₁) :: rest).length, g i • ((lam • v₁) :: rest)[i] := by
      dsimp only [List.length_cons]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp [g', mul_smul]
    rw [h_eq, hg]
  have h_g'_zero : ∀ i : Fin (v₁ :: rest).length, g' i = 0 :=
    (Fintype.linearIndependent_iff.mp h_li) g' h_sum
  intro i
  cases i using Fin.cases with
  | zero =>
    have h0 : g ⟨0, Nat.zero_lt_succ rest.length⟩ * lam = 0 := by
      simpa [g'] using h_g'_zero ⟨0, Nat.zero_lt_succ rest.length⟩
    exact (mul_eq_zero.mp h0).resolve_right h_lam
  | succ j =>
    simpa [g'] using h_g'_zero j.succ

-- Zone 5: Primary Target Theorem
/--
Theorem (Uniqueness of Basis Classification): Over a field `𝔽` with `1 + 1 ≠ 0`
(in particular, `ℝ` or `ℂ`), an arbitrary vector space `V` has a unique finite basis
if and only if `V = {0}`.
-/
theorem uniqueness_of_basis_classification
    (𝔽 : Type*) [Field 𝔽]
    (V : Type*) [AddCommGroup V] [Module 𝔽 V]
    (h_two_ne_zero : (1 : 𝔽) + 1 ≠ 0) :
    (∃! b : List V, IsFiniteBasis 𝔽 b) ↔ ∀ v : V, v = 0 := by
  constructor
  · -- Converse direction by contraposition: assume V has a unique finite basis `b`.
    intro ⟨b, hb_basis, hb_uniq⟩
    cases b with
    | nil =>
      exact (is_finite_basis_nil_iff 𝔽 V).mp hb_basis
    | cons v₁ rest =>
      exfalso
      -- Milestone 1: The head entry of a linearly independent list is nonzero.
      have h_v1_ne : v₁ ≠ 0 := head_ne_zero_of_linear_independent v₁ rest hb_basis.1
      -- Milestone 2: Define λ := 1 + 1 and form the scaled list b' := (λ • v₁) :: rest.
      let lam : 𝔽 := (1 : 𝔽) + 1
      let b' : List V := (lam • v₁) :: rest
      -- Milestone 3: Distinctness of b' from b.
      have h_b'_ne : b' ≠ v₁ :: rest := by
        intro h_eq
        have h_head : lam • v₁ = v₁ := List.cons.inj h_eq |>.1
        have h_add : v₁ + v₁ = v₁ := by
          calc
            v₁ + v₁ = (1 : 𝔽) • v₁ + (1 : 𝔽) • v₁ := by simp
            _ = ((1 : 𝔽) + 1) • v₁ := (add_smul (1 : 𝔽) 1 v₁).symm
            _ = lam • v₁ := rfl
            _ = v₁ := h_head
        have h_zero : v₁ = 0 := add_left_cancel (h_add.trans (add_zero v₁).symm)
        exact h_v1_ne h_zero
      -- Milestone 4: Linear independence of b'.
      have h_b'_li : LinearIndependent 𝔽 (fun i : Fin b'.length => b'[i]) :=
        linear_independent_smul_head lam h_two_ne_zero v₁ rest hb_basis.1
      -- Milestone 5: Spanning property of b'.
      have h_b'_span : Submodule.span 𝔽 {v : V | v ∈ b'} = ⊤ := by
        apply le_antisymm le_top
        rw [← hb_basis.2]
        apply Submodule.span_le.mpr
        intro w hw
        simp only [List.mem_cons] at hw
        cases hw with
        | inl h_eq =>
          subst w
          have h_head_mem : lam • v₁ ∈ Submodule.span 𝔽 {v : V | v ∈ b'} :=
            Submodule.subset_span (by simp [b'])
          have h_scaled : lam⁻¹ • (lam • v₁) ∈ Submodule.span 𝔽 {v : V | v ∈ b'} :=
            Submodule.smul_mem _ lam⁻¹ h_head_mem
          have h_recover : lam⁻¹ • (lam • v₁) = v₁ := by
            calc
              lam⁻¹ • (lam • v₁) = (lam⁻¹ * lam) • v₁ := (mul_smul lam⁻¹ lam v₁).symm
              _ = (1 : 𝔽) • v₁ := by rw [inv_mul_cancel₀ h_two_ne_zero]
              _ = v₁ := one_smul 𝔽 v₁
          rwa [h_recover] at h_scaled
        | inr h_rest =>
          exact Submodule.subset_span (by simp [b', h_rest])
      have h_b'_basis : IsFiniteBasis 𝔽 b' := ⟨h_b'_li, h_b'_span⟩
      exact h_b'_ne (hb_uniq b' h_b'_basis)
  · -- Forward direction: if V = {0}, then [] is the unique finite basis.
    intro h_zero
    refine ⟨[], (is_finite_basis_nil_iff 𝔽 V).mpr h_zero, ?_⟩
    intro b hb
    cases b with
    | nil => rfl
    | cons v₁ rest =>
      exfalso
      have h_v1_ne : v₁ ≠ 0 := head_ne_zero_of_linear_independent v₁ rest hb.1
      exact h_v1_ne (h_zero v₁)

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the premises of `uniqueness_of_basis_classification` are jointly
satisfiable in both the zero vector space `PUnit` (unique basis `[]`) and the
non-degenerate real vector space `ℝ` (distinct bases `[1]` and `[2]`).
-/
lemma uniqueness_of_basis_classification_witness :
    ((1 : ℝ) + 1 ≠ 0) ∧
    (∃! b : List PUnit, IsFiniteBasis ℝ b) ∧
    (IsFiniteBasis ℝ [(1 : ℝ)] ∧ IsFiniteBasis ℝ [(2 : ℝ)] ∧ ([(1 : ℝ)] ≠ [(2 : ℝ)])) := by
  have h_two : (1 : ℝ) + 1 ≠ 0 := by norm_num
  refine ⟨h_two, ?_, ?_, ?_, by norm_num⟩
  · exact (uniqueness_of_basis_classification ℝ PUnit h_two).mpr (fun v => PUnit.ext v 0)
  · constructor
    · rw [Fintype.linearIndependent_iff]
      intro g hg i
      fin_cases i
      simpa using hg
    · apply le_antisymm le_top
      intro x _
      have h1 : (1 : ℝ) ∈ Submodule.span ℝ {v : ℝ | v ∈ [(1 : ℝ)]} :=
        Submodule.subset_span (by simp)
      have hx : x • (1 : ℝ) ∈ Submodule.span ℝ {v : ℝ | v ∈ [(1 : ℝ)]} :=
        Submodule.smul_mem _ x h1
      simpa using hx
  · constructor
    · rw [Fintype.linearIndependent_iff]
      intro g hg i
      fin_cases i
      have h_eq : g 0 * (2 : ℝ) = 0 := by simpa using hg
      exact (mul_eq_zero.mp h_eq).resolve_right (by norm_num)
    · apply le_antisymm le_top
      intro x _
      have h2 : (2 : ℝ) ∈ Submodule.span ℝ {v : ℝ | v ∈ [(2 : ℝ)]} :=
        Submodule.subset_span (by simp)
      have hx : (x / 2) • (2 : ℝ) ∈ Submodule.span ℝ {v : ℝ | v ∈ [(2 : ℝ)]} :=
        Submodule.smul_mem _ (x / 2) h2
      have h_rec : (x / 2) • (2 : ℝ) = x := by
        simp [smul_eq_mul]
      rwa [h_rec] at hx

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.is_finite_basis_nil_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms is_finite_basis_nil_iff

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.uniqueness_of_basis_classification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniqueness_of_basis_classification

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.uniqueness_of_basis_classification_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniqueness_of_basis_classification_witness

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2
