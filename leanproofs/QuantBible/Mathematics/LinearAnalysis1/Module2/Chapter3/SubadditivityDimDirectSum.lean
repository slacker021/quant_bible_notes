-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.DirectSum.Finite

/-!
# Volume: Linear Analysis 1, Module 2 - Finite-Dimensional Vector Spaces
# Chapter: Chapter 3 - Dimension
# Target: Propositions 1, 2, and 3: Subadditivity of Dimension and Direct-Sum Equality Criterion
# Markdown Proof: [[Proof of Subadditivity of Dimension and Direct-Sum Equality Criterion]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 2C,
  Exercises/Results on Dimension of a Sum and Direct Sums (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `F ∈ {ℝ, ℂ}` to any `[Field F]`, and the ambient
  vector space `V` is an arbitrary `[AddCommGroup V] [Module F V]` (not assumed
  finite-dimensional). The finite sum of subspaces `V_1 + ... + V_m` is modeled by the
  canonical lattice supremum `⨆ j : Fin m, V_sub j`, and the condition that this sum is
  a direct sum is modeled by `iSupIndep V_sub`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3

open scoped BigOperators

section Proposition1

/--
Establishes that a finite sum of finite-dimensional subspaces of an arbitrary vector space
`V` is finite-dimensional and satisfies the subadditivity inequality
`dim (V_1 + ... + V_m) ≤ ∑ j, dim V_j`.
-/
theorem subadditivity_of_dimension
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (m : ℕ)
    (h_m : 0 < m)
    (V_sub : Fin m → Submodule F V)
    (h_fd : ∀ j : Fin m, Module.Finite F (V_sub j)) :
    Module.Finite F ↥(⨆ j : Fin m, V_sub j) ∧
      Module.finrank F ↥(⨆ j : Fin m, V_sub j) ≤ ∑ j : Fin m, Module.finrank F (V_sub j) := by
  have _ : 0 < m := h_m
  -- Milestone 1: Induct on the number of summands for any `Fin k → Submodule F V`.
  have h_ind : ∀ (k : ℕ) (U : Fin k → Submodule F V),
      (∀ j : Fin k, Module.Finite F (U j)) →
      Module.Finite F ↥(⨆ j : Fin k, U j) ∧
        Module.finrank F ↥(⨆ j : Fin k, U j) ≤ ∑ j : Fin k, Module.finrank F (U j) := by
    intro k
    induction k with
    | zero =>
      intro U _
      have h_bot : (⨆ j : Fin 0, U j) = ⊥ := by simp
      rw [h_bot]
      refine ⟨inferInstance, ?_⟩
      simp
    | succ k ih =>
      intro U h_U_fd
      let U_init : Fin k → Submodule F V := fun j => U j.castSucc
      have h_init_fd : ∀ j : Fin k, Module.Finite F (U_init j) :=
        fun j => h_U_fd j.castSucc
      have h_ih := ih U_init h_init_fd
      have : Module.Finite F ↥(⨆ j : Fin k, U_init j) := h_ih.1
      have : Module.Finite F (U (Fin.last k)) := h_U_fd (Fin.last k)
      -- Split the `(k + 1)`-fold sum as the sum of the first `k` subspaces and the last subspace.
      have h_split : (⨆ j : Fin (k + 1), U j) =
          (⨆ j : Fin k, U_init j) ⊔ U (Fin.last k) := by
        apply le_antisymm
        · refine iSup_le fun j => ?_
          refine Fin.lastCases ?_ ?_ j
          · exact le_sup_right
          · intro j'
            exact le_sup_of_le_left (le_iSup U_init j')
        · refine sup_le ?_ ?_
          · exact iSup_le fun j' => le_iSup U j'.castSucc
          · exact le_iSup U (Fin.last k)
      rw [h_split]
      have : Module.Finite F ↥((⨆ j : Fin k, U_init j) ⊔ U (Fin.last k)) :=
        inferInstance
      refine ⟨inferInstance, ?_⟩
      -- Apply the dimension formula for the sum of two finite-dimensional subspaces.
      have h_dim_formula := Submodule.finrank_sup_add_finrank_inf_eq
        (⨆ j : Fin k, U_init j) (U (Fin.last k))
      have h_sup_le :
          Module.finrank F ↥((⨆ j : Fin k, U_init j) ⊔ U (Fin.last k)) ≤
            Module.finrank F ↥(⨆ j : Fin k, U_init j) +
              Module.finrank F ↥(U (Fin.last k)) := by
        omega
      calc
        Module.finrank F ↥((⨆ j : Fin k, U_init j) ⊔ U (Fin.last k))
            ≤ Module.finrank F ↥(⨆ j : Fin k, U_init j) +
                Module.finrank F ↥(U (Fin.last k)) := h_sup_le
        _ ≤ (∑ j : Fin k, Module.finrank F (U_init j)) +
              Module.finrank F (U (Fin.last k)) := Nat.add_le_add_right h_ih.2 _
        _ = ∑ j : Fin (k + 1), Module.finrank F (U j) := by
              rw [Fin.sum_univ_castSucc]
  exact h_ind m V_sub h_fd

end Proposition1

section Proposition2

/--
Establishes that for a finite family of finite-dimensional subspaces of an arbitrary vector
space `V`, equality in the subadditivity bound holds if and only if the family is independent
(that is, the sum `V_1 + ... + V_m` is a direct sum).
-/
theorem direct_sum_equality_criterion
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (m : ℕ)
    (h_m : 0 < m)
    (V_sub : Fin m → Submodule F V)
    (h_fd : ∀ j : Fin m, Module.Finite F (V_sub j)) :
    Module.finrank F ↥(⨆ j : Fin m, V_sub j) = ∑ j : Fin m, Module.finrank F (V_sub j) ↔
      iSupIndep V_sub := by
  have _ : 0 < m := h_m
  have : ∀ j : Fin m, Module.Finite F (V_sub j) := h_fd
  have : Module.Finite F ↥(⨆ j : Fin m, V_sub j) :=
    (subadditivity_of_dimension m h_m V_sub h_fd).1
  -- Milestone 1: Induct on `m` using the two-subspace dimension formula at each step.
  have h_ind : ∀ (k : ℕ) (U : Fin k → Submodule F V)
      [∀ j : Fin k, Module.Finite F (U j)],
      Module.finrank F ↥(⨆ j : Fin k, U j) = ∑ j : Fin k, Module.finrank F (U j) ↔
        iSupIndep U := by
    intro k
    induction k with
    | zero =>
      intro U _
      simp [iSupIndep]
    | succ k ih =>
      intro U h_U_fd
      let U_init : Fin k → Submodule F V := fun j => U j.castSucc
      have : ∀ j : Fin k, Module.Finite F (U_init j) :=
        fun j => h_U_fd j.castSucc
      have : Module.Finite F ↥(⨆ j : Fin k, U_init j) := by
        cases k with
        | zero =>
          have h_bot : (⨆ j : Fin 0, U_init j) = ⊥ := by simp
          rw [h_bot]; infer_instance
        | succ k' =>
          exact (subadditivity_of_dimension (k' + 1) (Nat.succ_pos k') U_init
            (fun j => h_U_fd j.castSucc)).1
      have h_split : (⨆ j : Fin (k + 1), U j) =
          (⨆ j : Fin k, U_init j) ⊔ U (Fin.last k) := by
        apply le_antisymm
        · refine iSup_le fun j => ?_
          refine Fin.lastCases ?_ ?_ j
          · exact le_sup_right
          · intro j'
            exact le_sup_of_le_left (le_iSup U_init j')
        · refine sup_le ?_ ?_
          · exact iSup_le fun j' => le_iSup U j'.castSucc
          · exact le_iSup U (Fin.last k)
      have h_sum_split : ∑ j : Fin (k + 1), Module.finrank F (U j) =
          (∑ j : Fin k, Module.finrank F (U_init j)) +
            Module.finrank F (U (Fin.last k)) := by
        rw [Fin.sum_univ_castSucc]
      have h_dim_formula := Submodule.finrank_sup_add_finrank_inf_eq
        (⨆ j : Fin k, U_init j) (U (Fin.last k))
      have h_init_le :
          Module.finrank F ↥(⨆ j : Fin k, U_init j) ≤
            ∑ j : Fin k, Module.finrank F (U_init j) := by
        cases k with
        | zero => simp
        | succ k' =>
          exact (subadditivity_of_dimension (k' + 1) (Nat.succ_pos k') U_init
            (fun j => h_U_fd j.castSucc)).2
      constructor
      · intro h_eq
        rw [h_split, h_sum_split] at h_eq
        have h_init_eq :
            Module.finrank F ↥(⨆ j : Fin k, U_init j) =
              ∑ j : Fin k, Module.finrank F (U_init j) := by
          omega
        have h_inf_zero :
            Module.finrank F ↥((⨆ j : Fin k, U_init j) ⊓ U (Fin.last k)) = 0 := by
          omega
        have h_disj : Disjoint (⨆ j : Fin k, U_init j) (U (Fin.last k)) := by
          rw [disjoint_iff, ← Submodule.finrank_eq_zero]
          exact h_inf_zero
        have h_init_indep : iSupIndep U_init := (ih U_init).mp h_init_eq
        -- Combine independence of the first `k` summands with disjointness from the last.
        rw [iSupIndep_def] at h_init_indep ⊢
        intro i
        refine Fin.lastCases ?_ ?_ i
        · have h_sup_ne : (⨆ (j : Fin (k + 1)) (_ : j ≠ Fin.last k), U j) =
              ⨆ j : Fin k, U_init j := by
            apply le_antisymm
            · refine iSup₂_le fun j hj => ?_
              obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
              exact le_iSup U_init j'
            · refine iSup_le fun j' => ?_
              exact le_iSup₂ (f := fun (j : Fin (k + 1)) (_ : j ≠ Fin.last k) => U j)
                j'.castSucc (Fin.castSucc_ne_last j')
          rw [h_sup_ne]
          exact h_disj.symm
        · intro i'
          have h_sup_split_i :
              (⨆ (j : Fin (k + 1)) (_ : j ≠ i'.castSucc), U j) =
                (⨆ (j' : Fin k) (_ : j' ≠ i'), U_init j') ⊔ U (Fin.last k) := by
            apply le_antisymm
            · refine iSup₂_le fun j hj => ?_
              refine Fin.lastCases (fun _ => le_sup_right) (fun j' hj' => ?_) j hj
              have hj'' : j' ≠ i' := fun h => hj' (congrArg Fin.castSucc h)
              exact le_sup_of_le_left
                (le_iSup₂ (f := fun (j' : Fin k) (_ : j' ≠ i') => U_init j') j' hj'')
            · refine sup_le ?_ ?_
              · refine iSup₂_le fun j' hj' => ?_
                have h_ne : j'.castSucc ≠ i'.castSucc := fun h => hj' (Fin.castSucc_injective k h)
                exact le_iSup₂ (f := fun (j : Fin (k + 1)) (_ : j ≠ i'.castSucc) => U j)
                  j'.castSucc h_ne
              · exact le_iSup₂ (f := fun (j : Fin (k + 1)) (_ : j ≠ i'.castSucc) => U j)
                  (Fin.last k) (Fin.castSucc_ne_last i').symm
          rw [h_sup_split_i, disjoint_iff]
          apply eq_bot_iff.mpr
          intro x hx
          rcases hx with ⟨hx_i, hx_sup⟩
          change x ∈ (⨆ j' : Fin k, ⨆ (_ : j' ≠ i'), U_init j') ⊔ U (Fin.last k) at hx_sup
          rw [Submodule.mem_sup] at hx_sup
          rcases hx_sup with ⟨y, hy, z, hz, hyz⟩
          have hz_mem : z ∈ (⨆ j : Fin k, U_init j) := by
            have h_eq_z : z = x - y := by
              rw [← hyz]; simp
            rw [h_eq_z]
            apply Submodule.sub_mem
            · exact le_iSup U_init i' hx_i
            · exact iSup₂_le (fun j' _ => le_iSup U_init j') hy
          have hz_zero : z = 0 := by
            have : z ∈ (⨆ j : Fin k, U_init j) ⊓ U (Fin.last k) := ⟨hz_mem, hz⟩
            rw [disjoint_iff.mp h_disj] at this
            exact this
          have hx_eq_y : x = y := by
            rw [← hyz, hz_zero, add_zero]
          have : x ∈ U_init i' ⊓ (⨆ (j' : Fin k) (_ : j' ≠ i'), U_init j') :=
            ⟨hx_i, hx_eq_y ▸ hy⟩
          rw [disjoint_iff.mp (h_init_indep i')] at this
          exact this
      · intro h_indep
        have h_init_indep : iSupIndep U_init := h_indep.comp (Fin.castSucc_injective k)
        have h_init_eq :
            Module.finrank F ↥(⨆ j : Fin k, U_init j) =
              ∑ j : Fin k, Module.finrank F (U_init j) :=
          (ih U_init).mpr h_init_indep
        have h_disj : Disjoint (⨆ j : Fin k, U_init j) (U (Fin.last k)) := by
          have h_last := iSupIndep_def.mp h_indep (Fin.last k)
          have h_sup_ne : (⨆ (j : Fin (k + 1)) (_ : j ≠ Fin.last k), U j) =
              ⨆ j : Fin k, U_init j := by
            apply le_antisymm
            · refine iSup₂_le fun j hj => ?_
              obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
              exact le_iSup U_init j'
            · refine iSup_le fun j' => ?_
              exact le_iSup₂ (f := fun (j : Fin (k + 1)) (_ : j ≠ Fin.last k) => U j)
                j'.castSucc (Fin.castSucc_ne_last j')
          rw [h_sup_ne] at h_last
          exact h_last.symm
        have h_inf_zero :
            Module.finrank F ↥((⨆ j : Fin k, U_init j) ⊓ U (Fin.last k)) = 0 := by
          rw [disjoint_iff.mp h_disj, finrank_bot]
        rw [h_split, h_sum_split]
        omega
  exact h_ind m V_sub

end Proposition2

section Proposition3

/--
Establishes that for two finite-dimensional subspaces `V₁` and `V₂` of an arbitrary vector
space `V`, `dim (V₁ + V₂) = dim V₁ + dim V₂` holds if and only if `V₁ ∩ V₂ = {0}`.
-/
theorem two_subspace_direct_sum_equality_criterion
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (V₁ V₂ : Submodule F V)
    (h_fd₁ : Module.Finite F V₁)
    (h_fd₂ : Module.Finite F V₂) :
    Module.finrank F ↥(V₁ ⊔ V₂) = Module.finrank F V₁ + Module.finrank F V₂ ↔
      V₁ ⊓ V₂ = ⊥ := by
  have : Module.Finite F V₁ := h_fd₁
  have : Module.Finite F V₂ := h_fd₂
  have h_dim_formula := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
  constructor
  · intro h_eq
    have h_inf_zero : Module.finrank F ↥(V₁ ⊓ V₂) = 0 := by omega
    exact (Submodule.finrank_eq_zero).mp h_inf_zero
  · intro h_inf_bot
    have h_inf_zero : Module.finrank F ↥(V₁ ⊓ V₂) = 0 := by
      rw [h_inf_bot, finrank_bot]
    omega

end Proposition3

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the premises of Propositions 1, 2, and 3 are jointly satisfiable inside the
infinite-dimensional polynomial space `Polynomial ℝ` with non-trivial subspaces.
-/
lemma subadditivity_dim_direct_sum_witness :
    ∃ (V₁ V₂ : Submodule ℝ (Polynomial ℝ)),
      Module.Finite ℝ V₁ ∧
      Module.Finite ℝ V₂ ∧
      V₁ ≠ ⊥ ∧
      V₂ ≠ ⊥ ∧
      V₁ ⊓ V₂ = ⊥ := by
  let V₁ : Submodule ℝ (Polynomial ℝ) := Submodule.span ℝ {1}
  let V₂ : Submodule ℝ (Polynomial ℝ) := Submodule.span ℝ {Polynomial.X}
  refine ⟨V₁, V₂, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · intro h_bot
    have h_mem : (1 : Polynomial ℝ) ∈ V₁ := Submodule.subset_span rfl
    rw [h_bot] at h_mem
    exact one_ne_zero h_mem
  · intro h_bot
    have h_mem : (Polynomial.X : Polynomial ℝ) ∈ V₂ := Submodule.subset_span rfl
    rw [h_bot] at h_mem
    exact Polynomial.X_ne_zero h_mem
  · rw [eq_bot_iff]
    intro p hp
    rcases hp with ⟨hp₁, hp₂⟩
    change p ∈ V₁ at hp₁
    change p ∈ V₂ at hp₂
    rw [Submodule.mem_span_singleton] at hp₁ hp₂
    rcases hp₁ with ⟨a, rfl⟩
    rcases hp₂ with ⟨b, hb⟩
    have h_coeff : (b • (Polynomial.X : Polynomial ℝ)).coeff 0 =
        (a • (1 : Polynomial ℝ)).coeff 0 := congrArg (fun q => q.coeff 0) hb
    simp [Polynomial.coeff_X_zero] at h_coeff
    simp [h_coeff]

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.subadditivity_of_dimension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subadditivity_of_dimension

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.direct_sum_equality_criterion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms direct_sum_equality_criterion

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.two_subspace_direct_sum_equality_criterion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_subspace_direct_sum_equality_criterion

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.subadditivity_dim_direct_sum_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subadditivity_dim_direct_sum_witness

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3
