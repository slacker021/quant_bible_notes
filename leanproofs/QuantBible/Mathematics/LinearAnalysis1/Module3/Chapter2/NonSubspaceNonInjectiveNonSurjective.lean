-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings / Chapter 2
# Target: Propositions 1 and 2: Non-Subspace Property of Non-Injective and
  Non-Surjective Linear Maps
# Markdown Proof:
  [[Proof of Non-Subspace Property of Non-Injective and Non-Surjective Linear Maps]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th Edition, 2024,
  Chapter 3B, Exercises 11 and 12 (ISBN: 978-3-031-41026-0)
# Signature Fidelity Note: The Markdown statement assumes `F ∈ {ℝ, ℂ}`.
  The Lean formalization generalizes the scalar field to any `[Field F]`, which
  strictly includes `ℝ` and `ℂ`. Additional Lean-only technical typeclasses:
  `[AddCommGroup V]`, `[Module F V]`, `[AddCommGroup W]`, `[Module F W]`,
  `[FiniteDimensional F V]`, `[FiniteDimensional F W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2

section Proposition1

variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]

/--
Establishes that when `2 ≤ finrank F V ≤ finrank F W`, the set of non-injective
linear maps `V →ₗ[F] W` is not a subspace of `V →ₗ[F] W`.
-/
theorem non_injective_not_subspace
    (h_dim_V : 2 ≤ Module.finrank F V)
    (h_dim_VW : Module.finrank F V ≤ Module.finrank F W) :
    ¬ ∃ U : Submodule F (V →ₗ[F] W),
        (U : Set (V →ₗ[F] W)) = {T : V →ₗ[F] W | ¬ Function.Injective T} := by
  rintro ⟨U, hU⟩
  set n := Module.finrank F V
  set m := Module.finrank F W
  let bV : Module.Basis (Fin n) F V := Module.finBasis F V
  let bW : Module.Basis (Fin m) F W := Module.finBasis F W
  let emb : Fin n → Fin m := fun k => ⟨k.val, lt_of_lt_of_le k.isLt h_dim_VW⟩
  have h_emb_inj : Function.Injective emb := by
    intro i j hij
    exact Fin.ext (congrArg (fun x : Fin m => x.val) hij)
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h_i0_ne_i1 : i0 ≠ i1 := by
    intro h
    have hv : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  -- Define S and T on the basis bV.
  let S : V →ₗ[F] W := bV.constr F (fun k => if k = i1 then 0 else bW (emb k))
  let T : V →ₗ[F] W := bV.constr F (fun k => if k = i1 then bW (emb k) else 0)
  -- Milestone 1: Neither S nor T is injective.
  have h_S_not_inj : ¬ Function.Injective S := by
    intro h_inj
    have h_zero : S (bV i1) = S 0 := by
      simp only [S, Module.Basis.constr_basis, map_zero, ite_true]
    have h_eq : bV i1 = 0 := h_inj h_zero
    exact bV.ne_zero i1 h_eq
  have h_T_not_inj : ¬ Function.Injective T := by
    intro h_inj
    have h_zero : T (bV i0) = T 0 := by
      simp only [T, Module.Basis.constr_basis, map_zero, h_i0_ne_i1, ite_false]
    have h_eq : bV i0 = 0 := h_inj h_zero
    exact bV.ne_zero i0 h_eq
  -- Milestone 2: Both S and T belong to U.
  have h_S_mem : S ∈ U := by
    change S ∈ (U : Set (V →ₗ[F] W))
    rw [hU]
    exact h_S_not_inj
  have h_T_mem : T ∈ U := by
    change T ∈ (U : Set (V →ₗ[F] W))
    rw [hU]
    exact h_T_not_inj
  -- Milestone 3: S + T is injective because it maps bV k to bW (emb k).
  have h_ST_apply : ∀ k : Fin n, (S + T) (bV k) = bW (emb k) := by
    intro k
    simp only [LinearMap.add_apply, S, T, Module.Basis.constr_basis]
    by_cases hk : k = i1 <;> simp [hk]
  have h_ST_inj : Function.Injective (S + T) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h_repr : ∑ k : Fin n, bV.repr v k • bV k = v := bV.sum_repr v
    have h_sum_zero : ∑ k : Fin n, bV.repr v k • bW (emb k) = 0 := by
      calc
        ∑ k : Fin n, bV.repr v k • bW (emb k)
            = ∑ k : Fin n, bV.repr v k • (S + T) (bV k) := by
                refine Finset.sum_congr rfl ?_
                intro k _
                rw [h_ST_apply k]
        _ = (S + T) (∑ k : Fin n, bV.repr v k • bV k) := by
                rw [map_sum]
                refine Finset.sum_congr rfl ?_
                intro k _
                rw [map_smul]
        _ = (S + T) v := by rw [h_repr]
        _ = 0 := hv
    have h_lin_indep : LinearIndependent F (bW ∘ emb) := bW.linearIndependent.comp emb h_emb_inj
    have h_coeff_zero : ∀ k : Fin n, bV.repr v k = 0 :=
      (Fintype.linearIndependent_iff.mp h_lin_indep) (bV.repr v) h_sum_zero
    rw [← h_repr]
    simp [h_coeff_zero]
  -- Milestone 4: Closure of U under addition yields a contradiction.
  have h_ST_mem : S + T ∈ U := U.add_mem h_S_mem h_T_mem
  have h_ST_not_inj : ¬ Function.Injective (S + T) := by
    change S + T ∈ (U : Set (V →ₗ[F] W)) at h_ST_mem
    rw [hU] at h_ST_mem
    exact h_ST_mem
  exact h_ST_not_inj h_ST_inj

end Proposition1

section Proposition2

variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]

/--
Establishes that when `2 ≤ finrank F W ≤ finrank F V`, the set of non-surjective
linear maps `V →ₗ[F] W` is not a subspace of `V →ₗ[F] W`.
-/
theorem non_surjective_not_subspace
    (h_dim_W : 2 ≤ Module.finrank F W)
    (h_dim_WV : Module.finrank F W ≤ Module.finrank F V) :
    ¬ ∃ U : Submodule F (V →ₗ[F] W),
        (U : Set (V →ₗ[F] W)) = {T : V →ₗ[F] W | ¬ Function.Surjective T} := by
  rintro ⟨U, hU⟩
  set n := Module.finrank F V
  set m := Module.finrank F W
  let bV : Module.Basis (Fin n) F V := Module.finBasis F V
  let bW : Module.Basis (Fin m) F W := Module.finBasis F W
  let emb : Fin m → Fin n := fun k => ⟨k.val, lt_of_lt_of_le k.isLt h_dim_WV⟩
  let j0 : Fin m := ⟨0, by omega⟩
  let j1 : Fin m := ⟨1, by omega⟩
  have h_j0_ne_j1 : j0 ≠ j1 := by
    intro h
    have hv : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  -- Define S and T on the basis bV.
  let S : V →ₗ[F] W := bV.constr F (fun k =>
    if k.val = 0 then bW j0 else 0)
  let T : V →ₗ[F] W := bV.constr F (fun k =>
    if h : 1 ≤ k.val ∧ k.val < m then bW ⟨k.val, h.2⟩ else 0)
  -- Milestone 1: S is not surjective because bW j1 is not in range S.
  have h_S_not_surj : ¬ Function.Surjective S := by
    intro h_surj
    rcases h_surj (bW j1) with ⟨v, hv⟩
    have h_coord : bW.repr (S v) j1 = 0 := by
      have h_repr : ∑ k : Fin n, bV.repr v k • bV k = v := bV.sum_repr v
      rw [← h_repr]
      simp only [map_sum, map_smul, S, Module.Basis.constr_basis]
      have h_app : ∀ (s : Finset (Fin n)) (f : Fin n → Fin m →₀ F),
          (∑ k ∈ s, f k) j1 = ∑ k ∈ s, f k j1 := by
        intro s f
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => simp
      rw [h_app]
      refine Finset.sum_eq_zero ?_
      intro k _
      by_cases hk0 : k.val = 0
      · simp [hk0, Module.Basis.repr_self, h_j0_ne_j1.symm]
      · simp [hk0]
    rw [hv, Module.Basis.repr_self, Finsupp.single_eq_same] at h_coord
    exact one_ne_zero h_coord
  -- Milestone 2: T is not surjective because bW j0 is not in range T.
  have h_T_not_surj : ¬ Function.Surjective T := by
    intro h_surj
    rcases h_surj (bW j0) with ⟨v, hv⟩
    have h_coord : bW.repr (T v) j0 = 0 := by
      have h_repr : ∑ k : Fin n, bV.repr v k • bV k = v := bV.sum_repr v
      rw [← h_repr]
      simp only [map_sum, map_smul, T, Module.Basis.constr_basis]
      have h_app : ∀ (s : Finset (Fin n)) (f : Fin n → Fin m →₀ F),
          (∑ k ∈ s, f k) j0 = ∑ k ∈ s, f k j0 := by
        intro s f
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => simp
      rw [h_app]
      refine Finset.sum_eq_zero ?_
      intro k _
      by_cases hk : 1 ≤ k.val ∧ k.val < m
      · have h_ne : (⟨k.val, hk.2⟩ : Fin m) ≠ j0 := by
          intro heq
          have hv0 : k.val = 0 := congrArg Fin.val heq
          omega
        simp [hk, Module.Basis.repr_self, h_ne.symm]
      · simp [hk]
    rw [hv, Module.Basis.repr_self, Finsupp.single_eq_same] at h_coord
    exact one_ne_zero h_coord
  -- Milestone 3: Both S and T belong to U.
  have h_S_mem : S ∈ U := by
    change S ∈ (U : Set (V →ₗ[F] W))
    rw [hU]
    exact h_S_not_surj
  have h_T_mem : T ∈ U := by
    change T ∈ (U : Set (V →ₗ[F] W))
    rw [hU]
    exact h_T_not_surj
  -- Milestone 4: S + T is surjective because it maps bV (emb j) to bW j for every j : Fin m.
  have h_ST_apply : ∀ j : Fin m, (S + T) (bV (emb j)) = bW j := by
    intro j
    simp only [LinearMap.add_apply, S, T, Module.Basis.constr_basis]
    by_cases hj0 : j.val = 0
    · have hj_eq : j = j0 := Fin.ext hj0
      rw [hj_eq]
      simp [emb, j0]
    · have hj_range : 1 ≤ j.val ∧ j.val < m := ⟨by omega, j.isLt⟩
      simp [emb, hj0, hj_range]
  have h_ST_surj : Function.Surjective (S + T) := by
    intro w
    refine ⟨∑ j : Fin m, bW.repr w j • bV (emb j), ?_⟩
    calc
      (S + T) (∑ j : Fin m, bW.repr w j • bV (emb j))
          = ∑ j : Fin m, bW.repr w j • (S + T) (bV (emb j)) := by
              simp [map_sum, map_smul]
      _ = ∑ j : Fin m, bW.repr w j • bW j := by
              refine Finset.sum_congr rfl ?_
              intro j _
              rw [h_ST_apply j]
      _ = w := bW.sum_repr w
  -- Milestone 5: Closure of U under addition yields a contradiction.
  have h_ST_mem : S + T ∈ U := U.add_mem h_S_mem h_T_mem
  have h_ST_not_surj : ¬ Function.Surjective (S + T) := by
    change S + T ∈ (U : Set (V →ₗ[F] W)) at h_ST_mem
    rw [hU] at h_ST_mem
    exact h_ST_mem
  exact h_ST_not_surj h_ST_surj

end Proposition2

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of both `non_injective_not_subspace` and
`non_surjective_not_subspace` are jointly satisfiable on `V = W = Fin 2 → ℝ`,
with explicit non-injective and non-surjective maps `S(x₁, x₂) = (x₁, 0)` and
`T(x₁, x₂) = (0, x₂)` whose sum is the identity map.
-/
lemma non_subspace_witness :
    2 ≤ Module.finrank ℝ (Fin 2 → ℝ) ∧
    ∃ S T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ),
      ¬ Function.Injective S ∧
      ¬ Function.Injective T ∧
      ¬ Function.Surjective S ∧
      ¬ Function.Surjective T ∧
      Function.Injective (S + T) ∧
      Function.Surjective (S + T) := by
  refine ⟨by simp, ?_⟩
  let S : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x i => if i = 0 then x 0 else 0
      map_add' := fun x y => by ext i; by_cases hi : i = 0 <;> simp [hi]
      map_smul' := fun c x => by ext i; by_cases hi : i = 0 <;> simp [hi] }
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x i => if i = 1 then x 1 else 0
      map_add' := fun x y => by ext i; by_cases hi : i = 1 <;> simp [hi]
      map_smul' := fun c x => by ext i; by_cases hi : i = 1 <;> simp [hi] }
  refine ⟨S, T, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h_inj
    have h_eq : (fun i : Fin 2 => if i = 1 then (1 : ℝ) else 0) = 0 := by
      apply h_inj
      ext i
      fin_cases i <;> simp [S]
    have h1 : (1 : ℝ) = 0 := by
      have := congrFun h_eq 1
      simp at this
    exact one_ne_zero h1
  · intro h_inj
    have h_eq : (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) = 0 := by
      apply h_inj
      ext i
      fin_cases i <;> simp [T]
    have h1 : (1 : ℝ) = 0 := by
      have := congrFun h_eq 0
      simp at this
    exact one_ne_zero h1
  · intro h_surj
    rcases h_surj (fun i : Fin 2 => if i = 1 then (1 : ℝ) else 0) with ⟨x, hx⟩
    have h1 : (0 : ℝ) = 1 := by
      have := congrFun hx 1
      simp [S] at this
    exact zero_ne_one h1
  · intro h_surj
    rcases h_surj (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) with ⟨x, hx⟩
    have h1 : (0 : ℝ) = 1 := by
      have := congrFun hx 0
      simp [T] at this
    exact zero_ne_one h1
  · have h_id : S + T = LinearMap.id := by
      ext x i
      fin_cases i <;> simp [S, T]
    rw [h_id]
    exact Function.injective_id
  · have h_id : S + T = LinearMap.id := by
      ext x i
      fin_cases i <;> simp [S, T]
    rw [h_id]
    exact Function.surjective_id

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.non_injective_not_subspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms non_injective_not_subspace

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.non_surjective_not_subspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms non_surjective_not_subspace

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.non_subspace_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms non_subspace_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2
