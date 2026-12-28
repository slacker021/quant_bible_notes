import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.NormNum

/-!
# Volume: Linear Analysis 1
# Chapter: Module 5 - Eigenvalues and Eigenvectors, Chapter 1 - Invariant Subspaces
# Target: Proposition: Lattice Closure of Invariant Subspaces under Sums and Arbitrary Intersections
# Markdown Proof:
  [[Proof of Lattice Closure of Invariant Subspaces under Sums and Arbitrary Intersections.md]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 5,
  ISBN: 978-3-031-41025-3
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from `ℝ`/`ℂ` to an arbitrary scalar field `F`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter1

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

section Part1

/--
Establishes that the finite sum (supremum in the subspace lattice) of a positive
number of `T`-invariant subspaces is itself `T`-invariant.
-/
theorem invariant_subspace_finite_sum_closure
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (T : V →ₗ[F] V)
    (m : ℕ)
    (hm : 0 < m)
    (V_sub : Fin m → Submodule F V)
    (h_inv : ∀ k : Fin m, ∀ v ∈ V_sub k, T v ∈ V_sub k) :
    ∀ w ∈ (⨆ k : Fin m, V_sub k), T w ∈ (⨆ k : Fin m, V_sub k) := by
  have _ : 0 < m := hm
  intro w hw
  -- Milestone 1: Express invariance of each summand as `map T (V_sub k) ≤ V_sub k`.
  have h_map_le : ∀ k : Fin m, Submodule.map T (V_sub k) ≤ V_sub k := by
    intro k
    rintro _ ⟨v, hv, rfl⟩
    exact h_inv k v hv
  -- Milestone 2: Propagate the inclusion through the supremum of the finite family.
  have h_sup_le : Submodule.map T (⨆ k : Fin m, V_sub k) ≤ ⨆ k : Fin m, V_sub k := by
    rw [Submodule.map_iSup]
    refine iSup_le fun k => ?_
    exact le_trans (h_map_le k) (le_iSup V_sub k)
  -- Milestone 3: Apply the inclusion to `T w` as the image of `w`.
  exact h_sup_le ⟨w, hw, rfl⟩

end Part1

section Part2

/--
Establishes that the arbitrary intersection (infimum in the subspace lattice) of a
nonempty family of `T`-invariant subspaces is itself `T`-invariant.
-/
theorem invariant_subspace_iInf_closure
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {A : Type*}
    (h_ne : Nonempty A)
    (T : V →ₗ[F] V)
    (U_sub : A → Submodule F V)
    (h_inv : ∀ α : A, ∀ u ∈ U_sub α, T u ∈ U_sub α) :
    ∀ u ∈ (⨅ α : A, U_sub α), T u ∈ (⨅ α : A, U_sub α) := by
  have _ : Nonempty A := h_ne
  intro u hu
  -- Milestone 1: Unpack membership in the arbitrary intersection.
  have h_mem_all : ∀ α : A, u ∈ U_sub α := (Submodule.mem_iInf U_sub).mp hu
  -- Milestone 2: Apply `T`-invariance to each component subspace.
  have h_T_mem_all : ∀ α : A, T u ∈ U_sub α := by
    intro α
    exact h_inv α u (h_mem_all α)
  -- Milestone 3: Reassemble membership in the intersection.
  exact (Submodule.mem_iInf U_sub).mpr h_T_mem_all

end Part2

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the premises of both `invariant_subspace_finite_sum_closure` and
`invariant_subspace_iInf_closure` are jointly satisfiable on `ℝ³` with the diagonal
operator `T(x₁, x₂, x₃) = (x₁, 2x₂, 0)`.
-/
lemma lattice_closure_invariant_subspaces_witness :
    ∃ (T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
      (V_sub : Fin 2 → Submodule ℝ (Fin 3 → ℝ))
      (U_sub : Fin 2 → Submodule ℝ (Fin 3 → ℝ)),
      (∀ k : Fin 2, ∀ v ∈ V_sub k, T v ∈ V_sub k) ∧
      (∀ α : Fin 2, ∀ u ∈ U_sub α, T u ∈ U_sub α) ∧
      (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ v ∈ (⨆ k : Fin 2, V_sub k)) ∧
      (∃ u : Fin 3 → ℝ, u ≠ 0 ∧ u ∈ (⨅ α : Fin 2, U_sub α)) := by
  let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun x i =>
        match i with
        | 0 => x 0
        | 1 => 2 * x 1
        | 2 => 0
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp [mul_left_comm] }
  let e1 : Fin 3 → ℝ := fun i => match i with | 0 => 1 | 1 => 0 | 2 => 0
  let e2 : Fin 3 → ℝ := fun i => match i with | 0 => 0 | 1 => 1 | 2 => 0
  let e3 : Fin 3 → ℝ := fun i => match i with | 0 => 0 | 1 => 0 | 2 => 1
  let V_sub : Fin 2 → Submodule ℝ (Fin 3 → ℝ) := fun k =>
    match k with
    | 0 => Submodule.span ℝ {e1}
    | 1 => Submodule.span ℝ {e2}
  let U_sub : Fin 2 → Submodule ℝ (Fin 3 → ℝ) := fun α =>
    match α with
    | 0 => Submodule.span ℝ {e1, e2}
    | 1 => Submodule.span ℝ {e2, e3}
  have hTe1 : T e1 = e1 := by
    ext i
    fin_cases i <;> simp [T, e1]
  have hTe2 : T e2 = (2 : ℝ) • e2 := by
    ext i
    fin_cases i <;> simp [T, e2]
  have hTe3 : T e3 = 0 := by
    ext i
    fin_cases i <;> simp [T, e3]
  refine ⟨T, V_sub, U_sub, ?_, ?_, ?_, ?_⟩
  · intro k v hv
    fin_cases k
    · rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
      rw [map_smul, hTe1]
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    · rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
      rw [map_smul, hTe2, smul_smul]
      exact Submodule.smul_mem _ (c * 2) (Submodule.subset_span rfl)
  · intro α u hu
    fin_cases α
    · refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro x (rfl | rfl)
        · rw [hTe1]; exact Submodule.subset_span (by simp)
        · rw [hTe2]; exact Submodule.smul_mem _ 2 (Submodule.subset_span (by simp))
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
    · refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro x (rfl | rfl)
        · rw [hTe2]; exact Submodule.smul_mem _ 2 (Submodule.subset_span (by simp))
        · rw [hTe3]; exact Submodule.zero_mem _
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  · refine ⟨e1, ?_, ?_⟩
    · intro h
      have h0 : e1 0 = 0 := congrFun h 0
      norm_num [e1] at h0
    · exact Submodule.mem_iSup_of_mem (0 : Fin 2) (Submodule.subset_span rfl)
  · refine ⟨e2, ?_, ?_⟩
    · intro h
      have h1 : e2 1 = 0 := congrFun h 1
      norm_num [e2] at h1
    · refine (Submodule.mem_iInf U_sub).mpr ?_
      intro α
      fin_cases α
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.invariant_subspace_finite_sum_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invariant_subspace_finite_sum_closure

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.invariant_subspace_iInf_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invariant_subspace_iInf_closure

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.lattice_closure_invariant_subspaces_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lattice_closure_invariant_subspaces_witness

end QuantBible.LinearAnalysis1.Module5.Chapter1
