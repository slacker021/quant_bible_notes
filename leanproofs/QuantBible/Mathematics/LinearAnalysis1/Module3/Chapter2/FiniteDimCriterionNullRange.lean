-- Zone 1: Targeted Imports
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3, Chapter 2 — Null Spaces and Ranges
# Target: Proposition: Finite-Dimensionality Criterion from Null Space and Range
# Markdown Proof: [[Proof of Finite-Dimensionality Criterion from Null Space and Range]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Section 3B (Null Spaces and Ranges) (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from `𝔽 ∈ {ℝ, ℂ}` to an arbitrary field `𝔽`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`,
  `[AddCommGroup W]`, `[Module 𝔽 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter2

-- Zone 5: Primary Target Theorem
/--
If both the null space (kernel) and the range of a linear map `T : V →ₗ[𝔽] W` are
finite-dimensional, then the domain `V` is finite-dimensional.
-/
theorem finite_dim_criterion_null_range
    {𝔽 : Type*} [Field 𝔽]
    {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
    (T : V →ₗ[𝔽] W)
    (h_ker_fd : Module.Finite 𝔽 (LinearMap.ker T))
    (h_range_fd : Module.Finite 𝔽 (LinearMap.range T)) :
    Module.Finite 𝔽 V := by
  classical
  -- Milestone 1: Extract finite generating sets for ker T and range T.
  have h_ker_fg : (LinearMap.ker T).FG :=
    (Submodule.fg_top (LinearMap.ker T)).mp h_ker_fd.fg_top
  have h_range_fg : (LinearMap.range T).FG :=
    (Submodule.fg_top (LinearMap.range T)).mp h_range_fd.fg_top
  obtain ⟨s_ker, hs_ker⟩ := h_ker_fg
  obtain ⟨s_range, hs_range⟩ := h_range_fg
  -- Milestone 2: Lift each generator of range T to a preimage in V.
  let lift : W → V := fun w =>
    if hw : w ∈ LinearMap.range T then Classical.choose hw else 0
  have h_lift_spec : ∀ w ∈ s_range, T (lift w) = w := by
    intro w hw
    have hw_mem : w ∈ LinearMap.range T := by
      rw [← hs_range]
      exact Submodule.subset_span hw
    simp only [lift, dite_eq_left hw_mem]
    exact Classical.choose_spec hw_mem
  let s_lift : Finset V := s_range.image lift
  -- Milestone 3: Show that s_ker ∪ s_lift spans all of V.
  have h_top_span : Submodule.span 𝔽 ((s_ker ∪ s_lift : Finset V) : Set V) = ⊤ := by
    refine le_antisymm le_top ?_
    intro v _
    -- Decompose T v as a linear combination of elements of s_range.
    have h_Tv_mem : T v ∈ Submodule.span 𝔽 (s_range : Set W) := by
      rw [hs_range]
      exact ⟨v, rfl⟩
    -- Obtain a vector u_lift in span(s_lift) with T u_lift = T v.
    have h_exists_lift : ∃ u_lift ∈ Submodule.span 𝔽 (s_lift : Set V), T u_lift = T v := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ h_Tv_mem
      · intro w hw
        refine ⟨lift w, ?_, h_lift_spec w hw⟩
        exact Submodule.subset_span (Finset.mem_image_of_mem lift hw)
      · exact ⟨0, Submodule.zero_mem _, map_zero T⟩
      · intro x y _ _ hx hy
        obtain ⟨ux, hux_mem, hux_eq⟩ := hx
        obtain ⟨uy, huy_mem, huy_eq⟩ := hy
        refine ⟨ux + uy, Submodule.add_mem _ hux_mem huy_mem, ?_⟩
        rw [map_add, hux_eq, huy_eq]
      · intro c x _ hx
        obtain ⟨ux, hux_mem, hux_eq⟩ := hx
        refine ⟨c • ux, Submodule.smul_mem _ c hux_mem, ?_⟩
        rw [map_smul, hux_eq]
    obtain ⟨u_lift, hu_lift_mem, hu_lift_eq⟩ := h_exists_lift
    -- Then v - u_lift lies in ker T = span(s_ker).
    have h_diff_ker : v - u_lift ∈ LinearMap.ker T := by
      change T (v - u_lift) = 0
      rw [map_sub, hu_lift_eq, sub_self]
    have h_diff_span_ker : v - u_lift ∈ Submodule.span 𝔽 (s_ker : Set V) := by
      rw [hs_ker]
      exact h_diff_ker
    -- Combine both parts inside span(s_ker ∪ s_lift).
    have h_part1 : v - u_lift ∈ Submodule.span 𝔽 ((s_ker ∪ s_lift : Finset V) : Set V) := by
      refine Submodule.span_mono ?_ h_diff_span_ker
      intro x hx
      exact Finset.mem_union_left s_lift hx
    have h_part2 : u_lift ∈ Submodule.span 𝔽 ((s_ker ∪ s_lift : Finset V) : Set V) := by
      refine Submodule.span_mono ?_ hu_lift_mem
      intro x hx
      exact Finset.mem_union_right s_ker hx
    have h_sum : (v - u_lift) + u_lift ∈ Submodule.span 𝔽 ((s_ker ∪ s_lift : Finset V) : Set V) :=
      Submodule.add_mem _ h_part1 h_part2
    rwa [sub_add_cancel] at h_sum
  exact ⟨⟨s_ker ∪ s_lift, h_top_span⟩⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `finite_dim_criterion_null_range` are jointly satisfiable
by the explicit projection `T : ℝ³ →ₗ[ℝ] ℝ²`, `(x₀, x₁, x₂) ↦ (x₀, x₁)`, which has both
a nontrivial null space and a nontrivial range.
-/
lemma finite_dim_criterion_null_range_witness :
    ∃ (T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      Module.Finite ℝ (LinearMap.ker T) ∧
      Module.Finite ℝ (LinearMap.range T) ∧
      LinearMap.ker T ≠ ⊥ ∧
      LinearMap.range T ≠ ⊥ := by
  let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x i => x i.castSucc
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h_ker_ne : LinearMap.ker T ≠ ⊥ := by
    intro h_bot
    let e2 : Fin 3 → ℝ := fun i => if i = 2 then 1 else 0
    have he2_ker : e2 ∈ LinearMap.ker T := by
      ext i
      change e2 i.castSucc = 0
      fin_cases i <;> simp [e2]
    rw [h_bot] at he2_ker
    have h_zero : e2 2 = 0 := congrFun he2_ker 2
    simp [e2] at h_zero
  have h_range_ne : LinearMap.range T ≠ ⊥ := by
    intro h_bot
    let e0 : Fin 3 → ℝ := fun i => if i = 0 then 1 else 0
    have h_mem : T e0 ∈ LinearMap.range T := ⟨e0, rfl⟩
    rw [h_bot] at h_mem
    have h_zero : T e0 0 = 0 := congrFun h_mem 0
    simp [T, e0] at h_zero
  exact ⟨T, inferInstance, inferInstance, h_ker_ne, h_range_ne⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.finite_dim_criterion_null_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finite_dim_criterion_null_range

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.finite_dim_criterion_null_range_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finite_dim_criterion_null_range_witness

end QuantBible.LinearAnalysis1.Module3.Chapter2
