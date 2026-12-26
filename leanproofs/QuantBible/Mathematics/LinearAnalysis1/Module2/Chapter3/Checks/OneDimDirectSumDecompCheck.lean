import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.OneDimDirectSumDecomp

/-!
# Audit File: OneDimDirectSumDecomp
# Markdown Proof: [[Proof of One-Dimensional Direct-Sum Decomposition]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Shows that merely having two 1-dimensional subspaces of `ℝ²` does not force
-- an internal direct sum when they are not independent (here both equal `span {e0}`).
/--
Exhibits two one-dimensional subspaces `U : Fin 2 → Submodule ℝ (Fin 2 → ℝ)`
that fail to form an internal direct sum of `ℝ²`.
-/
lemma one_dim_direct_sum_decomp_sensitivity_counterexample :
    ∃ (U : Fin 2 → Submodule ℝ (Fin 2 → ℝ)),
      (∀ k, Module.finrank ℝ (U k) = 1) ∧
      ¬ DirectSum.IsInternal U := by
  let e0 : Fin 2 → ℝ := fun i => if i = 0 then (1 : ℝ) else 0
  let U : Fin 2 → Submodule ℝ (Fin 2 → ℝ) := fun _ => Submodule.span ℝ {e0}
  refine ⟨U, ?_, ?_⟩
  · intro k
    have h_ne : e0 ≠ 0 := by
      intro h0
      have := congrFun h0 0
      simp [e0] at this
    have h_indep_k : LinearIndependent ℝ (fun _ : Unit => e0) :=
      linearIndependent_unique_iff.mpr h_ne
    have h_span_k : ⊤ ≤ Submodule.span ℝ (Set.range (fun _ : Unit => (⟨e0, Submodule.subset_span rfl⟩ : U k))) := by
      rintro ⟨x, hx⟩ _
      rw [Submodule.mem_span_singleton] at hx
      rcases hx with ⟨c, rfl⟩
      have h_range : Set.range (fun _ : Unit => (⟨e0, Submodule.subset_span rfl⟩ : U k)) =
          {(⟨e0, Submodule.subset_span rfl⟩ : U k)} := by
        ext u; simp
      rw [h_range, Submodule.mem_span_singleton]
      exact ⟨c, rfl⟩
    have h_indep_sub : LinearIndependent ℝ (fun _ : Unit => (⟨e0, Submodule.subset_span rfl⟩ : U k)) :=
      h_indep_k.of_comp (U k).subtype
    let bk : Module.Basis Unit ℝ (U k) := Module.Basis.mk h_indep_sub h_span_k
    rw [Module.finrank_eq_card_basis bk]
    simp
  · intro h_int
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h_int
    have h_indep : iSupIndep U := h_int.1
    rw [iSupIndep_def] at h_indep
    have h_disj := h_indep 0
    have h_mem_0 : e0 ∈ U 0 := Submodule.subset_span rfl
    have h_mem_sup : e0 ∈ ⨆ (j : Fin 2) (_ : j ≠ 0), U j := by
      exact Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (by decide) (Submodule.subset_span rfl))
    have h_zero : e0 = 0 := by
      have := (disjoint_iff_inf_le.mp h_disj) ⟨h_mem_0, h_mem_sup⟩
      simpa using this
    have h_one := congrFun h_zero 0
    simp [e0] at h_one

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (𝔽 : Type*) [Field 𝔽]
    (V : Type*) [AddCommGroup V] [Module 𝔽 V]
    [FiniteDimensional 𝔽 V]
    (h_pos : 1 ≤ Module.finrank 𝔽 V) : True := by
  have _ : 0 < Module.finrank 𝔽 V := h_pos
  fail_if_success
    (have _ : ¬ (∃ (U : Fin (Module.finrank 𝔽 V) → Submodule 𝔽 V),
        (∀ k, Module.finrank 𝔽 (U k) = 1) ∧ DirectSum.IsInternal U) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ (U : Fin (Module.finrank 𝔽 V) → Submodule 𝔽 V),
        (∀ k, Module.finrank 𝔽 (U k) = 1) ∧ DirectSum.IsInternal U) := by omega)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.Checks.one_dim_direct_sum_decomp_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_dim_direct_sum_decomp_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.Checks
