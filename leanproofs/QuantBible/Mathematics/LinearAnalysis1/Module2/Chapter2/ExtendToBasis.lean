-- Zone 1: Targeted Imports (Anchored to lakefile.toml)
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 2 - Finite-Dimensional Vector Spaces / Chapter 2
# Target: Theorem: Every Linearly Independent List Extends to a Basis
# Markdown Proof: [[Proof that Every Linearly Independent List Extends to a Basis]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 2.32
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝔽]` represents `𝔽 ∈ {ℝ, ℂ}`,
  and `[Module.Finite 𝔽 V]` expresses that `V` is finite-dimensional over `𝔽`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2

-- Zone 4: Private Algebraic Helper Lemmas
/--
Appends a vector outside the span of a linearly independent list while
preserving linear independence of the extended list.
-/
private lemma linearIndependent_append_singleton
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    (acc : List V)
    (w : V)
    (h_acc : LinearIndependent 𝔽 (fun i : Fin acc.length => acc.get i))
    (h_nmem : w ∉ Submodule.span 𝔽 {v | v ∈ acc}) :
    LinearIndependent 𝔽 (fun i : Fin (acc ++ [w]).length => (acc ++ [w]).get i) := by
  let e : Fin acc.length ⊕ Unit ≃ Fin (acc ++ [w]).length :=
    { toFun := fun x =>
        match x with
        | Sum.inl i => ⟨i.val, by simp⟩
        | Sum.inr () => ⟨acc.length, by simp⟩
      invFun := fun j =>
        if h : j.val < acc.length then
          Sum.inl ⟨j.val, h⟩
        else
          Sum.inr ()
      left_inv := fun x => by
        cases x with
        | inl i => simp [i.isLt]
        | inr u =>
          cases u
          simp
      right_inv := fun j => by
        by_cases h : j.val < acc.length
        · simp [h]
        · have hj : j.val = acc.length := by
            have := j.isLt
            simp at this
            omega
          apply Fin.ext
          simp [hj] }
  have h_sum :
      LinearIndependent 𝔽 (Sum.elim (fun i : Fin acc.length => acc.get i) (fun _ : Unit => w)) := by
    rw [Fintype.linearIndependent_iff] at h_acc ⊢
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique] at hg
    have hg_unit : g (Sum.inr ()) = 0 := by
      by_contra h_ne
      have h_mem : w ∈ Submodule.span 𝔽 {v | v ∈ acc} := by
        have hw : w = - (g (Sum.inr ()))⁻¹ • ∑ i : Fin acc.length, g (Sum.inl i) • acc.get i := by
          have h1 : g (Sum.inr ()) • w = - ∑ i : Fin acc.length, g (Sum.inl i) • acc.get i :=
            eq_neg_of_add_eq_zero_right hg
          have h2 : (g (Sum.inr ()))⁻¹ • (g (Sum.inr ()) • w) =
              (g (Sum.inr ()))⁻¹ • (- ∑ i : Fin acc.length, g (Sum.inl i) • acc.get i) :=
            congrArg _ h1
          simpa [smul_smul, h_ne, neg_smul] using h2
        rw [hw]
        refine Submodule.smul_mem _ _ (Submodule.sum_mem _ ?_)
        intro i _
        exact Submodule.smul_mem _ _ (Submodule.subset_span (List.get_mem acc i))
      exact h_nmem h_mem
    rw [hg_unit, zero_smul, add_zero] at hg
    intro x
    cases x with
    | inl i => exact h_acc (fun j => g (Sum.inl j)) hg i
    | inr u =>
      cases u
      exact hg_unit
  have h_comp :
      (fun i : Fin (acc ++ [w]).length => (acc ++ [w]).get i) ∘ e =
        Sum.elim (fun i : Fin acc.length => acc.get i) (fun _ : Unit => w) := by
    funext x
    cases x with
    | inl i =>
      simp [e, List.get_eq_getElem, List.getElem_append_left i.isLt]
    | inr u =>
      cases u
      simp [e, List.get_eq_getElem]
  exact (linearIndependent_equiv e).mp (by rwa [h_comp])

/--
Prunes a trailing list `ws` sequentially against a linearly independent prefix
`acc` whose concatenation with `ws` spans `V`, producing a basis list that
keeps `acc` intact as a prefix.
-/
private lemma prune_extends_to_basis
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    (acc ws : List V)
    (h_acc : LinearIndependent 𝔽 (fun i : Fin acc.length => acc.get i))
    (h_span : Submodule.span 𝔽 {v | v ∈ acc ++ ws} = ⊤) :
    ∃ b : List V,
      acc <+: b ∧
      LinearIndependent 𝔽 (fun i : Fin b.length => b.get i) ∧
      Submodule.span 𝔽 {v | v ∈ b} = ⊤ := by
  induction ws generalizing acc with
  | nil =>
    refine ⟨acc, List.prefix_refl acc, h_acc, ?_⟩
    simpa using h_span
  | cons w ws ih =>
    classical
    by_cases h_mem : w ∈ Submodule.span 𝔽 {v | v ∈ acc}
    · have h_span_drop : Submodule.span 𝔽 {v | v ∈ acc ++ ws} = ⊤ := by
        refine top_unique ?_
        rw [← h_span]
        refine Submodule.span_le.mpr ?_
        intro v hv
        simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_cons] at hv
        rcases hv with hv_acc | rfl | hv_ws
        · exact Submodule.subset_span (by simp [hv_acc])
        · have h_sub : Submodule.span 𝔽 {v | v ∈ acc} ≤ Submodule.span 𝔽 {v | v ∈ acc ++ ws} :=
            Submodule.span_mono (by intro x hx; exact List.mem_append_left ws hx)
          exact h_sub h_mem
        · exact Submodule.subset_span (by simp [hv_ws])
      exact ih acc h_acc h_span_drop
    · have h_acc_ext :
          LinearIndependent 𝔽 (fun i : Fin (acc ++ [w]).length => (acc ++ [w]).get i) :=
        linearIndependent_append_singleton acc w h_acc h_mem
      have h_span_ext : Submodule.span 𝔽 {v | v ∈ (acc ++ [w]) ++ ws} = ⊤ := by
        simpa [List.append_assoc] using h_span
      rcases ih (acc ++ [w]) h_acc_ext h_span_ext with ⟨b, h_pref, h_li, h_sp⟩
      exact ⟨b, (List.prefix_append acc [w]).trans h_pref, h_li, h_sp⟩

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Shows that every linearly independent list in a finite-dimensional vector space
over `ℝ` or `ℂ` extends to a basis list containing the original list as a
prefix.
-/
theorem extend_to_basis
    {𝔽 V : Type*}
    [RCLike 𝔽]
    [AddCommGroup V]
    [Module 𝔽 V]
    [Module.Finite 𝔽 V]
    (u : List V)
    (h_lin : LinearIndependent 𝔽 (fun i : Fin u.length => u.get i)) :
    ∃ b : List V,
      u <+: b ∧
      LinearIndependent 𝔽 (fun i : Fin b.length => b.get i) ∧
      Submodule.span 𝔽 {v | v ∈ b} = ⊤ := by
  -- Milestone 1: Obtain a finite spanning list `w` of `V`.
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := 𝔽) (M := V)
  let w : List V := s.toList
  have h_w_span : Submodule.span 𝔽 {v | v ∈ w} = ⊤ := by
    have h_eq : {v | v ∈ w} = (s : Set V) := by
      ext v
      simp [w]
    rw [h_eq]
    exact hs
  -- Milestone 2: Concatenate `u` and `w` and verify the combined list spans `V`.
  have h_concat_span : Submodule.span 𝔽 {v | v ∈ u ++ w} = ⊤ := by
    refine top_unique ?_
    rw [← h_w_span]
    refine Submodule.span_mono ?_
    intro v hv
    exact List.mem_append_right u hv
  -- Milestone 3: Apply sequential pruning to preserve `u` intact while yielding a basis.
  exact prune_extends_to_basis u w h_lin h_concat_span

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the premises of `extend_to_basis` are jointly satisfiable on the
non-trivial space `ℝ²` by the non-empty linearly independent list `[(1, 1)]`.
-/
lemma extend_to_basis_witness :
    ∃ (u : List (Fin 2 → ℝ)),
      u ≠ [] ∧
      Nontrivial (Fin 2 → ℝ) ∧
      LinearIndependent ℝ (fun i : Fin u.length => u.get i) := by
  let u : List (Fin 2 → ℝ) := [![1, 1]]
  refine ⟨u, by simp [u], inferInstance, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 : g ⟨0, by simp [u]⟩ * (1 : ℝ) = 0 := by
    have h_eval := congrFun hg 0
    simpa [u, Fin.sum_univ_one] using h_eval
  have hi : i = ⟨0, by simp [u]⟩ := Fin.eq_zero i
  subst hi
  linarith

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.extend_to_basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extend_to_basis

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.extend_to_basis_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extend_to_basis_witness

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2
