import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 2, Chapter 3 — Dimension
# Target: Proposition: Dimension Lower Bound under Common-Vector Perturbation
# Markdown Proof: [[Proof of Dimension Lower Bound under Common-Vector Perturbation]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 2C
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from `ℝ`/`ℂ` to an arbitrary field `F` so that both scalar fields are
  covered uniformly. Additional Lean-only technical typeclasses: `[Field F]`,
  `[AddCommGroup V]`, and `[Module F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module2.Chapter3

-- Zone 5: Primary Target Theorem
/--
If `v₁, ..., vₘ` is a linearly independent family in a vector space `V` over a field `F`
with `m ≥ 1`, and `w ∈ V`, then `dim(span(v₁ + w, ..., vₘ + w)) ≥ m - 1`.
-/
theorem dim_lower_bound_perturbation
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {m : ℕ}
    (hm : 1 ≤ m)
    (v : Fin m → V)
    (w : V)
    (h_indep : LinearIndependent F v) :
    m - 1 ≤ Module.finrank F (Submodule.span F (Set.range (fun i => v i + w))) := by
  by_cases hm1 : m = 1
  · subst hm1
    simp
  · have hm2 : 2 ≤ m := by omega
    let U : Submodule F V := Submodule.span F (Set.range (fun i => v i + w))
    have : Module.Finite F U := Module.Finite.span_of_finite F (Set.finite_range _)
    let last : Fin m := ⟨m - 1, by omega⟩
    let emb : Fin (m - 1) → Fin m := fun k => ⟨k.val, by omega⟩
    -- Step 1: Construct the difference vectors u_k = (v_k + w) - (v_m + w) in U.
    let u : Fin (m - 1) → U := fun k =>
      ⟨(v (emb k) + w) - (v last + w),
        Submodule.sub_mem U
          (Submodule.subset_span ⟨emb k, rfl⟩)
          (Submodule.subset_span ⟨last, rfl⟩)⟩
    -- Step 2 & 3: Show u is linearly independent in U by cancelling w and applying h_indep.
    have hu : LinearIndependent F u := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc_val : ∑ k : Fin (m - 1), c k • (v (emb k) - v last) = 0 := by
        have h1 : (∑ k : Fin (m - 1), c k • u k).val = 0 := congr_arg Subtype.val hc
        simpa [u, add_sub_add_right_eq_sub] using h1
      let a : Fin m → F := fun j =>
        if hj : j.val < m - 1 then c ⟨j.val, hj⟩ else -(∑ k : Fin (m - 1), c k)
      have h_sum_split :
          ∑ j : Fin m, a j • v j =
            (∑ k : Fin (m - 1), c k • v (emb k)) + (-(∑ k : Fin (m - 1), c k)) • v last := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ last)]
        congr 1
        · refine (Finset.sum_nbij' emb
            (fun j => if hj : j.val < m - 1 then ⟨j.val, hj⟩ else ⟨0, by omega⟩)
            ?_ ?_ ?_ ?_ ?_).symm
          · intro k _
            exact Finset.mem_erase.mpr ⟨by
              intro hk
              have := congr_arg Fin.val hk
              dsimp [emb, last] at this
              omega, Finset.mem_univ _⟩
          · intro j _
            exact Finset.mem_univ _
          · intro k _
            dsimp [emb]
            simp
          · intro j hj
            have hne : j ≠ last := (Finset.mem_erase.mp hj).1
            have hlt : j.val < m - 1 := by
              by_contra hge
              apply hne
              ext
              dsimp [last]
              omega
            ext
            simp [hlt, emb]
          · intro k _
            dsimp [a, emb]
            simp
        · dsimp [a, last]
          simp
      have ha_zero : ∑ j : Fin m, a j • v j = 0 := by
        rw [h_sum_split]
        calc
          (∑ k : Fin (m - 1), c k • v (emb k)) + (-(∑ k : Fin (m - 1), c k)) • v last
              = (∑ k : Fin (m - 1), c k • v (emb k)) - (∑ k : Fin (m - 1), c k) • v last := by
                  rw [neg_smul, sub_eq_add_neg]
          _ = (∑ k : Fin (m - 1), c k • v (emb k)) - ∑ k : Fin (m - 1), c k • v last := by
                  rw [Finset.sum_smul]
          _ = ∑ k : Fin (m - 1), (c k • v (emb k) - c k • v last) := by
                  rw [Finset.sum_sub_distrib]
          _ = ∑ k : Fin (m - 1), c k • (v (emb k) - v last) := by
                  congr 1; ext k; exact (smul_sub (c k) (v (emb k)) (v last)).symm
          _ = 0 := hc_val
      have hall := Fintype.linearIndependent_iff.mp h_indep a ha_zero
      intro k
      have hk := hall (emb k)
      dsimp [a, emb] at hk
      simpa [k.isLt] using hk
    -- Step 4: Card of linearly independent list in U is at most finrank F U.
    have hcard : Fintype.card (Fin (m - 1)) ≤ Module.finrank F U :=
      LinearIndependent.fintype_card_le_finrank hu
    simpa [U] using hcard

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the premises of `dim_lower_bound_perturbation` are jointly satisfiable
over `ℝ²` and that the lower bound `m - 1 = 1` is attained with equality by
`v₁ = (1, 0)`, `v₂ = (0, 1)`, and `w = (-1, 0)`.
-/
lemma dim_lower_bound_perturbation_witness :
    ∃ (v : Fin 2 → Fin 2 → ℝ) (w : Fin 2 → ℝ),
      1 ≤ (2 : ℕ) ∧
      LinearIndependent ℝ v ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i => v i + w))) = 1 := by
  let v : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0
  let w : Fin 2 → ℝ := fun j => if j = 0 then -1 else 0
  refine ⟨v, w, by norm_num, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro a ha i
    have h0 : a 0 = 0 := by
      have := congr_fun ha 0
      simpa [v, Fin.sum_univ_two] using this
    have h1 : a 1 = 0 := by
      have := congr_fun ha 1
      simpa [v, Fin.sum_univ_two] using this
    match i with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
  · let u₀ : Fin 2 → ℝ := fun j => if j = 0 then -1 else 1
    have h_range : Set.range (fun i => v i + w) = {0, u₀} := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        match i with
        | ⟨0, _⟩ =>
          left; ext j; match j with | ⟨0, _⟩ => simp [v, w] | ⟨1, _⟩ => simp [v, w]
        | ⟨1, _⟩ =>
          right; ext j; match j with | ⟨0, _⟩ => simp [v, w, u₀] | ⟨1, _⟩ => simp [v, w, u₀]
      · rintro (rfl | rfl)
        · refine ⟨0, ?_⟩; ext j; match j with | ⟨0, _⟩ => simp [v, w] | ⟨1, _⟩ => simp [v, w]
        · refine ⟨1, ?_⟩
          ext j; match j with | ⟨0, _⟩ => simp [v, w, u₀] | ⟨1, _⟩ => simp [v, w, u₀]
    rw [h_range]
    have h_span : Submodule.span ℝ ({0, u₀} : Set (Fin 2 → ℝ)) = Submodule.span ℝ {u₀} := by
      simp [Submodule.span_insert_zero]
    rw [h_span]
    exact finrank_span_singleton (by
      intro h0
      have := congr_fun h0 1
      norm_num [u₀] at this)

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter3.dim_lower_bound_perturbation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dim_lower_bound_perturbation

/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter3.dim_lower_bound_perturbation_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dim_lower_bound_perturbation_witness

end QuantBible.LinearAnalysis1.Module2.Chapter3
