import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 2, Chapter 1 — Spanning Sets and Linear Independence
# Target: Proposition: Common-Vector Perturbation Criterion for Linear Dependence
# Markdown Proof: [[Proof of Common-Vector Perturbation Criterion for Linear Dependence]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 2A
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from `ℝ`/`ℂ` to an arbitrary field `F` so that both scalar fields are
  covered uniformly. Additional Lean-only technical typeclasses: `[Field F]`,
  `[AddCommGroup V]`, and `[Module F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module2.Chapter1

-- Zone 5: Primary Target Theorem
/--
If `v₁, ..., vₘ` is a linearly independent family in a vector space `V` over a field `F`
with `m ≥ 1`, and `v₁ + w, ..., vₘ + w` is linearly dependent for some `w ∈ V`, then
`w` lies in the span of `v₁, ..., vₘ`.
-/
theorem common_vector_perturbation
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {m : ℕ}
    (hm : 1 ≤ m)
    (v : Fin m → V)
    (w : V)
    (h_indep : LinearIndependent F v)
    (h_dep : ¬ LinearIndependent F (fun i => v i + w)) :
    w ∈ Submodule.span F (Set.range v) := by
  have _ := hm
  -- Step 1: Extract a nontrivial vanishing linear combination of the perturbed vectors.
  have h_exists : ∃ a : Fin m → F, (∑ i, a i • (v i + w) = 0) ∧ ∃ i, a i ≠ 0 := by
    rw [Fintype.linearIndependent_iff] at h_dep
    push Not at h_dep
    exact h_dep
  obtain ⟨a, h_sum_zero, i₀, hi₀⟩ := h_exists
  -- Step 2: Separate the linear combination of `v` from the scalar multiple of `w`.
  set S : F := ∑ i, a i
  have h_S_smul : S • w = ∑ i, a i • w := by
    change (∑ i, a i) • w = ∑ i, a i • w
    induction (Finset.univ : Finset (Fin m)) using Finset.induction with
    | empty => simp
    | insert x s hx ih => simp [Finset.sum_insert hx, add_smul, ih]
  have h_split : (∑ i, a i • v i) + S • w = 0 := by
    calc
      (∑ i, a i • v i) + S • w
          = (∑ i, a i • v i) + ∑ i, a i • w := by rw [h_S_smul]
      _ = ∑ i, (a i • v i + a i • w) := by rw [← Finset.sum_add_distrib]
      _ = ∑ i, a i • (v i + w) := by
            congr 1
            ext i
            exact (smul_add (a i) (v i) w).symm
      _ = 0 := h_sum_zero
  -- Step 3: Show that the coefficient sum `S` is nonzero using linear independence of `v`.
  have hS_ne : S ≠ 0 := by
    intro hS
    have h_v_zero : ∑ i, a i • v i = 0 := by
      rw [hS, zero_smul, add_zero] at h_split
      exact h_split
    have h_all_zero : ∀ i, a i = 0 :=
      Fintype.linearIndependent_iff.mp h_indep a h_v_zero
    exact hi₀ (h_all_zero i₀)
  -- Step 4: Isolate `S • w` on the left-hand side.
  have h_Sw : S • w = ∑ i, (-a i) • v i := by
    have h_eq : S • w = -(∑ i, a i • v i) := eq_neg_of_add_eq_zero_right h_split
    calc
      S • w = -(∑ i, a i • v i) := h_eq
      _ = ∑ i, -(a i • v i) := by rw [Finset.sum_neg_distrib]
      _ = ∑ i, (-a i) • v i := by
            congr 1
            ext i
            exact (neg_smul (a i) (v i)).symm
  -- Step 5: Multiply by `S⁻¹` to express `w` as a linear combination of `v`.
  have h_w_eq : w = ∑ i, (-a i / S) • v i := by
    calc
      w = (1 : F) • w := (one_smul F w).symm
      _ = (S⁻¹ * S) • w := by rw [inv_mul_cancel₀ hS_ne]
      _ = S⁻¹ • (S • w) := mul_smul S⁻¹ S w
      _ = S⁻¹ • ∑ i, (-a i) • v i := by rw [h_Sw]
      _ = ∑ i, S⁻¹ • ((-a i) • v i) := Finset.smul_sum
      _ = ∑ i, (-a i / S) • v i := by
            congr 1
            ext i
            rw [← mul_smul, div_eq_inv_mul]
  -- Step 6: Conclude membership in `Submodule.span F (Set.range v)`.
  rw [h_w_eq]
  refine Submodule.sum_mem _ ?_
  intro i _
  exact Submodule.smul_mem _ (-a i / S) (Submodule.subset_span ⟨i, rfl⟩)

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `common_vector_perturbation` are jointly satisfiable
over `ℝ²` by the standard basis vectors and the non-zero perturbation `w = (-1, 0)`.
-/
lemma common_vector_perturbation_witness :
    ∃ (v : Fin 2 → Fin 2 → ℝ) (w : Fin 2 → ℝ),
      1 ≤ (2 : ℕ) ∧
      LinearIndependent ℝ v ∧
      ¬ LinearIndependent ℝ (fun i => v i + w) ∧
      w ≠ 0 := by
  let v : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0
  let w : Fin 2 → ℝ := fun j => if j = 0 then -1 else 0
  refine ⟨v, w, by norm_num, ?_, ?_, ?_⟩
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
  · rw [Fintype.linearIndependent_iff]
    push Not
    refine ⟨fun i => if i = 0 then 1 else 0, ?_, 0, by norm_num⟩
    ext j
    match j with
    | ⟨0, _⟩ => simp [v, w, Fin.sum_univ_two]
    | ⟨1, _⟩ => simp [v, w, Fin.sum_univ_two]
  · intro hw
    have := congr_fun hw 0
    norm_num [w] at this

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter1.common_vector_perturbation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms common_vector_perturbation

/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter1.common_vector_perturbation_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms common_vector_perturbation_witness

end QuantBible.LinearAnalysis1.Module2.Chapter1
