-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2.PermutationEquivarianceOfAlternatingForms

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 2 - Alternating Multilinear Forms
# Target: Proposition: Coordinate Expansion Formula for Top-Degree Alternating Forms
# Markdown Proof: [[Proof of Coordinate Expansion Formula for Top-Degree Alternating Forms]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar ring `F` generalizes `ℝ` and `ℂ` (both are commutative rings/fields).
  Any family `e : Fin n → V` (in particular, a basis of an `n`-dimensional space `V`)
  and coordinate expansion `v k = ∑ j, b j k • e j` suffice for the identity:
  `α v = α e * ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : F) * ∏ k, b (σ k) k`.
  Additional Lean-only technical typeclasses: `[CommRing F]`, `[AddCommGroup V]`, `[Module F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2

-- Zone 5: Primary Target Theorem
/--
For any alternating `n`-linear form `α : V [⋀^Fin n]→ₗ[F] F`, any family of vectors
`e : Fin n → V`, and any `n`-tuple `v : Fin n → V` with coordinate expansion
`v k = ∑ j : Fin n, b j k • e j`, we have the coordinate expansion formula:
`α v = α e * ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : F) * ∏ k : Fin n, b (σ k) k`.
-/
theorem coordinate_expansion_formula_top_degree
    {F : Type*} [CommRing F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {n : ℕ}
    (e : Fin n → V)
    (b : Fin n → Fin n → F)
    (v : Fin n → V)
    (hv : ∀ k : Fin n, v k = ∑ j : Fin n, b j k • e j)
    (α : V [⋀^Fin n]→ₗ[F] F) :
    α v = α e * ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : F) * ∏ k : Fin n, b (σ k) k := by
  have hv_eq : v = fun k : Fin n => ∑ j : Fin n, b j k • e j := funext hv
  rw [hv_eq]
  change α.toMultilinearMap (fun k : Fin n => ∑ j : Fin n, b j k • e j) = _
  rw [α.toMultilinearMap.map_sum_finset]
  have h_smul : ∀ j : Fin n → Fin n,
      α.toMultilinearMap (fun k : Fin n => b (j k) k • e (j k)) =
        (∏ k : Fin n, b (j k) k) * α (e ∘ j) := by
    intro j
    simpa [smul_eq_mul, Function.comp_def] using
      α.toMultilinearMap.map_smul_univ (fun k : Fin n => b (j k) k) (e ∘ j)
  simp_rw [h_smul]
  rw [Fintype.piFinset_univ]
  let S : Finset (Fin n → Fin n) := Finset.univ.filter Function.Injective
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun (σ : Equiv.Perm (Fin n)) _ => (σ : Fin n → Fin n)) ?_ ?_ ?_ ?_
    · intro σ _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective⟩
    · intro σ₁ _ σ₂ _ h
      exact Equiv.ext (congrFun h)
    · intro j hj
      have h_inj : Function.Injective j := (Finset.mem_filter.mp hj).2
      have h_bij : Function.Bijective j := Finite.injective_iff_bijective.mp h_inj
      exact ⟨Equiv.ofBijective j h_bij, Finset.mem_univ _, rfl⟩
    · intro σ _
      have h_perm : α (e ∘ σ) = Equiv.Perm.sign σ • α e :=
        permutation_equivariance_of_alternating_forms α e σ
      rw [h_perm, Units.smul_def, zsmul_eq_mul]
      ring
  · intro j _ hj
    have h_not_inj : ¬ Function.Injective j := by
      intro h_inj
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_inj⟩)
    have ⟨a, c, hac_eq, hac_ne⟩ : ∃ a c : Fin n, j a = j c ∧ a ≠ c := by
      by_contra h
      push Not at h
      exact h_not_inj (fun a c heq => h a c heq)
    have h_zero : α (e ∘ j) = 0 := by
      refine α.map_eq_zero_of_eq (e ∘ j) ?_ hac_ne
      simp [hac_eq]
    rw [h_zero, mul_zero]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `coordinate_expansion_formula_top_degree` are jointly
satisfiable by a nontrivial alternating 2-linear form on `Fin 2 → ℝ` (the determinant):
with standard basis `e₀`, `v₁ = 2e₁ + 3e₂`, and `v₂ = e₁ + 4e₂`, we have
`α₀ e₀ = 1` and `α₀ v₀ = 5 = 1 * ((1)*2*4 + (-1)*3*1) ≠ 0`.
-/
lemma coordinate_expansion_formula_top_degree_witness :
    ∃ (e : Fin 2 → (Fin 2 → ℝ))
      (b : Fin 2 → Fin 2 → ℝ)
      (v : Fin 2 → (Fin 2 → ℝ))
      (α : (Fin 2 → ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ),
      (∀ k : Fin 2, v k = ∑ j : Fin 2, b j k • e j) ∧
      α e = 1 ∧
      α v = 5 ∧
      α v = α e * ∑ σ : Equiv.Perm (Fin 2), (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin 2, b (σ k) k ∧
      α v ≠ 0 := by
  let e₀ : Fin 2 → (Fin 2 → ℝ) := fun i => Pi.single i 1
  let b₀ : Fin 2 → Fin 2 → ℝ := fun j k =>
    match j, k with
    | 0, 0 => 2
    | 1, 0 => 3
    | 0, 1 => 1
    | 1, 1 => 4
  let v₀ : Fin 2 → (Fin 2 → ℝ) := fun k => ∑ j : Fin 2, b₀ j k • e₀ j
  let α₀ : (Fin 2 → ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ := Matrix.detRowAlternating
  have hv₀ : ∀ k : Fin 2, v₀ k = ∑ j : Fin 2, b₀ j k • e₀ j := fun _ => rfl
  have he_val : α₀ e₀ = 1 := by
    change Matrix.det (Matrix.of e₀) = 1
    simp [e₀, Matrix.det_fin_two]
  have hv_val : α₀ v₀ = 5 := by
    change Matrix.det (Matrix.of v₀) = 5
    simp [v₀, b₀, e₀, Matrix.det_fin_two, Fin.sum_univ_two]
    norm_num
  have h_eq := coordinate_expansion_formula_top_degree e₀ b₀ v₀ hv₀ α₀
  refine ⟨e₀, b₀, v₀, α₀, hv₀, he_val, hv_val, h_eq, ?_⟩
  rw [hv_val]
  norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2.coordinate_expansion_formula_top_degree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coordinate_expansion_formula_top_degree

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2.coordinate_expansion_formula_top_degree_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coordinate_expansion_formula_top_degree_witness

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2
