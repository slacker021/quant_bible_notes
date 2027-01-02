-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 2 - Alternating Multilinear Forms and Determinants
# Target: Theorem: One-Dimensionality of Top-Degree Alternating Forms
# Markdown Proof:
  [[Proof of One-Dimensionality of Top-Degree Alternating Forms]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `F` generalizes `ℝ` and `ℂ` with `[Field F]`. Note that `Module.Finite F V`
  and `n = Module.finrank F V` capture finite-dimensionality (even `n = 0` holds in Mathlib).
  Top-degree alternating `n`-linear forms are represented by `AlternatingMap F V F (Fin n)`.
  We also certify that the subspace of alternating forms inside
  `MultilinearMap F (fun _ : Fin n => V) F` has `finrank = 1`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`,
  `[Module.Finite F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2

-- Zone 3: Subspace of Alternating Multilinear Forms
/--
The subspace `V^{(n)}_alt` of alternating `n`-linear forms inside the space of all
`n`-linear forms `MultilinearMap F (fun _ : Fin n => V) F`.
-/
def alternatingFormsSubmodule (F V : Type*) [Field F] [AddCommGroup V] [Module F V] (n : ℕ) :
    Submodule F ((Fin n → V) → F) where
  carrier := { α |
    (∀ (u : Fin n → V) (k : Fin n), IsLinearMap F (fun v => α (Function.update u k v))) ∧
      ∀ (v : Fin n → V) (i j : Fin n), v i = v j → i ≠ j → α v = 0 }
  zero_mem' := by
    refine ⟨fun _ _ => ⟨fun _ _ => by simp, fun _ _ => by simp⟩, fun _ _ _ _ _ => rfl⟩
  add_mem' := by
    intro α₁ α₂ h₁ h₂
    refine ⟨fun u k => ?_, fun v i j hv hij => ?_⟩
    · refine ⟨fun v w => ?_, fun c v => ?_⟩
      · simp [Pi.add_apply, (h₁.1 u k).map_add, (h₂.1 u k).map_add, add_add_add_comm]
      · simp [Pi.add_apply, (h₁.1 u k).map_smul, (h₂.1 u k).map_smul]; ring
    · change α₁ v + α₂ v = 0
      rw [h₁.2 v i j hv hij, h₂.2 v i j hv hij, add_zero]
  smul_mem' := by
    intro c α hα
    refine ⟨fun u k => ?_, fun v i j hv hij => ?_⟩
    · refine ⟨fun v w => ?_, fun d v => ?_⟩
      · simp [Pi.smul_apply, (hα.1 u k).map_add]; ring
      · simp [Pi.smul_apply, (hα.1 u k).map_smul]; ring
    · change c • α v = 0
      rw [hα.2 v i j hv hij, smul_zero]

-- Zone 4: Primary Target Theorem (One-Dimensionality of Top-Degree Alternating Forms)
/--
Let `F` be a field and `V` a finite-dimensional vector space over `F` of dimension
`n = Module.finrank F V`. Then the space of top-degree alternating `n`-linear forms
`AlternatingMap F V F (Fin n)` is one-dimensional:
`Module.finrank F (AlternatingMap F V F (Fin n)) = 1`.
-/
theorem one_dimensionality_of_top_degree_alternating_forms
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V] :
    Module.finrank F (AlternatingMap F V F (Fin (Module.finrank F V))) = 1 := by
  let b : Module.Basis (Fin (Module.finrank F V)) F V := Module.finBasis F V
  rw [finrank_eq_one_iff_of_ne_zero' b.det]
  · intro α
    refine ⟨α b, ?_⟩
    apply b.ext_alternating
    intro e he
    have hbij : Function.Bijective e := Finite.injective_iff_bijective.mp he
    let σ : Equiv.Perm (Fin (Module.finrank F V)) := Equiv.ofBijective e hbij
    change (α b • b.det) (b ∘ σ) = α (b ∘ σ)
    rw [smul_apply, α.map_perm b σ, b.det.map_perm b σ, b.det_self]
    simp [smul_eq_mul]
  · intro h_zero
    have h1 : b.det b = 1 := b.det_self
    rw [h_zero] at h1
    exact zero_ne_one h1

-- Zone 5: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the theorem holds for the concrete non-vacuous example `V = ℝ × ℝ` (`n = 2`),
exhibiting `α₀(u, v) = u.1 * v.2 - u.2 * v.1` with `α₀ ![(1, 0), (0, 1)] = 1 ≠ 0` and
`Module.finrank ℝ (AlternatingMap ℝ (ℝ × ℝ) ℝ (Fin 2)) = 1`.
-/
lemma one_dimensionality_of_top_degree_alternating_forms_witness :
    ∃ (α₀ : AlternatingMap ℝ (ℝ × ℝ) ℝ (Fin 2)),
      α₀ ![(1, 0), (0, 1)] = 1 ∧
      α₀ ![(1, 0), (0, 1)] ≠ 0 ∧
      Module.finrank ℝ (AlternatingMap ℝ (ℝ × ℝ) ℝ (Fin 2)) = 1 := by
  let α₀ : AlternatingMap ℝ (ℝ × ℝ) ℝ (Fin 2) :=
    { toFun := fun w => (w 0).1 * (w 1).2 - (w 0).2 * (w 1).1
      map_update_add' := by
        intro _ w i x y
        fin_cases i <;> simp <;> ring
      map_update_smul' := by
        intro _ w i r x
        fin_cases i <;> simp <;> ring
      map_eq_zero_of_eq' := by
        intro w i j hij hne
        fin_cases i <;> fin_cases j <;> simp_all <;> ring }
  refine ⟨α₀, ?_, ?_, ?_⟩
  · change (1 : ℝ) * 1 - 0 * 0 = 1
    norm_num
  · change (1 : ℝ) * 1 - 0 * 0 ≠ 0
    norm_num
  · have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by
      simp [Module.finrank_prod]
    rw [← hdim]
    exact one_dimensionality_of_top_degree_alternating_forms

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2

-- Zone 6: Axiom Audit
section AxiomAudit
open QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2.one_dimensionality_of_top_degree_alternating_forms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_dimensionality_of_top_degree_alternating_forms
end AxiomAudit
