-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2.VanishingOnLinearlyDependentLists

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 2 - Alternating Multilinear Forms and Determinants
# Target: Proposition: Top-Degree Alternating Form Criterion for Linear Independence
# Markdown Proof:
  [[Proof of Top-Degree Alternating Form Criterion for Linear Independence]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `F` generalizes `ℝ` and `ℂ`. The alternating `n`-linear form `α` is
  represented by `AlternatingMap F V F (Fin n)`, with `n = Module.finrank F V ≥ 1` and `α ≠ 0`.
  The list `(e_1, …, e_n)` is represented by `e : Fin n → V`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`,
  `[FiniteDimensional F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Let `F` be a field, `V` a finite-dimensional vector space over `F` with `n = finrank F V ≥ 1`,
`α : AlternatingMap F V F (Fin n)` a nonzero alternating `n`-linear form on `V`,
and `e : Fin n → V` a list of `n` vectors in `V`.
Then `α e ≠ 0` if and only if `e` is linearly independent over `F`.
-/
theorem top_degree_alternating_criterion_for_li
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {n : ℕ}
    (hn : 1 ≤ n)
    (hdim : Module.finrank F V = n)
    (α : AlternatingMap F V F (Fin n))
    (hα : α ≠ 0)
    (e : Fin n → V) :
    α e ≠ 0 ↔ LinearIndependent F e := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · -- Forward implication: nonzero evaluation implies linear independence.
    intro hαe
    by_contra h_dep
    exact hαe (vanishing_on_linearly_dependent_lists α e h_dep)
  · -- Reverse implication: linear independence implies nonzero evaluation.
    intro h_li hαe
    apply hα
    -- Because `n = finrank F V`, the linearly independent list `e` forms a basis `b` of `V`.
    let b : Module.Basis (Fin n) F V :=
      basisOfLinearIndependentOfCardEqFinrank h_li (by simp [hdim])
    have hb_coe : (b : Fin n → V) = e := coe_basisOfLinearIndependentOfCardEqFinrank h_li _
    have hαb : α b = 0 := by rw [hb_coe]; exact hαe
    -- Expanding any `v : Fin n → V` in the basis `b` yields `α v = 0` since `α b = 0`.
    ext v
    have hv_eq : v = fun k => ∑ j ∈ (Finset.univ : Finset (Fin n)), b.repr (v k) j • b j := by
      funext k
      exact (b.sum_repr (v k)).symm
    rw [hv_eq]
    change α.toMultilinearMap (fun k => ∑ j ∈ (Finset.univ : Finset (Fin n)), b.repr (v k) j • b j) = 0
    rw [α.toMultilinearMap.map_sum_finset]
    refine Finset.sum_eq_zero ?_
    intro f _
    -- Each summand is a scalar multiple of `α (fun k => b (f k))`.
    have h_smul : α (fun k => b.repr (v k) (f k) • b (f k)) =
        (∏ k : Fin n, b.repr (v k) (f k)) • α (fun k => b (f k)) :=
      α.toMultilinearMap.map_smul_univ (fun k => b.repr (v k) (f k)) (fun k => b (f k))
    change α (fun k => b.repr (v k) (f k) • b (f k)) = 0
    rw [h_smul]
    by_cases hinj : Function.Injective f
    · -- If `f` is injective, it is a permutation of `Fin n`, so `α (b ∘ f) = sign(f) • α b = 0`.
      let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
      have h_perm : α (fun k => b (f k)) = Equiv.Perm.sign σ • α b := α.map_perm b σ
      rw [h_perm, hαb, smul_zero, smul_zero]
    · -- If `f` is not injective, two slots coincide, so `α (b ∘ f) = 0`.
      rw [Function.Injective] at hinj
      push Not at hinj
      rcases hinj with ⟨i, j, hfi_eq, hij⟩
      have h_zero : α (fun k => b (f k)) = 0 :=
        α.map_eq_zero_of_eq (fun k => b (f k)) (by simp [hfi_eq]) hij
      rw [h_zero, smul_zero]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `top_degree_alternating_criterion_for_li` are jointly
satisfiable by `V = ℝ × ℝ` (`n = 2`), `α₀(v) = (v 0).1 * (v 1).2 - (v 0).2 * (v 1).1`,
and the standard basis `e₀ = ![(1, 0), (0, 1)]`.
-/
lemma top_degree_alternating_criterion_for_li_witness :
    ∃ (α : AlternatingMap ℝ (ℝ × ℝ) ℝ (Fin 2)) (e : Fin 2 → ℝ × ℝ),
      1 ≤ 2 ∧
      Module.finrank ℝ (ℝ × ℝ) = 2 ∧
      α ≠ 0 ∧
      α e ≠ 0 ∧
      LinearIndependent ℝ e := by
  let α : AlternatingMap ℝ (ℝ × ℝ) ℝ (Fin 2) :=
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
  let e : Fin 2 → ℝ × ℝ := ![(1, 0), (0, 1)]
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hαe : α e ≠ 0 := by
    change (1 : ℝ) * 1 - 0 * 0 ≠ 0
    norm_num
  have hα : α ≠ 0 := by
    intro h0
    apply hαe
    rw [h0]
    rfl
  have h_li : LinearIndependent ℝ e :=
    (top_degree_alternating_criterion_for_li (by norm_num) hdim α hα e).mp hαe
  exact ⟨α, e, by norm_num, hdim, hα, hαe, h_li⟩

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2

-- Zone 7: Axiom Audit
section AxiomAudit
open QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2.top_degree_alternating_criterion_for_li' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms top_degree_alternating_criterion_for_li
end AxiomAudit
