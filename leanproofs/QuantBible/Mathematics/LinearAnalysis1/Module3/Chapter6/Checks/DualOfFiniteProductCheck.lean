import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.DualOfFiniteProduct

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 6 - Duality
# Target: Audit & Checks for Dual of a Finite Product of Vector Spaces
# Related Proof File:
  `QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.DualOfFiniteProduct`
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks

/--
Verifies that the inverse formula for `dualOfFiniteProductEquiv` depends on all factor terms:
dropping the second term fails on `m = 2`, `F = ℚ`, `V k = ℚ` with `ψ k = id` and `v = ![0, 1]`.
-/
theorem dual_of_finite_product_symm_requires_all_terms :
    let V : Fin 2 → Type := fun _ => ℚ
    ∃ (ψ : ∀ k : Fin 2, Module.Dual ℚ (V k)) (v : ∀ k : Fin 2, V k),
      (dualOfFiniteProductEquiv (F := ℚ) V).symm ψ v ≠ ψ 0 (v 0) := by
  let V : Fin 2 → Type := fun _ => ℚ
  let ψ : ∀ k : Fin 2, Module.Dual ℚ (V k) := fun _ => LinearMap.id
  let v : ∀ k : Fin 2, V k := fun
    | 0 => 0
    | 1 => 1
  refine ⟨ψ, v, ?_⟩
  rw [dual_of_finite_product_symm_apply (F := ℚ) V (by norm_num)]
  have h_sum : (∑ k : Fin 2, ψ k (v k)) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 2)]
    · rfl
    · intro k _ hk
      fin_cases k
      · rfl
      · exact False.elim (hk rfl)
    · intro h1
      exact False.elim (h1 (Finset.mem_univ 1))
  rw [h_sum]
  norm_num [ψ, v]

/--
Smoke test ensuring automated solvers cannot derive a contradiction from the premises of
`dual_of_finite_product_symm_apply`.
-/
example (F : Type*) [Field F] {m : ℕ} (V : Fin m → Type*)
    [∀ k, AddCommGroup (V k)] [∀ k, Module F (V k)] (hm : 0 < m)
    (ψ : ∀ k : Fin m, Module.Dual F (V k)) (v : ∀ k : Fin m, V k) :
    (dualOfFiniteProductEquiv (F := F) V).symm ψ v = ∑ k : Fin m, ψ k (v k) := by
  fail_if_success
    have : (dualOfFiniteProductEquiv (F := F) V).symm ψ v ≠ ∑ k : Fin m, ψ k (v k) := by aesop
  exact dual_of_finite_product_symm_apply (F := F) V hm ψ v

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks.dual_of_finite_product_symm_requires_all_terms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dual_of_finite_product_symm_requires_all_terms

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.Checks
