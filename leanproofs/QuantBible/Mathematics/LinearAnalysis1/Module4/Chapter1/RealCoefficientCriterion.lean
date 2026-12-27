import Mathlib.Basic.Complex.Basic
import QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.LagrangeInterpolation
import QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.FinitePointIdentityPrinciple

/-!
# Real-Coefficient Criterion via Real-Valued Sampling

Source markdown proof:
`src/Mathematics/Linear Analysis 1/Module 4 - Polynomials/Proofs and Derivations/`
`Proof of Real-Coefficient Criterion via Real-Valued Sampling.md`

For `p : Polynomial ℂ` with `p.natDegree ≤ m`, if `x : Fin (m + 1) → ℝ` is injective
and `(p.eval (x k : ℂ)).im = 0` for all `k`, then `(p.coeff j).im = 0` for all `j`.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1

open Polynomial

/-- Real-coefficient criterion via real-valued sampling: a complex polynomial of degree
at most `m` that takes real values at `m + 1` distinct real points has all real coefficients. -/
theorem real_coefficient_criterion {m : ℕ} (p : Polynomial ℂ) (hp : p.natDegree ≤ m)
    (x : Fin (m + 1) → ℝ) (hx : Function.Injective x)
    (hy : ∀ k : Fin (m + 1), (p.eval (x k : ℂ)).im = 0) :
    ∀ j : ℕ, (p.coeff j).im = 0 := by
  let y : Fin (m + 1) → ℝ := fun k => (p.eval (x k : ℂ)).re
  obtain ⟨hq_deg, hq_eval⟩ := lagrange_interpolate_spec x y hx
  let q : Polynomial ℝ := Lagrange.interpolate Finset.univ x y
  let qC : Polynomial ℂ := q.map Complex.ofRealHom
  have hqC_deg : qC.natDegree ≤ m := le_trans (Polynomial.natDegree_map_le) hq_deg
  let xC : Fin (m + 1) → ℂ := fun k => (x k : ℂ)
  have hxC_inj : Function.Injective xC := by
    intro i j hij
    exact hx (Complex.ofReal_injective hij)
  let s : Finset ℂ := Finset.univ.image xC
  have hs_card : s.card = m + 1 := by
    rw [Finset.card_image_of_injective _ hxC_inj]
    simp
  have heq : ∀ z ∈ s, p.eval z = qC.eval z := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
    dsimp [xC]
    have hqC_k : qC.eval (x k : ℂ) = ((q.eval (x k) : ℝ) : ℂ) := by
      exact Polynomial.eval_map_apply Complex.ofRealHom (x k)
    rw [hqC_k, hq_eval k]
    apply Complex.ext
    · simp [y]
    · simp [hy k]
  have hp_eq : p = qC := finitePoint_identity_principle hp hqC_deg hs_card heq
  intro j
  rw [hp_eq]
  simp [qC, Polynomial.coeff_map]

/-- Explicit non-degenerate witness from the Markdown proof:
`m = 1`, `x = ![0, 1]`, and `p(z) = 2 + 3z`. -/
lemma real_coefficient_criterion_witness :
    let x : Fin 2 → ℝ := ![0, 1]
    let p : Polynomial ℂ := C 2 + C 3 * X
    p.natDegree ≤ 1 ∧
    Function.Injective x ∧
    (∀ k : Fin 2, (p.eval (x k : ℂ)).im = 0) ∧
    (∀ j : ℕ, (p.coeff j).im = 0) := by
  intro x p
  have hp : p.natDegree ≤ 1 := by
    dsimp [p]
    compute_degree!
  have hx : Function.Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
  have hy : ∀ k : Fin 2, (p.eval (x k : ℂ)).im = 0 := by
    intro k
    fin_cases k <;> simp [p, x]
  exact ⟨hp, hx, hy, real_coefficient_criterion p hp x hx hy⟩

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.real_coefficient_criterion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms real_coefficient_criterion

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1
