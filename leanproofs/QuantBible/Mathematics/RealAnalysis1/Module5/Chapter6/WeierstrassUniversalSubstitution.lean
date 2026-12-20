/-
QuantBible Lean 4 Formalization
Statement: Chapter 6, Statement 11 — Weierstrass Universal Half-Angle Substitution
Source: src/Mathematics/Real Analysis 1/Module 5 - Differentiation/Chapter 6 - Primitives.md (L274-283)
Proof: Proof of Weierstrass Universal Substitution Theorem.md
-/

-- Zone 2: Targeted Mathlib imports
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv

-- Zone 3: Namespace and Definitions
namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.WeierstrassUniversalSubstitution

/-- The `k`-th Weierstrass open interval `I_k = ((2k - 1)π, (2k + 1)π)`. -/
noncomputable def weierstrassInterval (k : ℤ) : Set ℝ :=
  Set.Ioo ((2 * (k : ℝ) - 1) * Real.pi) ((2 * (k : ℝ) + 1) * Real.pi)

/-- `F` is a primitive (antiderivative) of `f` on a set `I ⊆ ℝ`. -/
def IsPrimitiveOn (F f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x ∈ I, HasDerivAt F (f x) x

-- Zone 4: Helper Lemmas
/-- On `I_k = ((2k - 1)π, (2k + 1)π)`, the shifted half-angle `x / 2 - k * π` lies in `(-π/2, π/2)`. -/
lemma half_sub_mem_Ioo_of_mem_weierstrassInterval {k : ℤ} {x : ℝ}
    (hx : x ∈ weierstrassInterval k) :
    x / 2 - (k : ℝ) * Real.pi ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  rcases hx with ⟨hlo, hhi⟩
  constructor <;> linarith

/-- On `I_k = ((2k - 1)π, (2k + 1)π)`, `cos (x / 2) ≠ 0`. -/
lemma cos_half_ne_zero_of_mem_weierstrassInterval {k : ℤ} {x : ℝ}
    (hx : x ∈ weierstrassInterval k) :
    Real.cos (x / 2) ≠ 0 := by
  have hy : x / 2 - (k : ℝ) * Real.pi ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    half_sub_mem_Ioo_of_mem_weierstrassInterval hx
  have hcos_pos : 0 < Real.cos (x / 2 - (k : ℝ) * Real.pi) :=
    Real.cos_pos_of_mem_Ioo hy
  have hcos_eq : Real.cos (x / 2) = (-1 : ℝ) ^ k * Real.cos (x / 2 - (k : ℝ) * Real.pi) := by
    have h := Real.cos_add_int_mul_pi (x / 2 - (k : ℝ) * Real.pi) k
    have hadd : x / 2 - (k : ℝ) * Real.pi + (k : ℝ) * Real.pi = x / 2 := by ring
    rw [hadd] at h
    exact h
  rw [hcos_eq]
  exact mul_ne_zero (zpow_ne_zero k (by norm_num)) (ne_of_gt hcos_pos)

/-- Left inverse identity on `I_k`: `2 * arctan (tan (x / 2)) + 2 * k * π = x`. -/
lemma weierstrass_arctan_tan_eq {k : ℤ} {x : ℝ}
    (hx : x ∈ weierstrassInterval k) :
    2 * Real.arctan (Real.tan (x / 2)) + 2 * (k : ℝ) * Real.pi = x := by
  have hy : x / 2 - (k : ℝ) * Real.pi ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    half_sub_mem_Ioo_of_mem_weierstrassInterval hx
  have htan : Real.tan (x / 2) = Real.tan (x / 2 - (k : ℝ) * Real.pi) := by
    have h := Real.tan_add_int_mul_pi (x / 2 - (k : ℝ) * Real.pi) k
    have hadd : x / 2 - (k : ℝ) * Real.pi + (k : ℝ) * Real.pi = x / 2 := by ring
    rw [hadd] at h
    exact h
  rw [htan, Real.arctan_tan hy.1 hy.2]
  ring

-- Zone 5: Main Theorems
/-- **Weierstrass Half-Angle Identity for Sine:**
Whenever `cos (x / 2) ≠ 0`, `sin x = 2t / (1 + t^2)` for `t = tan (x / 2)`. -/
theorem sin_half_angle_identity {x : ℝ} (hcos : Real.cos (x / 2) ≠ 0) :
    Real.sin x = 2 * Real.tan (x / 2) / (1 + Real.tan (x / 2) ^ 2) := by
  have h2x : x = 2 * (x / 2) := by ring
  conv_lhs => rw [h2x, Real.sin_two_mul]
  rw [Real.tan_eq_sin_div_cos]
  have hpyth : Real.sin (x / 2) ^ 2 + Real.cos (x / 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (x / 2)
  field_simp [hcos]
  rw [show Real.cos (x / 2) ^ 2 + Real.sin (x / 2) ^ 2 = 1 by linarith [hpyth]]
  ring

/-- **Weierstrass Half-Angle Identity for Cosine:**
Whenever `cos (x / 2) ≠ 0`, `cos x = (1 - t^2) / (1 + t^2)` for `t = tan (x / 2)`. -/
theorem cos_half_angle_identity {x : ℝ} (hcos : Real.cos (x / 2) ≠ 0) :
    Real.cos x = (1 - Real.tan (x / 2) ^ 2) / (1 + Real.tan (x / 2) ^ 2) := by
  have h2x : x = 2 * (x / 2) := by ring
  conv_lhs => rw [h2x, Real.cos_two_mul']
  rw [Real.tan_eq_sin_div_cos]
  have hpyth : Real.sin (x / 2) ^ 2 + Real.cos (x / 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (x / 2)
  field_simp [hcos]
  rw [show Real.cos (x / 2) ^ 2 + Real.sin (x / 2) ^ 2 = 1 by linarith [hpyth]]
  ring

/-- **Weierstrass Differential Identity:**
The inverse map `φ_k(t) = 2 * arctan t + 2 * k * π` has derivative `2 / (1 + t^2)` everywhere. -/
theorem hasDerivAt_weierstrass_inv (k : ℤ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => 2 * Real.arctan s + 2 * (k : ℝ) * Real.pi)
      (2 / (1 + t ^ 2)) t := by
  have h := ((Real.hasDerivAt_arctan t).const_mul (2 : ℝ)).add_const (2 * (k : ℝ) * Real.pi)
  convert h using 1
  ring

/-- Derivative of `y ↦ tan (y / 2)` at `x` where `cos (x / 2) ≠ 0`. -/
lemma hasDerivAt_tan_half {x : ℝ} (hcos : Real.cos (x / 2) ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.tan (y / 2))
      (1 / Real.cos (x / 2) ^ 2 * (1 / 2)) x := by
  have hhalf : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x :=
    (hasDerivAt_id x).div_const 2
  have hsin_h : HasDerivAt (fun y : ℝ => Real.sin (y / 2)) (Real.cos (x / 2) * (1 / 2)) x :=
    hhalf.sin
  have hcos_h : HasDerivAt (fun y : ℝ => Real.cos (y / 2)) (-Real.sin (x / 2) * (1 / 2)) x :=
    hhalf.cos
  have heq : (fun y : ℝ => Real.tan (y / 2)) = fun y => Real.sin (y / 2) / Real.cos (y / 2) :=
    funext fun y => Real.tan_eq_sin_div_cos (y / 2)
  rw [heq]
  refine (hsin_h.div hcos_h hcos).congr_deriv ?_
  have hpyth : Real.sin (x / 2) ^ 2 + Real.cos (x / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x / 2)
  field_simp [hcos]
  linarith [hpyth]

/-- Jacobian cancellation identity for the Weierstrass substitution. -/
lemma weierstrass_jac {x : ℝ} (hcos : Real.cos (x / 2) ≠ 0) :
    (2 / (1 + Real.tan (x / 2) ^ 2)) * (1 / Real.cos (x / 2) ^ 2 * (1 / 2)) = 1 := by
  rw [Real.tan_eq_sin_div_cos]
  have hpyth : Real.sin (x / 2) ^ 2 + Real.cos (x / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x / 2)
  have hden1 : Real.cos (x / 2) ^ 2 + Real.sin (x / 2) ^ 2 ≠ 0 := by linarith
  field_simp [hcos, hden1]
  linarith [hpyth]

private lemma hasDerivAt_comp_real {G g : ℝ → ℝ} {a b x : ℝ}
    (hG : HasDerivAt G a (g x)) (hg : HasDerivAt g b x) :
    HasDerivAt (fun y => G (g y)) (a * b) x :=
  HasDerivAt.comp x hG hg

/-- **Weierstrass Universal Half-Angle Substitution (Pullback Primitive):**
If `G` is a primitive of `t ↦ R (2t/(1+t^2), (1-t^2)/(1+t^2)) * (2/(1+t^2))` on `ℝ`,
then on any subset `I ⊆ I_k = ((2k-1)π, (2k+1)π)`, the pullback `x ↦ G (tan (x / 2))`
is a primitive of `x ↦ R (sin x, cos x)`. -/
theorem weierstrass_universal_substitution
    {R : ℝ → ℝ → ℝ} {G : ℝ → ℝ} {k : ℤ} {I : Set ℝ}
    (hI : I ⊆ weierstrassInterval k)
    (hG : ∀ t : ℝ, HasDerivAt G
      (R (2 * t / (1 + t ^ 2)) ((1 - t ^ 2) / (1 + t ^ 2)) * (2 / (1 + t ^ 2))) t) :
    IsPrimitiveOn (fun x => G (Real.tan (x / 2))) (fun x => R (Real.sin x) (Real.cos x)) I := by
  intro x hx
  have hcos : Real.cos (x / 2) ≠ 0 :=
    cos_half_ne_zero_of_mem_weierstrassInterval (hI hx)
  have hval :
      R (2 * Real.tan (x / 2) / (1 + Real.tan (x / 2) ^ 2))
        ((1 - Real.tan (x / 2) ^ 2) / (1 + Real.tan (x / 2) ^ 2)) *
      (2 / (1 + Real.tan (x / 2) ^ 2)) *
      (1 / Real.cos (x / 2) ^ 2 * (1 / 2)) =
      R (Real.sin x) (Real.cos x) := by
    rw [← sin_half_angle_identity hcos, ← cos_half_angle_identity hcos,
        mul_assoc, weierstrass_jac hcos, mul_one]
  dsimp only
  rw [← hval]
  exact hasDerivAt_comp_real (hG (Real.tan (x / 2))) (hasDerivAt_tan_half hcos)

-- Zone 6: Non-vacuity Witnesses
/-- Non-vacuity witness: `R(u, v) = 1`, `G(t) = 2 * arctan t`, `k = 0`, `I = I_0 = (-π, π)`. -/
theorem nonvacuity_weierstrass_substitution :
    IsPrimitiveOn (fun x : ℝ => 2 * Real.arctan (Real.tan (x / 2)))
      (fun _ : ℝ => (1 : ℝ)) (weierstrassInterval 0) := by
  have hG : ∀ t : ℝ, HasDerivAt (fun s : ℝ => 2 * Real.arctan s) (1 * (2 / (1 + t ^ 2))) t := by
    intro t
    have h := (Real.hasDerivAt_arctan t).const_mul (2 : ℝ)
    have hval : 2 * (1 / (1 + t ^ 2)) = 1 * (2 / (1 + t ^ 2)) := by ring
    exact hval ▸ h
  exact weierstrass_universal_substitution (R := fun _ _ => 1) (Set.Subset.refl _) hG

-- Zone 7: Summary comment
/-!
Summary:
- `weierstrassInterval k` defines `I_k = ((2k - 1)π, (2k + 1)π)`.
- `sin_half_angle_identity` and `cos_half_angle_identity` prove `sin x = 2t/(1+t^2)` and
  `cos x = (1-t^2)/(1+t^2)` for `t = tan (x / 2)` whenever `cos (x / 2) ≠ 0`.
- `hasDerivAt_weierstrass_inv` proves `HasDerivAt (fun t => 2 * arctan t + 2 * k * π) (2/(1+t^2)) t`.
- `weierstrass_universal_substitution` establishes the pullback primitive identity for `G ∘ tan(·/2)`.
-/

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.WeierstrassUniversalSubstitution
