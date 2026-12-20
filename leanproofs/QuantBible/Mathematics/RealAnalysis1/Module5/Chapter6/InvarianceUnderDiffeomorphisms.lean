/-
QuantBible — Mathematics / Real Analysis 1 / Module 5 / Chapter 6: Primitives
Statement 3: Invariance of Primitives under Diffeomorphisms.

Formalizes:
- Proposition 1 (Pullback): If `F` is a primitive of `f` on `I` and `φ : ℝ → ℝ` maps `J` into `I`
  with derivative `φ'` on `J`, then `Φ = F ∘ φ` is a primitive of `(f ∘ φ) * φ'` on `J`.
- Proposition 2 (Pushforward / Inverse direction): If `ψ` is a right/left inverse of `φ` on `I`
  with `φ' (ψ x) ≠ 0`, `ψ` differentiable with derivative `(φ' (ψ x))⁻¹` on `I`, and `G` is a
  primitive of `(f ∘ φ) * φ'` on `J`, then `Ψ = G ∘ ψ` is a primitive of `f` on `I`.
- Constant-shift preservation: If `F₁ x - F₂ x = C` for all `x ∈ I`, then
  `(F₁ ∘ φ) t - (F₂ ∘ φ) t = C` for all `t ∈ J`.
- Non-vacuity witness: `F(x) = x^2`, `f(x) = 2x`, `φ(t) = 3t + 1`, `ψ(x) = (x - 1) / 3`.
-/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Real.Basic

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.InvarianceUnderDiffeomorphisms

/-! ## Zone 1: Definitions -/

/-- `IsPrimitiveOn F f I` states that `F` has derivative `f x` at every point `x ∈ I`. -/
def IsPrimitiveOn (F f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x ∈ I, HasDerivAt F (f x) x

/-! ## Zone 2: Auxiliary Lemmas -/

/-- Derivative of the inverse map cancels the nonvanishing derivative factor. -/
lemma mul_inv_cancel_factor {a b : ℝ} (hb : b ≠ 0) : a * b * b⁻¹ = a := by
  field_simp [hb]

/-! ## Zone 3: Proposition 1 (Pullback of Primitives) -/

/-- **Proposition 1 (Pullback of Primitives).**
If `F` is a primitive of `f` on `I`, `φ` maps `J` into `I`, and `φ` has derivative `φ' t`
at every `t ∈ J`, then `F ∘ φ` is a primitive of `fun t => f (φ t) * φ' t` on `J`. -/
theorem primitive_pullback
    {I J : Set ℝ} {F f φ φ' : ℝ → ℝ}
    (hF : IsPrimitiveOn F f I)
    (hφ_maps : Set.MapsTo φ J I)
    (hφ_deriv : ∀ t ∈ J, HasDerivAt φ (φ' t) t) :
    IsPrimitiveOn (F ∘ φ) (fun t => f (φ t) * φ' t) J := by
  intro t ht
  exact (hF (φ t) (hφ_maps ht)).comp t (hφ_deriv t ht)

/-- Pointwise `deriv` form of Proposition 1. -/
theorem deriv_primitive_pullback
    {I J : Set ℝ} {F f φ φ' : ℝ → ℝ}
    (hF : IsPrimitiveOn F f I)
    (hφ_maps : Set.MapsTo φ J I)
    (hφ_deriv : ∀ t ∈ J, HasDerivAt φ (φ' t) t)
    {t : ℝ} (ht : t ∈ J) :
    deriv (F ∘ φ) t = f (φ t) * φ' t :=
  (primitive_pullback hF hφ_maps hφ_deriv t ht).deriv

/-! ## Zone 4: Proposition 2 (Pushforward via Inverse Diffeomorphism) -/

/-- **Proposition 2 (Inverse Direction / Pushforward of Primitives).**
If `G` is a primitive of `(f ∘ φ) * φ'` on `J`, `ψ : ℝ → ℝ` maps `I` into `J` as a right inverse
of `φ` on `I`, `φ' (ψ x) ≠ 0` for all `x ∈ I`, and `ψ` has derivative `(φ' (ψ x))⁻¹` at every
`x ∈ I`, then `G ∘ ψ` is a primitive of `f` on `I`. -/
theorem primitive_pushforward
    {I J : Set ℝ} {G f φ φ' ψ : ℝ → ℝ}
    (hG : IsPrimitiveOn G (fun t => f (φ t) * φ' t) J)
    (hψ_maps : Set.MapsTo ψ I J)
    (h_right_inv : ∀ x ∈ I, φ (ψ x) = x)
    (hφ'_ne : ∀ x ∈ I, φ' (ψ x) ≠ 0)
    (hψ_deriv : ∀ x ∈ I, HasDerivAt ψ (φ' (ψ x))⁻¹ x) :
    IsPrimitiveOn (G ∘ ψ) f I := by
  intro x hx
  have hcomp : HasDerivAt (G ∘ ψ) ((f (φ (ψ x)) * φ' (ψ x)) * (φ' (ψ x))⁻¹) x :=
    (hG (ψ x) (hψ_maps hx)).comp x (hψ_deriv x hx)
  rw [h_right_inv x hx, mul_inv_cancel_factor (hφ'_ne x hx)] at hcomp
  exact hcomp

/-- Pointwise `deriv` form of Proposition 2. -/
theorem deriv_primitive_pushforward
    {I J : Set ℝ} {G f φ φ' ψ : ℝ → ℝ}
    (hG : IsPrimitiveOn G (fun t => f (φ t) * φ' t) J)
    (hψ_maps : Set.MapsTo ψ I J)
    (h_right_inv : ∀ x ∈ I, φ (ψ x) = x)
    (hφ'_ne : ∀ x ∈ I, φ' (ψ x) ≠ 0)
    (hψ_deriv : ∀ x ∈ I, HasDerivAt ψ (φ' (ψ x))⁻¹ x)
    {x : ℝ} (hx : x ∈ I) :
    deriv (G ∘ ψ) x = f x :=
  (primitive_pushforward hG hψ_maps h_right_inv hφ'_ne hψ_deriv x hx).deriv

/-! ## Zone 5: Constant-Shift Preservation -/

/-- **Constant-Shift Preservation.**
If two primitives `F₁, F₂` differ by a constant `C` on `I`, then their pullbacks `F₁ ∘ φ` and
`F₂ ∘ φ` differ by the same constant `C` on `J`. -/
theorem constant_shift_preserved
    {I J : Set ℝ} {F₁ F₂ φ : ℝ → ℝ} {C : ℝ}
    (hφ_maps : Set.MapsTo φ J I)
    (hdiff : ∀ x ∈ I, F₁ x - F₂ x = C) :
    ∀ t ∈ J, (F₁ ∘ φ) t - (F₂ ∘ φ) t = C := by
  intro t ht
  exact hdiff (φ t) (hφ_maps ht)

/-! ## Zone 6: Non-Vacuity Witness -/

/-- Non-vacuity witness using `F(x) = x^2`, `f(x) = 2x`, `φ(t) = 3t + 1`, `ψ(x) = (x - 1) / 3`
on `Set.univ`. -/
theorem nonvacuity_witness :
    ∃ (I J : Set ℝ) (F f φ φ' ψ : ℝ → ℝ),
      I.Nonempty ∧
      IsPrimitiveOn F f I ∧
      Set.MapsTo φ J I ∧
      Set.MapsTo ψ I J ∧
      (∀ t ∈ J, HasDerivAt φ (φ' t) t) ∧
      (∀ x ∈ I, φ (ψ x) = x) ∧
      (∀ x ∈ I, φ' (ψ x) ≠ 0) ∧
      (∀ x ∈ I, HasDerivAt ψ (φ' (ψ x))⁻¹ x) := by
  refine ⟨Set.univ, Set.univ,
    (fun x => x ^ 2),
    (fun x => 2 * x),
    (fun t => 3 * t + 1),
    (fun _ => 3),
    (fun x => (x - 1) / 3),
    Set.univ_nonempty,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    simpa [pow_one] using (hasDerivAt_pow 2 x)
  · intro _ _; trivial
  · intro _ _; trivial
  · intro t _
    have h1 : HasDerivAt (fun s => 3 * s) 3 t := by
      simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
    exact h1.add_const (1 : ℝ)
  · intro x _; ring
  · intro _ _; norm_num
  · intro x _
    have h1 : HasDerivAt (fun y => y - 1) 1 x := (hasDerivAt_id x).sub_const (1 : ℝ)
    simpa using h1.div_const (3 : ℝ)

/-! ## Zone 7: Export / Interface Notes -/

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.InvarianceUnderDiffeomorphisms
