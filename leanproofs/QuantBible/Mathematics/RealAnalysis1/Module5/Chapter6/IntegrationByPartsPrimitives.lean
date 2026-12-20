import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Integration by Parts for Primitives

Formalization of Chapter 6, Statement 7 (`IntegrationByPartsPrimitives`):
* **Proposition 1 (Forward)**: If `u, v : ℝ → ℝ` have derivatives `u', v'` on `I` and `W` is a
  primitive of `u' * v` on `I`, then `Q = u * v - W` is a primitive of `u * v'` on `I`.
* **Proposition 1 (Converse)**: If `Q` is a primitive of `u * v'` on `I`, then `W = u * v - Q` is
  a primitive of `u' * v` on `I` and `Q = u * v - W`.
* **Theorem (Exact Set Equality)**:
  `indefiniteIntegral I (u * v') = { F | ∃ W ∈ indefiniteIntegral I (u' * v), F = u * v - W }`.
* **Existence Corollary**: If `u' * v` admits a primitive on `I`, then `u * v'` admits a primitive
  on `I`.
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.IntegrationByPartsPrimitives

/-! ## Zone 1: Core Definitions -/

/-- `F` is a primitive (antiderivative) of `f` on `I`. -/
def IsPrimitiveOn (I : Set ℝ) (F f : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, HasDerivWithinAt F (f x) I x

/-- The indefinite integral of `f` on `I`: the set of all primitives of `f` on `I`. -/
def indefiniteIntegral (I : Set ℝ) (f : ℝ → ℝ) : Set (ℝ → ℝ) :=
  { F | IsPrimitiveOn I F f }

/-! ## Zone 2: Product Rule & Rearrangement Lemmas -/

/-- Product rule within `I` for pointwise functions `u` and `v`. -/
lemma hasDerivWithinAt_mul_of_primitives {I : Set ℝ} {u v u' v' : ℝ → ℝ}
    (hu : IsPrimitiveOn I u u') (hv : IsPrimitiveOn I v v') {x : ℝ} (hx : x ∈ I) :
    HasDerivWithinAt (u * v) (u' x * v x + u x * v' x) I x :=
  (hu x hx).mul (hv x hx)

/-- Pointwise algebraic identity isolating `u * v'`. -/
lemma mul_sub_left_cancel (a b : ℝ) : (a + b) - a = b := by ring

/-- Pointwise algebraic identity isolating `u' * v`. -/
lemma mul_sub_right_cancel (a b : ℝ) : (a + b) - b = a := by ring

/-! ## Zone 3: Forward Direction (`Q = u * v - W`) -/

/-- **Proposition 1 (Forward)**: If `u, v` have derivatives `u', v'` on `I` and `W` is a
primitive of `u' * v` on `I`, then `Q = u * v - W` is a primitive of `u * v'` on `I`. -/
theorem isPrimitiveOn_sub_of_mul_left {I : Set ℝ} {u v u' v' W : ℝ → ℝ}
    (hu : IsPrimitiveOn I u u') (hv : IsPrimitiveOn I v v')
    (hW : IsPrimitiveOn I W (u' * v)) :
    IsPrimitiveOn I (u * v - W) (u * v') := by
  intro x hx
  have hprod := hasDerivWithinAt_mul_of_primitives hu hv hx
  have hsub := hprod.sub (hW x hx)
  simpa [Pi.mul_apply, mul_sub_left_cancel] using hsub

/-- Existence corollary: if `u' * v` admits a primitive on `I`, then `u * v'` also admits a
primitive on `I`. -/
theorem exists_primitive_mul_right {I : Set ℝ} {u v u' v' : ℝ → ℝ}
    (hu : IsPrimitiveOn I u u') (hv : IsPrimitiveOn I v v')
    (hex : ∃ W, IsPrimitiveOn I W (u' * v)) :
    ∃ Q, IsPrimitiveOn I Q (u * v') := by
  obtain ⟨W, hW⟩ := hex
  exact ⟨u * v - W, isPrimitiveOn_sub_of_mul_left hu hv hW⟩

/-! ## Zone 4: Converse Direction (`W = u * v - Q`) -/

/-- **Proposition 1 (Converse)**: If `u, v` have derivatives `u', v'` on `I` and `Q` is a
primitive of `u * v'` on `I`, then `W = u * v - Q` is a primitive of `u' * v` on `I`. -/
theorem isPrimitiveOn_sub_of_mul_right {I : Set ℝ} {u v u' v' Q : ℝ → ℝ}
    (hu : IsPrimitiveOn I u u') (hv : IsPrimitiveOn I v v')
    (hQ : IsPrimitiveOn I Q (u * v')) :
    IsPrimitiveOn I (u * v - Q) (u' * v) := by
  intro x hx
  have hprod := hasDerivWithinAt_mul_of_primitives hu hv hx
  have hsub := hprod.sub (hQ x hx)
  simpa [Pi.mul_apply, mul_sub_right_cancel] using hsub

/-! ## Zone 5: Exact Set Equality -/

/-- **Theorem (Integration by Parts for Primitives)**:
For differentiable `u, v` on `I` with derivatives `u', v'`, the indefinite integral of `u * v'`
equals `{ F | ∃ W ∈ indefiniteIntegral I (u' * v), F = u * v - W }`. -/
theorem integration_by_parts_primitives_eq {I : Set ℝ} {u v u' v' : ℝ → ℝ}
    (hu : IsPrimitiveOn I u u') (hv : IsPrimitiveOn I v v') :
    indefiniteIntegral I (u * v') =
      { F | ∃ W ∈ indefiniteIntegral I (u' * v), F = u * v - W } := by
  ext F
  constructor
  · intro hF
    refine ⟨u * v - F, isPrimitiveOn_sub_of_mul_right hu hv hF, ?_⟩
    funext x
    simp [Pi.sub_apply]
  · rintro ⟨W, hW, rfl⟩
    exact isPrimitiveOn_sub_of_mul_left hu hv hW

/-! ## Zone 6: Non-Vacuity Witness -/

/-- Concrete witness on `Set.univ`: `u(x) = x`, `v(x) = x`, `u'(x) = 1`, `v'(x) = 1`,
`W(x) = x^2 / 2` is a primitive of `1 * x`, so `Q(x) = x * x - x^2 / 2` is a primitive of `x * 1`. -/
theorem nonvacuity_witness :
    IsPrimitiveOn Set.univ
      ((fun x : ℝ => x) * (fun x : ℝ => x) - fun x : ℝ => x ^ 2 / 2)
      ((fun x : ℝ => x) * (fun _ : ℝ => (1 : ℝ))) := by
  have hu : IsPrimitiveOn Set.univ (fun x : ℝ => x) (fun _ : ℝ => (1 : ℝ)) :=
    fun x _ => hasDerivWithinAt_id x Set.univ
  have hv : IsPrimitiveOn Set.univ (fun x : ℝ => x) (fun _ : ℝ => (1 : ℝ)) := hu
  have hW : IsPrimitiveOn Set.univ (fun x : ℝ => x ^ 2 / 2)
      ((fun _ : ℝ => (1 : ℝ)) * (fun x : ℝ => x)) := by
    intro x _
    have hpow := (hasDerivAt_pow 2 x).div_const (2 : ℝ)
    have h := hpow.hasDerivWithinAt (s := Set.univ)
    convert h using 1
    simp [Pi.mul_apply]
  exact isPrimitiveOn_sub_of_mul_left hu hv hW

/-! ## Zone 7: Axiom Audit -/

#print axioms isPrimitiveOn_sub_of_mul_left
#print axioms isPrimitiveOn_sub_of_mul_right
#print axioms integration_by_parts_primitives_eq
#print axioms nonvacuity_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.IntegrationByPartsPrimitives
