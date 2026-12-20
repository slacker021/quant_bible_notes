import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The Three Euler Substitutions for Quadratic Irrationals

Formalization of Chapter 6, Statement 12 (`EulerSubstitutionsQuadratic`):
* **Proposition 1 (First Euler Substitution, `a > 0`)**: Setting `√(ax² + bx + c) = s√a · x + t`
  with `s ∈ {1, -1}` rationalizes the conic `y² = ax² + bx + c` via
  `x(t) = (t² - c) / (b - 2s√a·t)`, with `y(t) = (-s√a·t² + bt - s√a·c) / (b - 2s√a·t)` and
  `dx/dt = 2(-s√a·t² + bt - sc√a) / (b - 2s√a·t)²`.
* **Proposition 2 (Second Euler Substitution, `c > 0`)**: Setting `√(ax² + bx + c) = x·t + s√c`
  with `s ∈ {1, -1}` rationalizes the conic via
  `x(t) = (2s√c·t - b) / (a - t²)`, with `y(t) = (s√c·t² - bt + sa√c) / (a - t²)` and
  `dx/dt = 2(s√c·t² - bt + sa√c) / (a - t²)²`.
* **Proposition 3 (Third Euler Substitution, real roots `x₁ ≠ x₂`)**: For
  `ax² + bx + c = a(x - x₁)(x - x₂)`, setting `√(a(x - x₁)(x - x₂)) = t(x - x₁)` rationalizes
  the conic via `x(t) = (ax₂ - x₁t²) / (a - t²)`, with `y(t) = a(x₂ - x₁)t / (a - t²)` and
  `dx/dt = 2a(x₂ - x₁)t / (a - t²)²`.
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.EulerSubstitutionsQuadratic

/-! ## Zone 1: Core Definitions -/

/-- The quadratic polynomial `a x² + b x + c`. -/
def quadratic (a b c x : ℝ) : ℝ :=
  a * x ^ 2 + b * x + c

/-- First Euler substitution parameterization `x(t)` (with sign `s = ±1`). -/
noncomputable def euler1X (a b c s t : ℝ) : ℝ :=
  (t ^ 2 - c) / (b - 2 * s * Real.sqrt a * t)

/-- First Euler substitution parameterization `y(t)`. -/
noncomputable def euler1Y (a b c s t : ℝ) : ℝ :=
  (-s * Real.sqrt a * t ^ 2 + b * t - s * Real.sqrt a * c) / (b - 2 * s * Real.sqrt a * t)

/-- First Euler substitution derivative `dx/dt`. -/
noncomputable def euler1DX (a b c s t : ℝ) : ℝ :=
  2 * (-s * Real.sqrt a * t ^ 2 + b * t - s * c * Real.sqrt a) / (b - 2 * s * Real.sqrt a * t) ^ 2

/-- Second Euler substitution parameterization `x(t)` (with sign `s = ±1`). -/
noncomputable def euler2X (a b c s t : ℝ) : ℝ :=
  (2 * s * Real.sqrt c * t - b) / (a - t ^ 2)

/-- Second Euler substitution parameterization `y(t)`. -/
noncomputable def euler2Y (a b c s t : ℝ) : ℝ :=
  (s * Real.sqrt c * t ^ 2 - b * t + s * a * Real.sqrt c) / (a - t ^ 2)

/-- Second Euler substitution derivative `dx/dt`. -/
noncomputable def euler2DX (a b c s t : ℝ) : ℝ :=
  2 * (s * Real.sqrt c * t ^ 2 - b * t + s * a * Real.sqrt c) / (a - t ^ 2) ^ 2

/-- Third Euler substitution parameterization `x(t)`. -/
noncomputable def euler3X (a x₁ x₂ t : ℝ) : ℝ :=
  (a * x₂ - x₁ * t ^ 2) / (a - t ^ 2)

/-- Third Euler substitution parameterization `y(t)`. -/
noncomputable def euler3Y (a x₁ x₂ t : ℝ) : ℝ :=
  a * (x₂ - x₁) * t / (a - t ^ 2)

/-- Third Euler substitution derivative `dx/dt`. -/
noncomputable def euler3DX (a x₁ x₂ t : ℝ) : ℝ :=
  2 * a * (x₂ - x₁) * t / (a - t ^ 2) ^ 2

/-! ## Zone 2: Algebraic Consistency Lemmas -/

/-- `euler1Y` agrees with the defining substitution `s * √a * x(t) + t`. -/
lemma euler1_y_eq {a b c s t : ℝ} (hden : b - 2 * s * Real.sqrt a * t ≠ 0) :
    s * Real.sqrt a * euler1X a b c s t + t = euler1Y a b c s t := by
  unfold euler1X euler1Y
  rw [mul_div_assoc', div_add' _ _ _ hden, div_eq_div_iff hden hden]
  ring

/-- `euler2Y` agrees with the defining substitution `x(t) * t + s * √c`. -/
lemma euler2_y_eq {a b c s t : ℝ} (hden : a - t ^ 2 ≠ 0) :
    euler2X a b c s t * t + s * Real.sqrt c = euler2Y a b c s t := by
  unfold euler2X euler2Y
  field_simp [hden]
  ring

/-- `euler3Y` agrees with the defining substitution `t * (x(t) - x₁)`. -/
lemma euler3_y_eq {a x₁ x₂ t : ℝ} (hden : a - t ^ 2 ≠ 0) :
    t * (euler3X a x₁ x₂ t - x₁) = euler3Y a x₁ x₂ t := by
  unfold euler3X euler3Y
  field_simp [hden]
  ring

/-! ## Zone 3: Proposition 1 — First Euler Substitution (`a > 0`) -/

/-- Algebraic rationalization identity for the first Euler substitution (`a > 0`, `s² = 1`). -/
theorem euler1_rationalizes {a b c s t : ℝ} (ha : 0 < a) (hs : s ^ 2 = 1)
    (hden : b - 2 * s * Real.sqrt a * t ≠ 0) :
    quadratic a b c (euler1X a b c s t) = (euler1Y a b c s t) ^ 2 := by
  rw [← euler1_y_eq hden]
  unfold quadratic euler1X
  have hsq : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
  have h4 : (s * Real.sqrt a) ^ 2 = a := by
    rw [mul_pow, hs, hsq, one_mul]
  set d := b - 2 * s * Real.sqrt a * t with hd_def
  change a * ((t ^ 2 - c) / d) ^ 2 + b * ((t ^ 2 - c) / d) + c =
    (s * Real.sqrt a * ((t ^ 2 - c) / d) + t) ^ 2
  have hd : d ≠ 0 := hden
  have hmul : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
  apply (mul_left_inj' hmul).mp
  have hl : (a * ((t ^ 2 - c) / d) ^ 2 + b * ((t ^ 2 - c) / d) + c) * d ^ 2 =
      a * (t ^ 2 - c) ^ 2 + b * (t ^ 2 - c) * d + c * d ^ 2 := by
    field_simp [hd]
  have hr : (s * Real.sqrt a * ((t ^ 2 - c) / d) + t) ^ 2 * d ^ 2 =
      (s * Real.sqrt a * (t ^ 2 - c) + t * d) ^ 2 := by
    field_simp [hd]
  rw [hl, hr, hd_def]
  have hdiff : (s * Real.sqrt a * (t ^ 2 - c) + t * (b - 2 * s * Real.sqrt a * t)) ^ 2 -
      (a * (t ^ 2 - c) ^ 2 + b * (t ^ 2 - c) * (b - 2 * s * Real.sqrt a * t) +
        c * (b - 2 * s * Real.sqrt a * t) ^ 2) =
      ((s * Real.sqrt a) ^ 2 - a) * (t ^ 2 - c) ^ 2 := by
    ring
  rw [h4, sub_self, zero_mul] at hdiff
  linarith

/-- Derivative formula `dx/dt` for the first Euler substitution. -/
theorem euler1_hasDerivAt {a b c s t : ℝ} (hden : b - 2 * s * Real.sqrt a * t ≠ 0) :
    HasDerivAt (euler1X a b c s) (euler1DX a b c s t) t := by
  unfold euler1X euler1DX
  have hnum : HasDerivAt (fun u : ℝ => u ^ 2 - c) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).sub_const c
  have hdenom : HasDerivAt (fun u : ℝ => b - 2 * s * Real.sqrt a * u)
      (-(2 * s * Real.sqrt a)) t := by
    have h1 : HasDerivAt (fun u : ℝ => 2 * s * Real.sqrt a * u) (2 * s * Real.sqrt a) t := by
      have h := (hasDerivAt_id t).const_mul (2 * s * Real.sqrt a)
      exact h.congr_deriv (mul_one _)
    exact h1.const_sub b
  convert hnum.div hdenom hden using 1
  ring

/-! ## Zone 4: Proposition 2 — Second Euler Substitution (`c > 0`) -/

/-- Algebraic rationalization identity for the second Euler substitution (`c > 0`, `s² = 1`). -/
theorem euler2_rationalizes {a b c s t : ℝ} (hc : 0 < c) (hs : s ^ 2 = 1)
    (hden : a - t ^ 2 ≠ 0) :
    quadratic a b c (euler2X a b c s t) = (euler2Y a b c s t) ^ 2 := by
  rw [← euler2_y_eq hden]
  unfold quadratic euler2X
  have hsq : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt (le_of_lt hc)
  have h4 : (s * Real.sqrt c) ^ 2 = c := by
    rw [mul_pow, hs, hsq, one_mul]
  field_simp [hden]
  nlinarith [h4]

/-- Derivative formula `dx/dt` for the second Euler substitution. -/
theorem euler2_hasDerivAt {a b c s t : ℝ} (hden : a - t ^ 2 ≠ 0) :
    HasDerivAt (euler2X a b c s) (euler2DX a b c s t) t := by
  unfold euler2X euler2DX
  have hnum : HasDerivAt (fun u : ℝ => 2 * s * Real.sqrt c * u - b)
      (2 * s * Real.sqrt c) t := by
    have h1 : HasDerivAt (fun u : ℝ => 2 * s * Real.sqrt c * u) (2 * s * Real.sqrt c) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * s * Real.sqrt c)
    exact h1.sub_const b
  have hdenom : HasDerivAt (fun u : ℝ => a - u ^ 2) (-(2 * t)) t := by
    have h1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using (hasDerivAt_pow 2 t)
    exact h1.const_sub a
  convert hnum.div hdenom hden using 1
  ring

/-! ## Zone 5: Proposition 3 — Third Euler Substitution (Real Roots `x₁ ≠ x₂`) -/

/-- Algebraic rationalization identity for the third Euler substitution. -/
theorem euler3_rationalizes {a x₁ x₂ t : ℝ} (hden : a - t ^ 2 ≠ 0) :
    a * (euler3X a x₁ x₂ t - x₁) * (euler3X a x₁ x₂ t - x₂) = (euler3Y a x₁ x₂ t) ^ 2 := by
  rw [← euler3_y_eq hden]
  unfold euler3X
  field_simp [hden]
  ring

/-- Derivative formula `dx/dt` for the third Euler substitution. -/
theorem euler3_hasDerivAt {a x₁ x₂ t : ℝ} (hden : a - t ^ 2 ≠ 0) :
    HasDerivAt (euler3X a x₁ x₂) (euler3DX a x₁ x₂ t) t := by
  unfold euler3X euler3DX
  have hnum : HasDerivAt (fun u : ℝ => a * x₂ - x₁ * u ^ 2) (-(x₁ * (2 * t))) t := by
    have h1 : HasDerivAt (fun u : ℝ => x₁ * u ^ 2) (x₁ * (2 * t)) t := by
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using (hasDerivAt_pow 2 t).const_mul x₁
    exact h1.const_sub (a * x₂)
  have hdenom : HasDerivAt (fun u : ℝ => a - u ^ 2) (-(2 * t)) t := by
    have h1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using (hasDerivAt_pow 2 t)
    exact h1.const_sub a
  convert hnum.div hdenom hden using 1
  ring

/-! ## Zone 6: Applicability Coverage -/

/-- If `a < 0`, `c < 0`, and the radicand is positive at some real point `x₀`,
then the discriminant `b² - 4ac` is strictly positive (so the quadratic has distinct real roots). -/
lemma discriminant_pos_of_pos_at {a b c x₀ : ℝ} (ha : a < 0)
    (hpos : 0 < quadratic a b c x₀) :
    0 < b ^ 2 - 4 * a * c := by
  unfold quadratic at hpos
  have hcomp : 4 * a * (a * x₀ ^ 2 + b * x₀ + c) =
      (2 * a * x₀ + b) ^ 2 - (b ^ 2 - 4 * a * c) := by ring
  have hneg : 4 * a * (a * x₀ ^ 2 + b * x₀ + c) < 0 := by
    nlinarith
  nlinarith [sq_nonneg (2 * a * x₀ + b)]

/-! ## Zone 7: Non-Vacuity Witnesses -/

/-- Concrete non-vacuity witness for the first Euler substitution (`a = 1, b = 0, c = 1, s = 1, t = 2`). -/
example : quadratic 1 0 1 (euler1X 1 0 1 1 2) = (euler1Y 1 0 1 1 2) ^ 2 ∧
    HasDerivAt (euler1X 1 0 1 1) (euler1DX 1 0 1 1 2) 2 := by
  have hden : (0 : ℝ) - 2 * 1 * Real.sqrt 1 * 2 ≠ 0 := by simp
  exact ⟨euler1_rationalizes (by norm_num) (by norm_num) hden, euler1_hasDerivAt hden⟩

/-- Concrete non-vacuity witness for the second Euler substitution (`a = 1, b = 0, c = 1, s = 1, t = 2`). -/
example : quadratic 1 0 1 (euler2X 1 0 1 1 2) = (euler2Y 1 0 1 1 2) ^ 2 ∧
    HasDerivAt (euler2X 1 0 1 1) (euler2DX 1 0 1 1 2) 2 := by
  have hden : (1 : ℝ) - 2 ^ 2 ≠ 0 := by norm_num
  exact ⟨euler2_rationalizes (by norm_num) (by norm_num) hden, euler2_hasDerivAt hden⟩

/-- Concrete non-vacuity witness for the third Euler substitution (`a = -1, x₁ = 0, x₂ = 1, t = 1`). -/
example : (-1 : ℝ) * (euler3X (-1) 0 1 1 - 0) * (euler3X (-1) 0 1 1 - 1) =
      (euler3Y (-1) 0 1 1) ^ 2 ∧
    HasDerivAt (euler3X (-1) 0 1) (euler3DX (-1) 0 1 1) 1 := by
  have hden : (-1 : ℝ) - 1 ^ 2 ≠ 0 := by norm_num
  exact ⟨euler3_rationalizes hden, euler3_hasDerivAt hden⟩

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.EulerSubstitutionsQuadratic
