import Mathlib

/-!
# Direct Substitution Property for Algebraic Functions

Formalization of the direct substitution property for:
1. Polynomial functions `P : Polynomial ℝ` at any `a : ℝ`.
2. Rational functions `P / Q` at any `a : ℝ` with `Q.eval a ≠ 0`.
3. `n`-th root functions `nthRoot n` at any `a > 0` (arbitrary `n : ℕ`) and at any `a : ℝ`
   when `n` is odd.
-/

open Filter Topology

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2

/-- Real `n`-th root extended symmetrically to negative reals (used for odd `n`). -/
noncomputable def nthRoot (n : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ ((n : ℝ)⁻¹) else -((-x) ^ ((n : ℝ)⁻¹))

/-- Theorem 1 (Direct Substitution for Polynomials):
For any polynomial `P` over `ℝ` and any `a : ℝ`, `lim_{x → a} P(x) = P(a)`. -/
theorem directSubstitution_polynomial (P : Polynomial ℝ) (a : ℝ) :
    Tendsto (fun x => P.eval x) (𝓝[≠] a) (𝓝 (P.eval a)) :=
  (P.continuous.tendsto a).mono_left nhdsWithin_le_nhds

/-- Theorem 2 (Direct Substitution for Rational Functions):
For any polynomials `P, Q` over `ℝ` and any `a : ℝ` with `Q(a) ≠ 0`,
`lim_{x → a} P(x) / Q(x) = P(a) / Q(a)`. -/
theorem directSubstitution_rational (P Q : Polynomial ℝ) (a : ℝ) (hQ : Q.eval a ≠ 0) :
    Tendsto (fun x => P.eval x / Q.eval x) (𝓝[≠] a) (𝓝 (P.eval a / Q.eval a)) :=
  (directSubstitution_polynomial P a).div (directSubstitution_polynomial Q a) hQ

/-- Theorem 3, Case 1 (Direct Substitution for `n`-th Root at `a > 0`):
For any `n : ℕ` and any `a > 0`, `lim_{x → a} nthRoot n x = nthRoot n a`. -/
theorem directSubstitution_nthRoot_pos (n : ℕ) (a : ℝ) (ha : 0 < a) :
    Tendsto (nthRoot n) (𝓝[≠] a) (𝓝 (nthRoot n a)) := by
  have hval : nthRoot n a = a ^ ((n : ℝ)⁻¹) := by
    simp [nthRoot, ha.le]
  rw [hval]
  have hcont : ContinuousAt (fun x : ℝ => x ^ ((n : ℝ)⁻¹)) a :=
    Real.continuousAt_rpow_const a ((n : ℝ)⁻¹) (Or.inl ha.ne')
  have heq : nthRoot n =ᶠ[𝓝[≠] a] fun x : ℝ => x ^ ((n : ℝ)⁻¹) := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ha)] with x hx
    simp [nthRoot, (Set.mem_Ioi.mp hx).le]
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm

/-- Theorem 3, Cases 2–3 (Direct Substitution for `n`-th Root, odd `n`):
For any odd `n : ℕ` and any `a : ℝ`, `lim_{x → a} nthRoot n x = nthRoot n a`. -/
theorem directSubstitution_nthRoot_odd (n : ℕ) (hn : Odd n) (a : ℝ) :
    Tendsto (nthRoot n) (𝓝[≠] a) (𝓝 (nthRoot n a)) := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact (by decide : ¬ Odd 0) hn)
  have hinv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn_pos)
  have hcont_rpow : Continuous (fun x : ℝ => x ^ ((n : ℝ)⁻¹)) :=
    Real.continuous_rpow_const hinv_pos.le
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hval : nthRoot n a = -((-a) ^ ((n : ℝ)⁻¹)) := by
      simp [nthRoot, not_le.mpr ha]
    rw [hval]
    have hcont : ContinuousAt (fun x : ℝ => -((-x) ^ ((n : ℝ)⁻¹))) a :=
      (hcont_rpow.comp continuous_neg).neg.continuousAt
    have heq : nthRoot n =ᶠ[𝓝[≠] a] fun x : ℝ => -((-x) ^ ((n : ℝ)⁻¹)) := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ha)] with x hx
      simp [nthRoot, not_le.mpr (Set.mem_Iio.mp hx)]
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm
  · have hval : nthRoot n 0 = 0 := by
      simp [nthRoot, Real.zero_rpow hinv_pos.ne']
    rw [hval]
    have hle : ∀ x : ℝ, ‖nthRoot n x‖ ≤ |x| ^ ((n : ℝ)⁻¹) := by
      intro x
      by_cases hx : 0 ≤ x
      · simp [nthRoot, hx, abs_of_nonneg hx,
          Real.norm_of_nonneg (Real.rpow_nonneg hx _)]
      · have hx' : x < 0 := lt_of_not_ge hx
        simp [nthRoot, hx, abs_of_neg hx',
          Real.norm_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hx'.le) _)]
    have hzero : Tendsto (fun x : ℝ => |x| ^ ((n : ℝ)⁻¹)) (𝓝[≠] 0) (𝓝 0) := by
      have h : ContinuousAt (fun x : ℝ => |x| ^ ((n : ℝ)⁻¹)) 0 :=
        (hcont_rpow.comp continuous_abs).continuousAt
      simpa [Real.zero_rpow hinv_pos.ne'] using h.tendsto.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm hle hzero
  · exact directSubstitution_nthRoot_pos n a ha

/-- Non-vacuity witness for the polynomial, rational, and `n`-th root theorems. -/
theorem directSubstitution_nonvacuity_witness :
    Tendsto (fun x => (Polynomial.X ^ 2 + 1 : Polynomial ℝ).eval x) (𝓝[≠] 2)
      (𝓝 ((Polynomial.X ^ 2 + 1 : Polynomial ℝ).eval 2)) ∧
    Tendsto (fun x => (Polynomial.X + 1 : Polynomial ℝ).eval x /
        (Polynomial.X ^ 2 + 1 : Polynomial ℝ).eval x) (𝓝[≠] 2)
      (𝓝 ((Polynomial.X + 1 : Polynomial ℝ).eval 2 /
        (Polynomial.X ^ 2 + 1 : Polynomial ℝ).eval 2)) ∧
    Tendsto (nthRoot 3) (𝓝[≠] (-8)) (𝓝 (nthRoot 3 (-8))) := by
  refine ⟨directSubstitution_polynomial _ 2, ?_, ?_⟩
  · exact directSubstitution_rational _ _ 2 (by norm_num)
  · exact directSubstitution_nthRoot_odd 3 (by decide) (-8)

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.directSubstitution_polynomial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms directSubstitution_polynomial

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.directSubstitution_rational' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms directSubstitution_rational

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.directSubstitution_nthRoot_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms directSubstitution_nthRoot_pos

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.directSubstitution_nthRoot_odd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms directSubstitution_nthRoot_odd

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2
