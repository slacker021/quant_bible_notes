import Mathlib

/-!
# Derivative Criterion for Distinct Complex Zeros

Formalizes the derivative criterion for distinct complex zeros of a complex
polynomial `p : Polynomial ℂ` with `1 ≤ p.natDegree`.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1

open Polynomial

/-- For a nonzero polynomial `p` over `ℂ` and a root `z` of `p`, the formal
derivative vanishes at `z` if and only if the algebraic multiplicity of `z`
is at least `2`. -/
theorem derivative_eval_eq_zero_iff_two_le_rootMultiplicity
    {p : Polynomial ℂ} (hp : p ≠ 0) {z : ℂ} (hz : p.eval z = 0) :
    p.derivative.eval z = 0 ↔ 2 ≤ p.rootMultiplicity z := by
  have hpos : 0 < p.rootMultiplicity z :=
    (rootMultiplicity_pos hp).mpr hz
  obtain ⟨q, hpq, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp z
  have hq : q.eval z ≠ 0 := by
    intro hqz
    exact hndvd (dvd_iff_isRoot.mpr hqz)
  set k := p.rootMultiplicity z
  have hderiv : p.derivative.eval z =
      (derivative ((X - C z) ^ k)).eval z * q.eval z := by
    rw [hpq, derivative_mul, eval_add, eval_mul, eval_mul, eval_pow,
      eval_sub, eval_X, eval_C, sub_self, zero_pow hpos.ne', zero_mul, add_zero]
  rw [hderiv, derivative_pow, derivative_sub, derivative_X, derivative_C,
    sub_zero, mul_one, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C,
    sub_self]
  constructor
  · intro h
    by_contra hk
    have hk1 : k = 1 := by omega
    rw [hk1] at h
    norm_num at h
    exact hq h
  · intro hk
    have hksub : k - 1 ≠ 0 := by omega
    rw [zero_pow hksub, mul_zero, zero_mul]

/-- **Derivative Criterion for Distinct Complex Zeros (Nodup form).**
For `p : Polynomial ℂ` with `p.natDegree ≥ 1`, all complex roots of `p` are
simple (`p.roots.Nodup`) if and only if `p` and `p.derivative` share no common
complex zero. -/
theorem roots_nodup_iff_no_common_zero_derivative
    {p : Polynomial ℂ} (hdeg : 1 ≤ p.natDegree) :
    p.roots.Nodup ↔ ∀ z : ℂ, ¬(p.eval z = 0 ∧ p.derivative.eval z = 0) := by
  have hp : p ≠ 0 := by
    intro hp0
    rw [hp0, natDegree_zero] at hdeg
    omega
  rw [Multiset.nodup_iff_count_le_one]
  constructor
  · intro hnodup z ⟨hz, hdz⟩
    have h2 : 2 ≤ p.rootMultiplicity z :=
      (derivative_eval_eq_zero_iff_two_le_rootMultiplicity hp hz).mp hdz
    have h1 : p.roots.count z ≤ 1 := hnodup z
    rw [count_roots] at h1
    omega
  · intro hno z
    rw [count_roots]
    by_cases hz : p.eval z = 0
    · have hndz : p.derivative.eval z ≠ 0 := fun hdz => hno z ⟨hz, hdz⟩
      have hlt2 : ¬(2 ≤ p.rootMultiplicity z) := by
        intro h2
        exact hndz ((derivative_eval_eq_zero_iff_two_le_rootMultiplicity hp hz).mpr h2)
      omega
    · rw [rootMultiplicity_eq_zero hz]
      omega

/-- **Derivative Criterion for Distinct Complex Zeros (Cardinality form).**
For `p : Polynomial ℂ` with `p.natDegree ≥ 1`, `p` has `p.natDegree` distinct
complex zeros (`p.roots.toFinset.card = p.natDegree`) if and only if `p` and
`p.derivative` share no common complex zero. -/
theorem roots_toFinset_card_eq_natDegree_iff_no_common_zero_derivative
    {p : Polynomial ℂ} (hdeg : 1 ≤ p.natDegree) :
    p.roots.toFinset.card = p.natDegree ↔
      ∀ z : ℂ, ¬(p.eval z = 0 ∧ p.derivative.eval z = 0) := by
  have hcard : p.roots.card = p.natDegree :=
    (splits_iff_card_roots).mp (IsAlgClosed.splits p)
  rw [← hcard, Multiset.toFinset_card_eq_card_iff_nodup]
  exact roots_nodup_iff_no_common_zero_derivative hdeg

/-- Non-vacuity witness: `p(z) = z^2 - 1` has degree `2 ≥ 1`, shares no common
zero with `p'(z) = 2z`, and therefore has `2` distinct complex zeros (`p.roots.Nodup`). -/
theorem nonvacuity_witness_X_sq_sub_one :
    let p : Polynomial ℂ := X ^ 2 - 1
    1 ≤ p.natDegree ∧
      (∀ z : ℂ, ¬(p.eval z = 0 ∧ p.derivative.eval z = 0)) ∧
      p.roots.Nodup := by
  dsimp only
  have hdeg_eq : (X ^ 2 - 1 : Polynomial ℂ).natDegree = 2 := by
    compute_degree!
  have hdeg : 1 ≤ (X ^ 2 - 1 : Polynomial ℂ).natDegree := by
    omega
  have hno : ∀ z : ℂ,
      ¬((X ^ 2 - 1 : Polynomial ℂ).eval z = 0 ∧
        (X ^ 2 - 1 : Polynomial ℂ).derivative.eval z = 0) := by
    intro z ⟨hz, hdz⟩
    simp only [eval_sub, eval_pow, eval_X, eval_one, derivative_sub, derivative_pow,
      derivative_X, derivative_one, sub_zero, mul_one, eval_mul, eval_C] at hz hdz
    have hz0 : z = 0 := by
      simpa using (mul_eq_zero.mp hdz).resolve_left (by simp)
    rw [hz0] at hz
    norm_num at hz
  exact ⟨hdeg, hno, (roots_nodup_iff_no_common_zero_derivative hdeg).mpr hno⟩

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.roots_nodup_iff_no_common_zero_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms roots_nodup_iff_no_common_zero_derivative

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.roots_toFinset_card_eq_natDegree_iff_no_common_zero_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms roots_toFinset_card_eq_natDegree_iff_no_common_zero_derivative

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1
