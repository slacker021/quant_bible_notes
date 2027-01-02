import Mathlib

/-!
# Path-Connectedness of Euclidean Balls, Hemispheres, and Spheres

Formalization of the path-connectedness of open and closed Euclidean balls `B(a; r)` and
`B̄(a; r)` (for `r > 0`), the closed upper and lower hemispheres `S_+(a; r)` and `S_-(a; r)`
(for `m ≥ 2`, `r > 0`), and the Euclidean sphere `S(a; r)` (for `m ≥ 2`, `r > 0`) in
`EuclideanSpace ℝ (Fin m)`.
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2

section Balls

variable {m : ℕ}

/-- **Proposition 1 (Open Ball).** For any `a : EuclideanSpace ℝ (Fin m)` and `r > 0`,
the open Euclidean ball `Metric.ball a r` is path-connected. -/
theorem isPathConnected_ball (a : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (Metric.ball a r) := by
  exact (convex_ball a r).isPathConnected (Metric.nonempty_ball.mpr hr)

/-- **Proposition 1 (Closed Ball).** For any `a : EuclideanSpace ℝ (Fin m)` and `r > 0`,
the closed Euclidean ball `Metric.closedBall a r` is path-connected. -/
theorem isPathConnected_closedBall (a : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (Metric.closedBall a r) := by
  exact (convex_closedBall a r).isPathConnected (Metric.nonempty_closedBall.mpr hr.le)

/-- Every open Euclidean ball with `r > 0` is both open and path-connected (a domain). -/
theorem isOpen_and_isPathConnected_ball (a : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) :
    IsOpen (Metric.ball a r) ∧ IsPathConnected (Metric.ball a r) :=
  ⟨Metric.isOpen_ball, isPathConnected_ball a hr⟩

end Balls

section HemispheresAndSpheres

/-- The closed upper hemisphere `{x ∈ S(a; r) | a^(m-1) ≤ x^(m-1)}` in
`EuclideanSpace ℝ (Fin m)` (for `m ≥ 2`). -/
def upperHemisphere {m : ℕ} (hm : 2 ≤ m) (a : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {x ∈ Metric.sphere a r | a ⟨m - 1, by omega⟩ ≤ x ⟨m - 1, by omega⟩}

/-- The closed lower hemisphere `{x ∈ S(a; r) | x^(m-1) ≤ a^(m-1)}` in
`EuclideanSpace ℝ (Fin m)` (for `m ≥ 2`). -/
def lowerHemisphere {m : ℕ} (hm : 2 ≤ m) (a : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {x ∈ Metric.sphere a r | x ⟨m - 1, by omega⟩ ≤ a ⟨m - 1, by omega⟩}

/-- **Proposition 2 (Closed Upper Hemisphere).** For `m ≥ 2`, `a : EuclideanSpace ℝ (Fin m)`,
and `r > 0`, the closed upper hemisphere `upperHemisphere hm a r` is path-connected. -/
theorem isPathConnected_upperHemisphere {m : ℕ} (hm : 2 ≤ m)
    (a : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (upperHemisphere hm a r) := by
  let last : Fin m := ⟨m - 1, by omega⟩
  let eLast : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single last 1
  let p : EuclideanSpace ℝ (Fin m) := a + r • eLast
  have hp_norm : ‖p - a‖ = r := by
    simp [p, eLast, norm_smul, abs_of_pos hr]
  have hp_last : p last = a last + r := by
    simp [p, eLast]
  have hp_mem : p ∈ upperHemisphere hm a r := by
    refine ⟨?_, ?_⟩
    · simpa [Metric.mem_sphere, dist_eq_norm] using hp_norm
    · change a last ≤ p last
      linarith
  refine ⟨p, hp_mem, fun x hx => ?_⟩
  have hx_mem : x ∈ Metric.sphere a r := hx.1
  have hx_last : a last ≤ x last := hx.2
  have hx_norm : ‖x - a‖ = r := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hx_mem
  let L : ℝ → EuclideanSpace ℝ (Fin m) := fun t => (1 - t) • x + t • p
  have hL_sub : ∀ t : ℝ, L t - a = (1 - t) • (x - a) + t • (p - a) := by
    intro t
    change (1 - t) • x + t • p - a = (1 - t) • (x - a) + t • (p - a)
    module
  have hL_last : ∀ t : ℝ, (L t - a) last = (1 - t) * (x last - a last) + t * r := by
    intro t
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin m) => v last) (hL_sub t)
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h1 ⊢
    rw [h1, hp_last]
    ring
  have hL_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ‖L t - a‖ := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have : L 0 - a = x - a := by simp [L]
      rw [this, hx_norm]
      exact hr
    · have hcoord_pos : 0 < (L t - a) last := by
        rw [hL_last t]
        have h1 : 0 ≤ (1 - t) * (x last - a last) :=
          mul_nonneg (by linarith [ht.2]) (by linarith)
        have h2 : 0 < t * r := mul_pos ht_pos hr
        linarith
      have hle : |(L t - a) last| ≤ ‖L t - a‖ :=
        PiLp.norm_apply_le (L t - a) last
      exact lt_of_lt_of_le (by rwa [abs_of_pos hcoord_pos]) hle
  let Γ : ℝ → EuclideanSpace ℝ (Fin m) := fun t => a + (r / ‖L t - a‖) • (L t - a)
  have hΓ_cont : ContinuousOn Γ (Set.Icc 0 1) := by
    have hL_cont : Continuous L := by
      dsimp only [L]
      fun_prop
    have hsub_cont : Continuous (fun t => L t - a) := hL_cont.sub continuous_const
    have hnorm_cont : Continuous (fun t => ‖L t - a‖) := hsub_cont.norm
    have hdiv_cont : ContinuousOn (fun t => r / ‖L t - a‖) (Set.Icc 0 1) :=
      continuousOn_const.div hnorm_cont.continuousOn (fun t ht => (hL_pos t ht).ne')
    exact continuousOn_const.add (hdiv_cont.smul hsub_cont.continuousOn)
  have hΓ1 : Γ 1 = p := by
    have : L 1 = p := by simp [L]
    dsimp only [Γ]
    rw [this, hp_norm, div_self hr.ne', one_smul, add_sub_cancel]
  -- Build a joined path from p to x by reversing Γ
  have hΓ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, Γ t ∈ upperHemisphere hm a r := by
    intro t ht
    have hpos := hL_pos t ht
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_sphere, dist_eq_norm]
      dsimp only [Γ]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hpos.le),
        div_mul_cancel₀ r hpos.ne']
    · change a last ≤ (Γ t) last
      dsimp only [Γ]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hcoord_nn : 0 ≤ (L t - a) last := by
        rw [hL_last t]
        have h1 : 0 ≤ (1 - t) * (x last - a last) :=
          mul_nonneg (by linarith [ht.2]) (by linarith)
        have h2 : 0 ≤ t * r := mul_nonneg ht.1 hr.le
        linarith
      have hmul : 0 ≤ r / ‖L t - a‖ * (L t - a) last :=
        mul_nonneg (div_nonneg hr.le hpos.le) hcoord_nn
      linarith
  have hΓ0_x : Γ 0 = x := by
    have : L 0 = x := by simp [L]
    dsimp only [Γ]
    rw [this, hx_norm, div_self hr.ne', one_smul, add_sub_cancel]
  refine ⟨{
    toFun := fun t => Γ (1 - (t : ℝ))
    continuous_toFun := by
      have hsub : Continuous (fun t : unitInterval => (1 : ℝ) - (t : ℝ)) :=
        continuous_const.sub continuous_subtypeVal
      have hmaps : Set.MapsTo (fun t : unitInterval => (1 : ℝ) - (t : ℝ))
          Set.univ (Set.Icc 0 1) := by
        intro t _
        exact ⟨by linarith [t.property.2], by linarith [t.property.1]⟩
      exact hΓ_cont.comp_continuous hsub (fun t => hmaps (Set.mem_univ t))
    source' := by
      simp [hΓ1]
    target' := by
      simp [hΓ0_x]
  }, ?_⟩
  intro t
  exact hΓ_mem (1 - (t : ℝ)) ⟨by linarith [t.property.2], by linarith [t.property.1]⟩

/-- **Proposition 3 (Closed Lower Hemisphere).** For `m ≥ 2`, `a : EuclideanSpace ℝ (Fin m)`,
and `r > 0`, the closed lower hemisphere `lowerHemisphere hm a r` is path-connected,
as the image of the upper hemisphere under reflection across the hyperplane `x^(m-1) = a^(m-1)`. -/
theorem isPathConnected_lowerHemisphere {m : ℕ} (hm : 2 ≤ m)
    (a : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (lowerHemisphere hm a r) := by
  let last : Fin m := ⟨m - 1, by omega⟩
  let ρ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun x => x + (2 * (a last - x last)) • EuclideanSpace.single last 1
  have hρ_apply : ∀ x i, (ρ x) i = if i = last then 2 * a last - x i else x i := by
    intro x i
    by_cases hi : i = last
    · subst hi
      simp [ρ]
      ring
    · simp [ρ, hi]
  have hρ_cont : Continuous ρ := by
    have hxlast : Continuous (fun x : EuclideanSpace ℝ (Fin m) => x last) :=
      PiLp.continuous_apply 2 (fun _ => ℝ) last
    exact continuous_id.add
      ((continuous_const.mul (continuous_const.sub hxlast)).smul continuous_const)
  have hρ_dist : ∀ x, ‖ρ x - a‖ = ‖x - a‖ := by
    intro x
    have hsq : ‖ρ x - a‖ ^ 2 = ‖x - a‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖(ρ x) i - a i‖ ^ 2 = ‖x i - a i‖ ^ 2
      rw [hρ_apply]
      by_cases hi : i = last
      · subst hi
        simp only [↓reduceIte, Real.norm_eq_abs, sq_abs]
        ring
      · simp [hi]
    nlinarith [norm_nonneg (ρ x - a), norm_nonneg (x - a)]
  have hρ_invol : ∀ x, ρ (ρ x) = x := by
    intro x
    ext i
    rw [hρ_apply, hρ_apply]
    by_cases hi : i = last
    · subst hi
      simp
    · simp [hi]
  have himg : ρ '' upperHemisphere hm a r = lowerHemisphere hm a r := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_sphere, dist_eq_norm, hρ_dist]
        simpa [Metric.mem_sphere, dist_eq_norm] using hx.1
      · change (ρ x) last ≤ a last
        rw [hρ_apply]
        simp only [↓reduceIte]
        have hx_last : a last ≤ x last := hx.2
        linarith
    · intro hy
      refine ⟨ρ y, ?_, hρ_invol y⟩
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_sphere, dist_eq_norm, hρ_dist]
        simpa [Metric.mem_sphere, dist_eq_norm] using hy.1
      · change a last ≤ (ρ y) last
        rw [hρ_apply]
        simp only [↓reduceIte]
        have hy_last : y last ≤ a last := hy.2
        linarith
  rw [← himg]
  exact (isPathConnected_upperHemisphere hm a hr).image hρ_cont

/-- **Proposition 3 (Sphere).** For `m ≥ 2`, `a : EuclideanSpace ℝ (Fin m)`, and `r > 0`,
the Euclidean sphere `Metric.sphere a r` is path-connected. -/
theorem isPathConnected_sphere {m : ℕ} (hm : 2 ≤ m)
    (a : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (Metric.sphere a r) := by
  have hunion : Metric.sphere a r = upperHemisphere hm a r ∪ lowerHemisphere hm a r := by
    ext x
    constructor
    · intro hx
      rcases le_total (a ⟨m - 1, by omega⟩) (x ⟨m - 1, by omega⟩) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (hx | hx) <;> exact hx.1
  let first : Fin m := ⟨0, by omega⟩
  let q : EuclideanSpace ℝ (Fin m) := a + r • EuclideanSpace.single first 1
  have hq_sphere : q ∈ Metric.sphere a r := by
    rw [Metric.mem_sphere, dist_eq_norm]
    simp [q, norm_smul, abs_of_pos hr]
  have hfirst_ne_last : (⟨m - 1, by omega⟩ : Fin m) ≠ first := by
    intro h
    have := congrArg Fin.val h
    simp [first] at this
    omega
  have hq_last : q ⟨m - 1, by omega⟩ = a ⟨m - 1, by omega⟩ := by
    simp [q, hfirst_ne_last]
  have hq_inter : q ∈ upperHemisphere hm a r ∩ lowerHemisphere hm a r :=
    ⟨⟨hq_sphere, hq_last.ge⟩, ⟨hq_sphere, hq_last.le⟩⟩
  rw [hunion]
  exact (isPathConnected_upperHemisphere hm a hr).union
    (isPathConnected_lowerHemisphere hm a hr) ⟨q, hq_inter⟩

/-- Non-vacuity witness: the unit circle in `ℝ²` is path-connected. -/
theorem isPathConnected_unit_sphere_fin2 :
    IsPathConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  isPathConnected_sphere (by norm_num) 0 zero_lt_one

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.isPathConnected_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isPathConnected_ball

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.isPathConnected_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isPathConnected_closedBall

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.isPathConnected_upperHemisphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isPathConnected_upperHemisphere

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.isPathConnected_lowerHemisphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isPathConnected_lowerHemisphere

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.isPathConnected_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isPathConnected_sphere

end HemispheresAndSpheres

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2
