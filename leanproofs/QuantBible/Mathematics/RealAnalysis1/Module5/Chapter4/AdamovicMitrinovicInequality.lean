import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of the Adamović–Mitrinović Trigonometric Inequality

Formalization of `[[Proof of the Adamović-Mitrinović Trigonometric Inequality]]`.

For all $x \in (-\pi/2, \pi/2)$ with $x \neq 0$,
$$\cos x < \left(\frac{\sin x}{x}\right)^3.$$

## Proof Overview
By evenness, it suffices to prove the inequality on $(0, \pi/2)$.
Define $\psi(x) = \sin x \cdot (\cos x)^{-1/3} - x$ on $[0, \pi/2)$.
Its derivative is
$$\psi'(x) = \frac{1 + 2\cos^2 x - 3(\cos x)^{4/3}}{3(\cos x)^{4/3}}
           = \frac{(t - 1)^2 (2t + 1)}{3 t^2} > 0,$$
where $t = (\cos x)^{2/3} \in (0, 1)$. Thus $\psi$ is strictly increasing on $[0, \pi/2)$
with $\psi(0) = 0$, so $\sin x \cdot (\cos x)^{-1/3} > x$, which rearranges to
$\cos x < (\sin x / x)^3$.
-/

namespace RealAnalysis1.Module5.Chapter4

-- Zone 1: Auxiliary function ψ(x) = sin x * (cos x)^(-1/3) - x
private noncomputable def psi (x : ℝ) : ℝ :=
  Real.sin x * (Real.cos x) ^ (-(1 / 3 : ℝ)) - x

-- Zone 2: Algebraic factorization identity
private lemma cubic_factor (t : ℝ) :
    2 * t ^ 3 - 3 * t ^ 2 + 1 = (t - 1) ^ 2 * (2 * t + 1) := by
  ring

-- Zone 3: Derivative of ψ on (0, π/2)
private lemma hasDerivAt_psi {x : ℝ} (hcos : 0 < Real.cos x) :
    HasDerivAt psi
      (Real.cos x * (Real.cos x) ^ (-(1 / 3 : ℝ))
        + Real.sin x * (-(1 / 3 : ℝ) * (Real.cos x) ^ (-(1 / 3 : ℝ) - 1) * (-Real.sin x))
        - 1) x := by
  unfold psi
  have h1 : HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin x
  have h2 : HasDerivAt (fun y => (Real.cos y) ^ (-(1 / 3 : ℝ)))
      (-(1 / 3 : ℝ) * (Real.cos x) ^ (-(1 / 3 : ℝ) - 1) * (-Real.sin x)) x := by
    have hcos_d : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x
    have hrpow : HasDerivAt (fun z : ℝ => z ^ (-(1 / 3 : ℝ)))
        (-(1 / 3 : ℝ) * (Real.cos x) ^ (-(1 / 3 : ℝ) - 1)) (Real.cos x) :=
      Real.hasDerivAt_rpow_const (Or.inl hcos.ne')
    exact hrpow.comp x hcos_d
  have h3 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  exact (h1.mul h2).sub h3

-- Zone 4: Positivity of ψ' on (0, π/2)
private lemma deriv_psi_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < deriv psi x := by
  have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have hcos_lt : Real.cos x < 1 := by
    have h := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
      ⟨hx.1.le, by linarith [hx.2, Real.pi_pos]⟩ hx.1
    simpa [Real.cos_zero] using h
  have hd := hasDerivAt_psi hcos
  rw [hd.deriv]
  set c : ℝ := Real.cos x
  set t : ℝ := c ^ (2 / 3 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hcos _
  have ht_lt : t < 1 := Real.rpow_lt_one hcos.le hcos_lt (by norm_num)
  have h1 : c * c ^ (-(1 / 3 : ℝ)) = t := by
    have : c = c ^ (1 : ℝ) := (Real.rpow_one c).symm
    conv_lhs => arg 1; rw [this]
    rw [← Real.rpow_add hcos]
    norm_num [t]
  have h2 : c ^ (-(1 / 3 : ℝ) - 1) = c ^ (-(4 / 3 : ℝ)) := by norm_num
  have hsin_sq : Real.sin x ^ 2 = 1 - c ^ 2 := by
    have := Real.sin_sq_add_cos_sq x
    linarith
  have hc_pow_pos : 0 < c ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hcos _
  have h_eq :
      c * c ^ (-(1 / 3 : ℝ))
        + Real.sin x * (-(1 / 3 : ℝ) * c ^ (-(1 / 3 : ℝ) - 1) * (-Real.sin x)) - 1
      = (2 * t ^ 3 - 3 * t ^ 2 + 1) / (3 * c ^ (4 / 3 : ℝ)) := by
    rw [h1, h2]
    have hinv : c ^ (-(4 / 3 : ℝ)) = (c ^ (4 / 3 : ℝ))⁻¹ := Real.rpow_neg hcos.le _
    rw [hinv]
    have ht3 : t ^ 3 = c ^ 2 := by
      dsimp [t]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hcos.le]
      norm_num
    have ht2 : t ^ 2 = c ^ (4 / 3 : ℝ) := by
      dsimp [t]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hcos.le]
      norm_num
    have ht_mul : t * c ^ (4 / 3 : ℝ) = c ^ 2 := by
      dsimp [t]
      rw [← Real.rpow_add hcos]
      norm_num
    have hne : (3 * c ^ (4 / 3 : ℝ)) ≠ 0 := by positivity
    rw [eq_div_iff hne]
    calc
      (t + Real.sin x * (-(1 / 3 : ℝ) * (c ^ (4 / 3 : ℝ))⁻¹ * (-Real.sin x)) - 1)
          * (3 * c ^ (4 / 3 : ℝ))
        = 3 * (t * c ^ (4 / 3 : ℝ)) + Real.sin x ^ 2 * (c ^ (4 / 3 : ℝ))⁻¹ * c ^ (4 / 3 : ℝ)
            - 3 * c ^ (4 / 3 : ℝ) := by ring
      _ = 3 * c ^ 2 + Real.sin x ^ 2 - 3 * c ^ (4 / 3 : ℝ) := by
            rw [ht_mul, mul_assoc, inv_mul_cancel₀ hc_pow_pos.ne', mul_one]
      _ = 3 * c ^ 2 + (1 - c ^ 2) - 3 * c ^ (4 / 3 : ℝ) := by rw [hsin_sq]
      _ = 2 * c ^ 2 - 3 * c ^ (4 / 3 : ℝ) + 1 := by ring
      _ = 2 * t ^ 3 - 3 * t ^ 2 + 1 := by rw [ht3, ht2]
  rw [h_eq, cubic_factor]
  have hnum : 0 < (t - 1) ^ 2 * (2 * t + 1) := by
    have hsq : 0 < (t - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ht_lt.ne)
    have hlin : 0 < 2 * t + 1 := by linarith
    exact mul_pos hsq hlin
  positivity

-- Zone 5: Strict monotonicity of ψ on [0, π/2) and positive-domain inequality
private lemma adamovic_mitrinovic_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.cos x < (Real.sin x / x) ^ 3 := by
  have hcont : ContinuousOn psi (Set.Ico 0 (Real.pi / 2)) := by
    intro y hy
    have hcos_y : 0 < Real.cos y :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩
    exact (hasDerivAt_psi hcos_y).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn psi (Set.Ico 0 (Real.pi / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Ico 0 (Real.pi / 2)) hcont (fun y hy => by
      rw [interior_Ico] at hy
      exact deriv_psi_pos hy)
  have hpsi0 : psi 0 = 0 := by simp [psi]
  have hpsi_pos : 0 < psi x := by
    rw [← hpsi0]
    exact hmono (Set.left_mem_Ico.mpr (by linarith [Real.pi_pos]))
      ⟨hx.1.le, hx.2⟩ hx.1
  have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have h1 : x < Real.sin x * (Real.cos x) ^ (-(1 / 3 : ℝ)) := by
    unfold psi at hpsi_pos
    linarith
  have hpow_pos : 0 < (Real.cos x) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hcos _
  have h2 : x * (Real.cos x) ^ (1 / 3 : ℝ) < Real.sin x := by
    have := mul_lt_mul_of_pos_right h1 hpow_pos
    calc
      x * (Real.cos x) ^ (1 / 3 : ℝ)
        < Real.sin x * (Real.cos x) ^ (-(1 / 3 : ℝ)) * (Real.cos x) ^ (1 / 3 : ℝ) := this
      _ = Real.sin x * ((Real.cos x) ^ (-(1 / 3 : ℝ)) * (Real.cos x) ^ (1 / 3 : ℝ)) := by ring
      _ = Real.sin x * (Real.cos x) ^ (-(1 / 3 : ℝ) + 1 / 3) := by rw [← Real.rpow_add hcos]
      _ = Real.sin x := by norm_num
  have h3 : (Real.cos x) ^ (1 / 3 : ℝ) < Real.sin x / x := by
    exact (lt_div_iff₀ hx.1).mpr (by linarith)
  have h4 : ((Real.cos x) ^ (1 / 3 : ℝ)) ^ 3 < (Real.sin x / x) ^ 3 := by
    exact pow_lt_pow_left₀ h3 hpow_pos.le (by norm_num)
  have h5 : ((Real.cos x) ^ (1 / 3 : ℝ)) ^ 3 = Real.cos x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcos.le]
    norm_num
  linarith

-- Zone 6: Main Theorem (symmetric on (-π/2, π/2) \ {0})
/-- **Adamović–Mitrinović Trigonometric Inequality**:
For all $x \in (-\pi/2, \pi/2)$ with $x \neq 0$, $\cos x < (\sin x / x)^3$. -/
theorem adamovic_mitrinovic_inequality :
    ∀ x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), x ≠ 0 →
      Real.cos x < (Real.sin x / x) ^ 3 := by
  intro x hx hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have h := adamovic_mitrinovic_pos (x := -x) ⟨by linarith, by linarith [hx.1]⟩
    simpa [Real.cos_neg, Real.sin_neg, neg_div_neg_eq] using h
  · exact adamovic_mitrinovic_pos ⟨hpos, hx.2⟩

-- Zone 7: Non-vacuity witness
/-- Non-vacuity witness: the inequality holds at $x = \pi/4 \in (-\pi/2, \pi/2) \setminus \{0\}$. -/
theorem adamovic_mitrinovic_witness :
    Real.cos (Real.pi / 4) < (Real.sin (Real.pi / 4) / (Real.pi / 4)) ^ 3 :=
  adamovic_mitrinovic_inequality (Real.pi / 4)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    (by positivity)

end RealAnalysis1.Module5.Chapter4
