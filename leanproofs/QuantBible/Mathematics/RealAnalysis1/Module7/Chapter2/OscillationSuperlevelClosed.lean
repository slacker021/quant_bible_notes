import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Basic

/-!
# Volume: Mathematics / Real Analysis 1
# Chapter: Module 7 - Multivariate Functions, Limits, and Continuity / Chapter 2
# Target: Theorem: Closedness of the Pointwise Oscillation Superlevel Set
# Markdown Proof: [[Proof of the Closedness of the Pointwise Oscillation Superlevel Set]]
# Primary Source: Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976
# Signature Fidelity Note: Uses `ℝ≥0∞` (`edist`) for oscillation so the statement holds
  unconditionally for all `f : ℝᵐ → ℝⁿ` without requiring boundedness of `f`.
  For any real threshold `ε > 0`, the superlevel set `{x | ENNReal.ofReal ε ≤ ω(f; x)}`
  is closed in `ℝᵐ`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2

open Metric Set

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
The oscillation of a mapping `f : ℝᵐ → ℝⁿ` on a subset `A ⊆ ℝᵐ`, defined in `ℝ≥0∞` as
`sup_{y', y'' ∈ A} edist (f y') (f y'')`.
-/
noncomputable def setOscillation {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin m))) : ENNReal :=
  ⨆ (y' ∈ A) (y'' ∈ A), edist (f y') (f y'')

/--
The pointwise oscillation of a mapping `f : ℝᵐ → ℝⁿ` at `x ∈ ℝᵐ`, defined in `ℝ≥0∞` as
`inf_{r > 0} ω(f; B(x; r))`.
-/
noncomputable def pointOscillation {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) : ENNReal :=
  ⨅ (r : ℝ) (_ : 0 < r), setOscillation f (ball x r)

/--
Monotonicity of set oscillation with respect to set inclusion.
-/
lemma setOscillation_mono {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    {A B : Set (EuclideanSpace ℝ (Fin m))} (hAB : A ⊆ B) :
    setOscillation f A ≤ setOscillation f B := by
  refine iSup₂_le ?_
  intro y' hy'
  refine iSup₂_le ?_
  intro y'' hy''
  exact le_iSup₂_of_le y' (hAB hy') (le_iSup₂_of_le y'' (hAB hy'') le_rfl)

/--
For any `r > 0`, the pointwise oscillation at `x` is at most the oscillation on `B(x; r)`.
-/
lemma pointOscillation_le_setOscillation_ball {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) :
    pointOscillation f x ≤ setOscillation f (ball x r) :=
  iInf₂_le r hr

-- Zone 4: Primary Target Theorem
/--
For any mapping `f : ℝᵐ → ℝⁿ` and any `ε > 0`, the pointwise oscillation superlevel set
`E_ε = {x ∈ ℝᵐ | ε ≤ ω(f; x)}` is closed in `ℝᵐ`.
-/
theorem isClosed_oscillation_superlevel {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    {ε : ℝ} (_hε : 0 < ε) :
    IsClosed {x : EuclideanSpace ℝ (Fin m) | ENNReal.ofReal ε ≤ pointOscillation f x} := by
  rw [← isOpen_compl_iff]
  rw [Metric.isOpen_iff]
  intro a ha
  have ha_lt : pointOscillation f a < ENNReal.ofReal ε := by
    simpa [Set.mem_compl_iff, not_le] using ha
  rw [pointOscillation, iInf_lt_iff] at ha_lt
  obtain ⟨r, ha_lt⟩ := ha_lt
  rw [iInf_lt_iff] at ha_lt
  obtain ⟨hr, hball_lt⟩ := ha_lt
  refine ⟨r, hr, ?_⟩
  intro x hx
  have hdist : dist x a < r := mem_ball.mp hx
  set ρ : ℝ := (r - dist x a) / 2
  have hρ_pos : 0 < ρ := by
    dsimp only [ρ]
    linarith
  have hsub : ball x ρ ⊆ ball a r := by
    intro y hy
    rw [mem_ball] at hy ⊢
    have htri : dist y a ≤ dist y x + dist x a := dist_triangle y x a
    dsimp only [ρ] at hy
    linarith
  have hosc_lt : pointOscillation f x < ENNReal.ofReal ε :=
    calc
      pointOscillation f x ≤ setOscillation f (ball x ρ) :=
        pointOscillation_le_setOscillation_ball f x hρ_pos
      _ ≤ setOscillation f (ball a r) :=
        setOscillation_mono f hsub
      _ < ENNReal.ofReal ε := hball_lt
  simpa [Set.mem_compl_iff, not_le] using hosc_lt

-- Zone 5: Non-Vacuity Witness
/--
Non-vacuity witness in `ℝ¹`: the step function `f(x) = 0` for `x₀ ≤ 0` and `f(x) = 1` for `x₀ > 0`
has a closed superlevel set `E_{1/2}` that is both non-empty (`0 ∈ E_{1/2}`) and proper
(`1 ∉ E_{1/2}`).
-/
theorem exists_nontrivial_closed_oscillation_superlevel :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      IsClosed {x : EuclideanSpace ℝ (Fin 1) | ENNReal.ofReal (1 / 2 : ℝ) ≤ pointOscillation f x} ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈
        {x : EuclideanSpace ℝ (Fin 1) | ENNReal.ofReal (1 / 2 : ℝ) ≤ pointOscillation f x} ∧
      (WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)) : EuclideanSpace ℝ (Fin 1)) ∉
        {x : EuclideanSpace ℝ (Fin 1) | ENNReal.ofReal (1 / 2 : ℝ) ≤ pointOscillation f x} := by
  let one : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x => if x 0 ≤ 0 then 0 else one
  refine ⟨f, isClosed_oscillation_superlevel f (by norm_num), ?_, ?_⟩
  · change ENNReal.ofReal (1 / 2 : ℝ) ≤ pointOscillation f 0
    refine le_iInf fun r => le_iInf fun hr => ?_
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => r / 2)
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) r :=
      mem_ball_self hr
    have hy_mem : y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) r := by
      rw [mem_ball, dist_zero_right]
      calc
        ‖y‖ = √(∑ i : Fin 1, ‖y i‖ ^ 2) := EuclideanSpace.norm_eq y
        _ = √((r / 2) ^ 2) := by simp [y, abs_of_pos hr]
        _ = r / 2 := Real.sqrt_sq (le_of_lt (half_pos hr))
        _ < r := half_lt_self hr
    have h_edist : edist (f 0) (f y) = 1 := by
      have hf0 : f 0 = 0 := by simp [f]
      have hfy : f y = one := by
        simp [f, y, not_le.mpr (half_pos hr)]
      rw [hf0, hfy, edist_zero_left]
      have hnorm : ‖one‖ = 1 := by
        calc
          ‖one‖ = √(∑ i : Fin 1, ‖one i‖ ^ 2) := EuclideanSpace.norm_eq one
          _ = √(1 ^ 2) := by simp [one]
          _ = 1 := by norm_num
      rw [← ENNReal.coe_one]
      exact congrArg (fun x : NNReal => (x : ENNReal)) (by ext; exact hnorm)
    have h_le : edist (f 0) (f y) ≤ setOscillation f (ball 0 r) :=
      le_iSup₂_of_le 0 h0_mem (le_iSup₂_of_le y hy_mem le_rfl)
    calc
      ENNReal.ofReal (1 / 2 : ℝ) ≤ 1 := by
        rw [show (1 : ENNReal) = ENNReal.ofReal 1 by simp]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      _ = edist (f 0) (f y) := h_edist.symm
      _ ≤ setOscillation f (ball 0 r) := h_le
  · change ¬ (ENNReal.ofReal (1 / 2 : ℝ) ≤ pointOscillation f one)
    have hball_zero : setOscillation f (ball one (1 / 2 : ℝ)) = 0 := by
      refine le_antisymm ?_ zero_le
      refine iSup₂_le ?_
      intro y' hy'
      refine iSup₂_le ?_
      intro y'' hy''
      have hpos : ∀ z ∈ ball one (1 / 2 : ℝ), ¬ (z 0 ≤ 0) := by
        intro z hz hle
        rw [mem_ball] at hz
        have hcoord : |z 0 - one 0| ≤ dist z one := by
          simpa [dist_eq_norm, Real.norm_eq_abs] using
            (PiLp.norm_apply_le (p := 2) (z - one) 0)
        have : |z 0 - 1| < 1 / 2 := lt_of_le_of_lt (by simpa [one] using hcoord) hz
        rw [abs_lt] at this
        linarith
      simp [f, hpos y' hy', hpos y'' hy'']
    have hpt : pointOscillation f one = 0 :=
      le_antisymm
        ((pointOscillation_le_setOscillation_ball f one (by norm_num)).trans hball_zero.le)
        zero_le
    rw [hpt, not_le]
    exact ENNReal.ofReal_pos.mpr (by norm_num)

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2
