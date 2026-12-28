-- Zone 1: Targeted Imports
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 6 - Inner Product Spaces
# Chapter: Chapter 2
# Target: Failure of Riesz Representation in Infinite-Dimensional Spaces
# Markdown Proof: [[Proof of Failure of Riesz Representation in Infinite-Dimensional Spaces]]
# Primary Source: Standard counterexample (e.g., Lax / Stein-Shakarchi / Axler)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  `Interval` is `Set.Icc (-1 : ℝ) 1`, `CInterval` is `C(Interval, ℝ)`,
  `L2Inner f g` is the interval integral `∫ x in (-1 : ℝ)..1, f(x)g(x) dx`
  evaluated via the continuous projection `Set.projIcc (-1) 1 _`, and
  `evalZero f` is the point-evaluation functional `f(0)`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2

open Set Filter Topology

/-- The compact interval `[-1, 1] ⊆ ℝ`. -/
abbrev UnitSymmInterval : Set ℝ := Set.Icc (-1 : ℝ) 1

/-- The real vector space `C([-1, 1], ℝ)` of continuous real-valued functions on `[-1, 1]`. -/
abbrev CUnitSymmInterval : Type := C(UnitSymmInterval, ℝ)

/-- Continuous projection of `ℝ` onto `[-1, 1]`, equal to the identity on `[-1, 1]`. -/
private noncomputable def projUnitSymm (x : ℝ) : UnitSymmInterval :=
  Set.projIcc (-1 : ℝ) 1 (by norm_num) x

private lemma continuous_projUnitSymm : Continuous projUnitSymm :=
  continuous_projIcc (h := by norm_num)

private lemma projUnitSymm_of_mem {x : ℝ} (hx : x ∈ UnitSymmInterval) :
    projUnitSymm x = ⟨x, hx⟩ :=
  Set.projIcc_of_mem (by norm_num) hx

/-- The `L²`-type inner product on `C([-1, 1], ℝ)`:
`⟨f, g⟩ = ∫_{-1}^1 f(x) g(x) dx`. -/
noncomputable def l2Inner (f g : CUnitSymmInterval) : ℝ :=
  ∫ x in (-1 : ℝ)..1, f (projUnitSymm x) * g (projUnitSymm x)

/-- The point-evaluation linear functional `φ(f) = f(0)` on `C([-1, 1], ℝ)`. -/
def evalZero : CUnitSymmInterval →ₗ[ℝ] ℝ where
  toFun f := f ⟨0, by norm_num⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Constant function `f₀(x) = 1` on `[-1, 1]`. -/
def constOneFun : CUnitSymmInterval :=
  ContinuousMap.const _ 1

/-- Quadratic function `g₀(x) = x²` on `[-1, 1]`. -/
def sqFun : CUnitSymmInterval :=
  ⟨fun x => (x : ℝ) ^ 2, continuous_subtypeVal.pow 2⟩

/-- Explicit non-vacuity witness: `φ(1) = 1 ≠ 2/3 = ⟨1, x²⟩`. -/
theorem evalZero_ne_l2Inner_sq_witness :
    evalZero constOneFun = 1 ∧
    l2Inner constOneFun sqFun = 2 / 3 ∧
    evalZero constOneFun ≠ l2Inner constOneFun sqFun := by
  have h_eval : evalZero constOneFun = 1 := rfl
  have h_inner : l2Inner constOneFun sqFun = 2 / 3 := by
    unfold l2Inner
    have h_eq :
        ∫ x in (-1 : ℝ)..1, constOneFun (projUnitSymm x) * sqFun (projUnitSymm x) =
          ∫ x in (-1 : ℝ)..1, x ^ 2 := by
      refine intervalIntegral.integral_congr ?_
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      simp [constOneFun, sqFun, projUnitSymm_of_mem hx]
    rw [h_eq, integral_pow]
    norm_num
  refine ⟨h_eval, h_inner, ?_⟩
  rw [h_eval, h_inner]
  norm_num

/-- Main theorem: There is no `g ∈ C([-1, 1], ℝ)` such that `f(0) = ∫_{-1}^1 f(x) g(x) dx`
for every `f ∈ C([-1, 1], ℝ)`. -/
theorem failure_of_riesz_in_infinite_dim :
    ¬ ∃ g : CUnitSymmInterval, ∀ f : CUnitSymmInterval, evalZero f = l2Inner f g := by
  rintro ⟨g, hg⟩
  -- Step 1: g(x₀) = 0 for every x₀ ∈ [-1, 1] with x₀ ≠ 0.
  have h_zero_ne : ∀ x₀ : UnitSymmInterval, (x₀ : ℝ) ≠ 0 → g x₀ = 0 := by
    intro x₀ hx₀
    by_contra hgx₀
    let s : ℝ := if 0 < g x₀ then 1 else -1
    have hs_pos : 0 < s * g x₀ := by
      dsimp only [s]
      split_ifs with hpos
      · linarith
      · have hneg : g x₀ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hgx₀
        linarith
    have h_cont_sg : Continuous (fun x : ℝ => s * g (projUnitSymm x)) :=
      continuous_const.mul (g.continuous.comp continuous_projUnitSymm)
    have h_mem_nhds : ∀ᶠ x in 𝓝 (x₀ : ℝ), 0 < s * g (projUnitSymm x) := by
      have h0 : 0 < s * g (projUnitSymm (x₀ : ℝ)) := by
        simpa [projUnitSymm_of_mem x₀.property] using hs_pos
      exact (isOpen_lt continuous_const h_cont_sg).mem_nhds h0
    rcases Metric.eventually_nhds_iff.mp h_mem_nhds with ⟨δ₀, hδ₀_pos, hδ₀⟩
    let δ : ℝ := min δ₀ |(x₀ : ℝ)|
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (abs_pos.mpr hx₀)
    -- Construct the tent function f(x) = max(0, 1 - |x - x₀| / δ).
    let f : CUnitSymmInterval :=
      ⟨fun x => max 0 (1 - |(x : ℝ) - (x₀ : ℝ)| / δ),
        continuous_const.max
          (continuous_const.sub (((continuous_subtypeVal.sub continuous_const).abs).div_const δ))⟩
    have hf_nonneg : ∀ x : UnitSymmInterval, 0 ≤ f x := fun _ => le_max_left _ _
    have hf_zero : evalZero f = 0 := by
      change max 0 (1 - |(0 : ℝ) - (x₀ : ℝ)| / δ) = 0
      rw [zero_sub, abs_neg]
      have h_le : δ ≤ |(x₀ : ℝ)| := min_le_right _ _
      have h_ge_one : 1 ≤ |(x₀ : ℝ)| / δ := (one_le_div hδ_pos).mpr h_le
      exact max_eq_left (by linarith)
    -- Consider h(x) = s * f(x) * g(x).
    let h : ℝ → ℝ := fun x => s * (f (projUnitSymm x) * g (projUnitSymm x))
    have hh_cont : Continuous h :=
      continuous_const.mul ((f.continuous.comp continuous_projUnitSymm).mul
        (g.continuous.comp continuous_projUnitSymm))
    have hh_nonneg : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ h x := by
      intro x _
      by_cases hdist : |(x : ℝ) - (x₀ : ℝ)| < δ
      · have hdist₀ : dist x (x₀ : ℝ) < δ₀ := by
          rw [Real.dist_eq]
          exact lt_of_lt_of_le hdist (min_le_left _ _)
        have hsg : 0 < s * g (projUnitSymm x) := hδ₀ hdist₀
        have h_eq : h x = f (projUnitSymm x) * (s * g (projUnitSymm x)) := by
          dsimp only [h]; ring
        rw [h_eq]
        exact mul_nonneg (hf_nonneg _) hsg.le
      · have h_le : δ ≤ |(x : ℝ) - (x₀ : ℝ)| := le_of_not_gt hdist
        have hf_eq : f (projUnitSymm x) = 0 := by
          change max 0 (1 - |(projUnitSymm x : ℝ) - (x₀ : ℝ)| / δ) = 0
          rw [projUnitSymm_of_mem ‹x ∈ Set.Icc (-1 : ℝ) 1›]
          have h_ge_one : 1 ≤ |x - (x₀ : ℝ)| / δ := (one_le_div hδ_pos).mpr h_le
          exact max_eq_left (by linarith)
        simp [h, hf_eq]
    have hh_pos_x₀ : 0 < h (x₀ : ℝ) := by
      have hf_x₀ : f (projUnitSymm (x₀ : ℝ)) = 1 := by
        rw [projUnitSymm_of_mem x₀.property]
        simp [f]
      dsimp only [h]
      rw [hf_x₀, one_mul, projUnitSymm_of_mem x₀.property]
      exact hs_pos
    have h_int_pos : 0 < ∫ x in (-1 : ℝ)..1, h x := by
      have h_int_pos' : 0 < ∫ x in (-1 : ℝ)..1, h x :=
        intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
          hh_cont.continuousOn
          (fun x hx => hh_nonneg x (Set.Ioc_subset_Icc_self hx))
          ⟨(x₀ : ℝ), x₀.property, hh_pos_x₀⟩
      exact h_int_pos'
    have h_int_zero : ∫ x in (-1 : ℝ)..1, h x = 0 := by
      calc
        ∫ x in (-1 : ℝ)..1, h x
            = s * ∫ x in (-1 : ℝ)..1, f (projUnitSymm x) * g (projUnitSymm x) := by
                exact intervalIntegral.integral_const_mul s _
        _ = s * l2Inner f g := rfl
        _ = s * evalZero f := by rw [← hg f]
        _ = s * 0 := by rw [hf_zero]
        _ = 0 := mul_zero s
    linarith
  -- Step 2: By continuity at 0, g(0) = 0.
  have h_zero_at_zero : g ⟨0, by norm_num⟩ = 0 := by
    by_contra h_ne
    have h_pos : 0 < |g ⟨0, by norm_num⟩| := abs_pos.mpr h_ne
    have h_cont_g : Continuous (fun x : ℝ => g (projUnitSymm x)) :=
      g.continuous.comp continuous_projUnitSymm
    have h_nhds := Metric.eventually_nhds_iff.mp
      (isOpen_lt ((h_cont_g.sub continuous_const).abs) continuous_const |>.mem_nhds
        (show |g (projUnitSymm 0) - g ⟨0, by norm_num⟩| < |g ⟨0, by norm_num⟩| by
          rw [projUnitSymm_of_mem (by norm_num : (0 : ℝ) ∈ UnitSymmInterval)]
          simpa using h_pos))
    rcases h_nhds with ⟨η, hη_pos, hη⟩
    let x : ℝ := min (η / 2) (1 / 2)
    have hx_pos : 0 < x := lt_min (by linarith) (by norm_num)
    have hx_mem : x ∈ UnitSymmInterval := ⟨by linarith, le_trans (min_le_right _ _) (by norm_num)⟩
    have hx_dist : dist x 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h_lt : |g (projUnitSymm x) - g ⟨0, by norm_num⟩| < |g ⟨0, by norm_num⟩| := hη hx_dist
    rw [projUnitSymm_of_mem hx_mem] at h_lt
    have hgx : g ⟨x, hx_mem⟩ = 0 := h_zero_ne ⟨x, hx_mem⟩ (ne_of_gt hx_pos)
    rw [hgx, zero_sub, abs_neg] at h_lt
    exact lt_irrefl _ h_lt
  -- Step 3: g is identically 0 on [-1, 1], contradicting φ(1) = 1.
  have hg_all_zero : ∀ x : UnitSymmInterval, g x = 0 := by
    intro x
    by_cases hx : (x : ℝ) = 0
    · have : x = ⟨0, by norm_num⟩ := Subtype.ext hx
      rw [this]
      exact h_zero_at_zero
    · exact h_zero_ne x hx
  have h_contra := hg constOneFun
  have h_lhs : evalZero constOneFun = 1 := rfl
  have h_rhs : l2Inner constOneFun g = 0 := by
    unfold l2Inner
    simp [constOneFun, hg_all_zero]
  rw [h_lhs, h_rhs] at h_contra
  norm_num at h_contra

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2
