import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Proof of Failure of Orthogonal Direct-Sum Decomposition in Infinite Dimensions

Formalizes:
`src/Mathematics/Linear Analysis 1/Module 6 - Inner Product Spaces/Proofs and Derivations/
Chapter 3/Proof of Failure of Orthogonal Direct-Sum Decomposition in Infinite Dimensions.md`

Let `V := C([-1, 1], ℝ)` equipped with the `L²`-type inner product
`⟨f, g⟩ := ∫ x in (-1 : ℝ)..1, f x * g x`, and let `U := {f ∈ V : f 0 = 0}`.
We prove:
- Non-vacuity witness: `0 ∈ U`, `f₀(x) = x ∈ U`, `h₀(x) = 1 ∈ V \ U`, so `{0} ⊂neq U ⊂neq V`.
- `U` is a proper subspace of `V`.
- Part (a): `U⊥ = {0}`.
- Part (b):
  1. `U ⊔ U⊥ ≠ ⊤` (failure of orthogonal direct-sum decomposition `V = U ⊕ U⊥`),
  2. `(U⊥)⊥ ≠ U` (failure of double orthogonal complement recovery `(U⊥)⊥ = U`),
  3. `U⊥ = ⊥ ∧ U ≠ ⊤` (failure of the full-space criterion).
-/

namespace QuantBible.LinearAnalysis1.Module6.Chapter3.FailureOfDirectSumInInfiniteDim

open MeasureTheory Set

/-- The compact interval `[-1, 1] ⊆ ℝ`. -/
abbrev I : Set ℝ := Set.Icc (-1 : ℝ) 1

/-- The real vector space `V := C([-1, 1], ℝ)`. -/
abbrev V : Type := C(I, ℝ)

/-- Proof that `-1 ≤ 1`. -/
theorem neg_one_le_one_real : (-1 : ℝ) ≤ 1 := by norm_num

/-- Proof that `0 ∈ [-1, 1]`. -/
theorem zero_mem_I : (0 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩

/-- Extend a function `f : C([-1, 1], ℝ)` continuously to `ℝ` via projection onto `[-1, 1]`. -/
noncomputable def extFun (f : V) (x : ℝ) : ℝ := f (Set.projIcc (-1 : ℝ) 1 neg_one_le_one_real x)

@[simp]
lemma extFun_of_mem (f : V) {x : ℝ} (hx : x ∈ I) : extFun f x = f ⟨x, hx⟩ := by
  unfold extFun
  simp [Set.projIcc_of_mem neg_one_le_one_real hx]

lemma continuous_extFun (f : V) : Continuous (extFun f) :=
  f.continuous.comp continuous_projIcc

/-- The `L²`-type inner product `⟨f, g⟩ := ∫_{-1}^1 f(x) g(x) dx` on `C([-1, 1], ℝ)`. -/
noncomputable def l2Inner (f g : V) : ℝ :=
  ∫ x in (-1 : ℝ)..1, extFun f x * extFun g x

lemma l2Inner_comm (f g : V) : l2Inner f g = l2Inner g f := by
  unfold l2Inner
  congr 1; ext x; ring

lemma l2Inner_zero_right (f : V) : l2Inner f 0 = 0 := by
  unfold l2Inner
  simp [extFun]

lemma l2Inner_zero_left (g : V) : l2Inner 0 g = 0 := by
  unfold l2Inner
  simp [extFun]

/-- The subspace `U := {f ∈ V : f(0) = 0}`. -/
def U : Submodule ℝ V where
  carrier := {f : V | f ⟨0, zero_mem_I⟩ = 0}
  zero_mem' := rfl
  add_mem' {f g} hf hg := by
    change f ⟨0, zero_mem_I⟩ + g ⟨0, zero_mem_I⟩ = 0
    rw [hf, hg, add_zero]
  smul_mem' c {f} hf := by
    change c * f ⟨0, zero_mem_I⟩ = 0
    rw [hf, mul_zero]

/-- Orthogonal complement of a submodule `W ≤ V` with respect to `l2Inner`. -/
def orthComp (W : Submodule ℝ V) : Submodule ℝ V where
  carrier := {g : V | ∀ f ∈ W, l2Inner f g = 0}
  zero_mem' f _ := l2Inner_zero_right f
  add_mem' {g₁ g₂} hg₁ hg₂ f hf := by
    unfold l2Inner
    have h₁ : Continuous (fun x => extFun f x * extFun g₁ x) :=
      (continuous_extFun f).mul (continuous_extFun g₁)
    have h₂ : Continuous (fun x => extFun f x * extFun g₂ x) :=
      (continuous_extFun f).mul (continuous_extFun g₂)
    have hadd : (fun x => extFun f x * extFun (g₁ + g₂) x) =
        (fun x => extFun f x * extFun g₁ x + extFun f x * extFun g₂ x) := by
      ext x; simp [extFun]; ring
    rw [hadd, intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
    have e₁ : (∫ x in (-1 : ℝ)..1, extFun f x * extFun g₁ x) = 0 := hg₁ f hf
    have e₂ : (∫ x in (-1 : ℝ)..1, extFun f x * extFun g₂ x) = 0 := hg₂ f hf
    rw [e₁, e₂, add_zero]
  smul_mem' c {g} hg f hf := by
    unfold l2Inner
    have hsmul : (fun x => extFun f x * extFun (c • g) x) =
        (fun x => c * (extFun f x * extFun g x)) := by
      ext x; simp [extFun]; ring
    rw [hsmul, intervalIntegral.integral_const_mul]
    have e : (∫ x in (-1 : ℝ)..1, extFun f x * extFun g x) = 0 := hg f hf
    rw [e, mul_zero]

/-- Witness function `f₀(x) := x` in `U`. -/
def f₀ : V := ⟨fun x => x.val, continuous_subtypeVal⟩

/-- Witness function `h₀(x) := 1` in `V \ U`. -/
def h₀ : V := ⟨fun _ => 1, continuous_const⟩

lemma f₀_mem_U : f₀ ∈ U := by
  change f₀ ⟨0, zero_mem_I⟩ = 0
  rfl

lemma f₀_ne_zero : f₀ ≠ 0 := by
  intro h
  have := congrArg (fun f : V => f ⟨1, ⟨by norm_num, by norm_num⟩⟩) h
  norm_num [f₀] at this

lemma h₀_not_mem_U : h₀ ∉ U := by
  intro h
  change h₀ ⟨0, zero_mem_I⟩ = 0 at h
  norm_num [h₀] at h

/-- Non-vacuity witness: `{0} ⊂neq U ⊂neq V`. -/
theorem non_vacuity_witness :
    (0 : V) ∈ U ∧ f₀ ∈ U ∧ f₀ ≠ 0 ∧ h₀ ∉ U ∧ U ≠ ⊥ ∧ U ≠ ⊤ := by
  refine ⟨U.zero_mem, f₀_mem_U, f₀_ne_zero, h₀_not_mem_U, ?_, ?_⟩
  · intro h
    have hmem : f₀ ∈ (⊥ : Submodule ℝ V) := h ▸ f₀_mem_U
    exact f₀_ne_zero hmem
  · intro h
    have : h₀ ∈ U := by rw [h]; trivial
    exact h₀_not_mem_U this

/-- The continuous tent function centered at `x₀` with half-width `δ > 0`. -/
noncomputable def tentFun (x₀ δ : ℝ) : V :=
  ⟨fun x => max 0 (1 - |x.val - x₀| / δ), by
    exact continuous_const.max
      (continuous_const.sub ((continuous_subtypeVal.sub continuous_const).abs.div_const δ))⟩

lemma tentFun_nonneg (x₀ δ : ℝ) (x : I) : 0 ≤ tentFun x₀ δ x :=
  le_max_left _ _

lemma tentFun_apply_self {x₀ : ℝ} (hx₀ : x₀ ∈ I) (δ : ℝ) :
    tentFun x₀ δ ⟨x₀, hx₀⟩ = 1 := by
  change max 0 (1 - |x₀ - x₀| / δ) = 1
  simp

lemma tentFun_eq_zero_of_ge {x₀ δ : ℝ} (hδ : 0 < δ) {x : I} (hx : δ ≤ |x.val - x₀|) :
    tentFun x₀ δ x = 0 := by
  change max 0 (1 - |x.val - x₀| / δ) = 0
  have h1 : 1 ≤ |x.val - x₀| / δ := (le_div_iff₀ hδ).mpr (by linarith)
  exact max_eq_left (by linarith)

lemma tentFun_pos_of_lt {x₀ δ : ℝ} (hδ : 0 < δ) {x : I} (hx : |x.val - x₀| < δ) :
    0 < tentFun x₀ δ x := by
  change 0 < max 0 (1 - |x.val - x₀| / δ)
  have h1 : |x.val - x₀| / δ < 1 := (div_lt_one hδ).mpr hx
  exact lt_max_of_lt_right (by linarith)

lemma tentFun_mem_U {x₀ δ : ℝ} (hδ : 0 < δ) (hδx : δ ≤ |x₀|) :
    tentFun x₀ δ ∈ U := by
  change tentFun x₀ δ ⟨0, zero_mem_I⟩ = 0
  exact tentFun_eq_zero_of_ge hδ (by simpa using hδx)

/-- Part (a): `U⊥ = {0}`. -/
theorem orthComp_U_eq_bot : orthComp U = ⊥ := by
  ext g
  simp only [Submodule.mem_bot]
  constructor
  · intro hg
    -- Step 1: g(x₀) = 0 for every x₀ ∈ [-1, 1] \ {0}.
    have h_ne_zero : ∀ x₀ : I, x₀.val ≠ 0 → g x₀ = 0 := by
      intro x₀ hx₀
      by_contra hgx₀
      have hpos : 0 < |g x₀| := abs_pos.mpr hgx₀
      -- Sign s ∈ {1, -1} so that s * g(x₀) = |g(x₀)| > 0.
      let s : ℝ := if 0 < g x₀ then 1 else -1
      have hsg₀ : 0 < s * g x₀ := by
        by_cases h : 0 < g x₀
        · simp [s, h]
        · have hneg : g x₀ < 0 := lt_of_le_of_ne (le_of_not_gt h) hgx₀
          simp [s, h]; linarith
      -- Continuity of x ↦ s * extFun g x at x₀.val gives δ₀ > 0 with s * extFun g x > 0 near x₀.
      have hcont_sg : Continuous (fun x => s * extFun g x) :=
        continuous_const.mul (continuous_extFun g)
      have hval_sg : 0 < s * extFun g x₀.val := by
        simpa [extFun_of_mem g x₀.property] using hsg₀
      have hnhds : ∀ᶠ x in nhds x₀.val, 0 < s * extFun g x :=
        hcont_sg.continuousAt.eventually (lt_mem_nhds hval_sg)
      rcases Metric.eventually_nhds_iff.mp hnhds with ⟨δ₀, hδ₀_pos, hδ₀⟩
      -- Set δ := min δ₀ |x₀.val| > 0.
      let δ : ℝ := min δ₀ |x₀.val|
      have hδ_pos : 0 < δ := lt_min hδ₀_pos (abs_pos.mpr hx₀)
      have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
      have hδ_le_abs : δ ≤ |x₀.val| := min_le_right _ _
      -- Define tent function f ∈ U and nonnegative continuous integrand h(x) := s * f(x) * g(x).
      let f : V := tentFun x₀.val δ
      have hfU : f ∈ U := tentFun_mem_U hδ_pos hδ_le_abs
      let h : ℝ → ℝ := fun x => s * (extFun f x * extFun g x)
      have hcont_h : Continuous h :=
        continuous_const.mul ((continuous_extFun f).mul (continuous_extFun g))
      have hh_nonneg : ∀ x ∈ I, 0 ≤ h x := by
        intro x hx
        have hf_eq : extFun f x = f ⟨x, hx⟩ := extFun_of_mem f hx
        have hg_eq : extFun g x = g ⟨x, hx⟩ := extFun_of_mem g hx
        by_cases hdist : |x - x₀.val| < δ
        · have hf_pos : 0 < f ⟨x, hx⟩ := tentFun_pos_of_lt hδ_pos hdist
          have hsg_pos : 0 < s * extFun g x := hδ₀ (by
            rw [Real.dist_eq]; exact lt_of_lt_of_le hdist hδ_le_δ₀)
          dsimp [h]
          rw [hf_eq]
          have : s * (f ⟨x, hx⟩ * extFun g x) = f ⟨x, hx⟩ * (s * extFun g x) := by ring
          rw [this]
          exact le_of_lt (mul_pos hf_pos hsg_pos)
        · have hf_zero : f ⟨x, hx⟩ = 0 :=
            tentFun_eq_zero_of_ge hδ_pos (le_of_not_gt hdist)
          dsimp [h]
          rw [hf_eq, hf_zero, zero_mul, mul_zero]
      have hh_pos_x₀ : 0 < h x₀.val := by
        dsimp [h]
        rw [extFun_of_mem f x₀.property, extFun_of_mem g x₀.property,
            tentFun_apply_self x₀.property δ, one_mul]
        exact hsg₀
      -- Strict positivity of the integral of h on [-1, 1].
      have hint_pos : 0 < ∫ x in (-1 : ℝ)..1, h x := by
        have h1 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ h x := hh_nonneg
        exact intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
          hcont_h.continuousOn (fun x hx => h1 x (Set.Ioc_subset_Icc_self hx))
          ⟨x₀.val, x₀.property, hh_pos_x₀⟩
      -- Contradiction with hg f hfU : ∫ f * g = 0.
      have h_eq : (∫ x in (-1 : ℝ)..1, h x) = s * l2Inner f g := by
        unfold l2Inner
        simp [h]
      rw [h_eq, hg f hfU, mul_zero] at hint_pos
      exact lt_irrefl 0 hint_pos
    -- Step 2: g(0) = 0 by continuity of g at 0.
    ext ⟨x, hx⟩
    change g ⟨x, hx⟩ = 0
    by_cases hx0 : x = 0
    · subst hx0
      by_contra hg0
      have hε : 0 < |g ⟨0, hx⟩| := abs_pos.mpr hg0
      have hcont := (continuous_extFun g).continuousAt (x := (0 : ℝ))
      rcases Metric.continuousAt_iff.mp hcont |g ⟨0, hx⟩| hε with ⟨η, hη_pos, hη⟩
      let x₁ : ℝ := min (η / 2) (1 / 2)
      have hx₁_pos : 0 < x₁ := lt_min (by linarith) (by norm_num)
      have hx₁_le : x₁ ≤ 1 / 2 := min_le_right _ _
      have hx₁_mem : x₁ ∈ I := ⟨by linarith, by linarith⟩
      have hx₁_lt_η : |x₁ - 0| < η := by
        rw [sub_zero, abs_of_pos hx₁_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hdist := hη (by simpa [Real.dist_eq] using hx₁_lt_η)
      have hgx₁ : extFun g x₁ = 0 := by
        rw [extFun_of_mem g hx₁_mem]
        exact h_ne_zero ⟨x₁, hx₁_mem⟩ (ne_of_gt hx₁_pos)
      rw [Real.dist_eq, hgx₁, extFun_of_mem g hx, zero_sub, abs_neg] at hdist
      exact lt_irrefl _ hdist
    · exact h_ne_zero ⟨x, hx⟩ hx0
  · intro hg
    rw [hg]
    exact (orthComp U).zero_mem

/-- Part (b)(1): Failure of orthogonal direct-sum decomposition: `U ⊔ U⊥ ≠ ⊤`. -/
theorem failure_of_direct_sum : U ⊔ orthComp U ≠ ⊤ := by
  rw [orthComp_U_eq_bot, sup_bot_eq]
  exact non_vacuity_witness.2.2.2.2.2

/-- Part (b)(2): Failure of double orthogonal complement recovery: `(U⊥)⊥ ≠ U`. -/
theorem orthComp_bot_eq_top : orthComp (⊥ : Submodule ℝ V) = ⊤ := by
  ext g
  simp only [Submodule.mem_top, iff_true]
  intro f hf
  rw [(Submodule.mem_bot ℝ).mp hf]
  exact l2Inner_zero_left g

theorem failure_of_double_orthComp : orthComp (orthComp U) ≠ U := by
  rw [orthComp_U_eq_bot, orthComp_bot_eq_top]
  exact Ne.symm non_vacuity_witness.2.2.2.2.2

/-- Part (b)(3): Failure of the full-space criterion: `U⊥ = ⊥` yet `U ≠ ⊤`. -/
theorem failure_of_full_space_criterion : orthComp U = ⊥ ∧ U ≠ ⊤ :=
  ⟨orthComp_U_eq_bot, non_vacuity_witness.2.2.2.2.2⟩

end QuantBible.LinearAnalysis1.Module6.Chapter3.FailureOfDirectSumInInfiniteDim
