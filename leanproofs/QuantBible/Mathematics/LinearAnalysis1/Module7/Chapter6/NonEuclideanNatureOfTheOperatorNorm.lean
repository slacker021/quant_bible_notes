/-
# Volume: Linear Analysis 1
# Chapter: Module 7 - Chapter 6 (Consequences of Singular Value Decomposition)
# Target: Theorem: Non-Euclidean Nature of the Operator Norm
# Markdown Proof: [[Proof of Non-Euclidean Nature of the Operator Norm]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 7 (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `𝕜 ∈ {ℝ, ℂ}` is represented by `[RCLike 𝕜]`.
  Additional Lean-only technical typeclasses: `[NormedAddCommGroup V]`, `[NormedAddCommGroup W]`
  (canonical norm structures induced by the inner products on `V` and `W`).
-/

-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.RCLike.Basic

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6

open scoped RealInnerProductSpace

-- Zone 4: Private Algebraic Helper Lemmas
/--
Derives the parallelogram equality for any norm induced by an `InnerProductSpace.Core`.
-/
private lemma core_parallelogram
    {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (s : InnerProductSpace.Core 𝕜 E)
    (h_norm : ∀ x : E, ‖x‖ = Real.sqrt (RCLike.re (s.inner x x)))
    (x y : E) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h_sq : ∀ z : E, ‖z‖ ^ 2 = RCLike.re (s.inner z z) := fun z => by
    rw [h_norm z, Real.sq_sqrt (s.re_inner_nonneg z)]
  rw [h_sq (x + y), h_sq (x - y), h_sq x, h_sq y]
  have h_add :
      s.inner (x + y) (x + y) =
        s.inner x x + s.inner x y + s.inner y x + s.inner y y := by
    calc
      s.inner (x + y) (x + y)
          = s.inner x (x + y) + s.inner y (x + y) := s.add_left x y (x + y)
      _ = (s.inner x x + s.inner x y) + (s.inner y x + s.inner y y) := by
            have har : ∀ a b c : E, s.inner a (b + c) = s.inner a b + s.inner a c := fun a b c => by
              have h := congr_arg (starRingEnd 𝕜) (s.add_left b c a)
              simp only [map_add, s.conj_inner_symm] at h
              exact h
            rw [har x x y, har y x y]
      _ = s.inner x x + s.inner x y + s.inner y x + s.inner y y := by ring
  have h_sub :
      s.inner (x - y) (x - y) =
        s.inner x x - s.inner x y - s.inner y x + s.inner y y := by
    have har : ∀ a b c : E, s.inner a (b + c) = s.inner a b + s.inner a c := fun a b c => by
      have h := congr_arg (starRingEnd 𝕜) (s.add_left b c a)
      simp only [map_add, s.conj_inner_symm] at h
      exact h
    have hsr : ∀ (a b : E) (r : 𝕜), s.inner a (r • b) = r * s.inner a b := fun a b r => by
      have h := congr_arg (starRingEnd 𝕜) (s.smul_left b a r)
      simp only [map_mul, s.conj_inner_symm, RingHomCompTriple.comp_apply,
        RingHom.id_apply] at h
      exact h
    have h_neg : x - y = x + (-y) := sub_eq_add_neg x y
    rw [h_neg]
    calc
      s.inner (x + (-y)) (x + (-y))
          = s.inner x (x + (-y)) + s.inner (-y) (x + (-y)) := s.add_left x (-y) (x + (-y))
      _ = (s.inner x x + s.inner x (-y)) + (s.inner (-y) x + s.inner (-y) (-y)) := by
            rw [har x x (-y), har (-y) x (-y)]
      _ = (s.inner x x - s.inner x y) + (-s.inner y x + s.inner y y) := by
            have h1 : s.inner (-y) x = -s.inner y x := by
              have := s.smul_left y x (-1 : 𝕜)
              simpa using this
            have h2 : s.inner x (-y) = -s.inner x y := by
              have := hsr x y (-1 : 𝕜)
              simpa using this
            have h3 : s.inner (-y) (-y) = s.inner y y := by
              have h4 : s.inner (-y) (-y) = -s.inner y (-y) := by
                have := s.smul_left y (-y) (-1 : 𝕜)
                simpa using this
              have h5 : s.inner y (-y) = -s.inner y y := by
                have := hsr y y (-1 : 𝕜)
                simpa using this
              rw [h4, h5]
              ring
            rw [h1, h2, h3]
            ring
      _ = s.inner x x - s.inner x y - s.inner y x + s.inner y y := by ring
  rw [h_add, h_sub]
  simp only [map_add, map_sub]
  ring

-- Zone 5: Primary Target Theorem
/--
Demonstrates that for finite-dimensional inner product spaces `V` and `W` over `𝕜 ∈ {ℝ, ℂ}`
with `dim V > 1` and `dim W > 1`, no inner product on `V →L[𝕜] W` induces the operator norm.
-/
theorem non_euclidean_operator_norm
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    (hV : 1 < Module.finrank 𝕜 V)
    (hW : 1 < Module.finrank 𝕜 W) :
    ¬ ∃ (s : InnerProductSpace.Core 𝕜 (V →L[𝕜] W)),
      ∀ A : V →L[𝕜] W, ‖A‖ = Real.sqrt (RCLike.re (s.inner A A)) := by
  rintro ⟨s, h_norm⟩
  -- Milestone 1: Select orthonormal pairs (e₁, e₂) in V and (f₁, f₂) in W.
  let bV := stdOrthonormalBasis 𝕜 V
  let bW := stdOrthonormalBasis 𝕜 W
  let i0V : Fin (Module.finrank 𝕜 V) := ⟨0, by omega⟩
  let i1V : Fin (Module.finrank 𝕜 V) := ⟨1, by omega⟩
  let i0W : Fin (Module.finrank 𝕜 W) := ⟨0, by omega⟩
  let i1W : Fin (Module.finrank 𝕜 W) := ⟨1, by omega⟩
  let e1 : V := bV i0V
  let e2 : V := bV i1V
  let f1 : W := bW i0W
  let f2 : W := bW i1W
  have h_ne_V : i0V ≠ i1V := by simp [i0V, i1V]
  have h_ne_W : i0W ≠ i1W := by simp [i0W, i1W]
  have he1_norm : ‖e1‖ = 1 := bV.orthonormal.1 i0V
  have he2_norm : ‖e2‖ = 1 := bV.orthonormal.1 i1V
  have hf1_norm : ‖f1‖ = 1 := bW.orthonormal.1 i0W
  have hf2_norm : ‖f2‖ = 1 := bW.orthonormal.1 i1W
  have he_orth : inner 𝕜 e2 e1 = 0 := bV.orthonormal.2 h_ne_V.symm
  have hf_orth : inner 𝕜 f1 f2 = 0 := bW.orthonormal.2 h_ne_W
  -- Milestone 2: Construct rank-one operators S and T.
  let S : V →L[𝕜] W := (innerSL 𝕜 e1).smulRight f1
  let T : V →L[𝕜] W := (innerSL 𝕜 e2).smulRight f2
  have hSe1 : S e1 = f1 := by
    simp [S, inner_self_eq_norm_sq_to_K, he1_norm]
  have hTe1 : T e1 = 0 := by
    simp [T, he_orth]
  have hTe2 : T e2 = f2 := by
    simp [T, inner_self_eq_norm_sq_to_K, he2_norm]
  -- Milestone 3: Compute ‖S‖ = 1 and ‖T‖ = 1.
  have hS_le : ‖S‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound S (by norm_num) ?_
    intro v
    have : ‖S v‖ = ‖inner 𝕜 e1 v‖ * ‖f1‖ := by
      simp [S, norm_smul]
    rw [this, hf1_norm, mul_one, one_mul]
    calc
      ‖inner 𝕜 e1 v‖ ≤ ‖e1‖ * ‖v‖ := norm_inner_le_norm e1 v
      _ = ‖v‖ := by rw [he1_norm, one_mul]
  have hS_ge : 1 ≤ ‖S‖ := by
    have := S.le_opNorm e1
    rw [hSe1, hf1_norm, he1_norm, mul_one] at this
    exact this
  have hS_norm : ‖S‖ = 1 := le_antisymm hS_le hS_ge
  have hT_le : ‖T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound T (by norm_num) ?_
    intro v
    have : ‖T v‖ = ‖inner 𝕜 e2 v‖ * ‖f2‖ := by
      simp [T, norm_smul]
    rw [this, hf2_norm, mul_one, one_mul]
    calc
      ‖inner 𝕜 e2 v‖ ≤ ‖e2‖ * ‖v‖ := norm_inner_le_norm e2 v
      _ = ‖v‖ := by rw [he2_norm, one_mul]
  have hT_ge : 1 ≤ ‖T‖ := by
    have := T.le_opNorm e2
    rw [hTe2, hf2_norm, he2_norm, mul_one] at this
    exact this
  have hT_norm : ‖T‖ = 1 := le_antisymm hT_le hT_ge
  -- Milestone 4: Bound ‖S + T‖ and ‖S - T‖ via the Pythagorean theorem and Bessel's inequality.
  have h_bessel : ∀ v : V, ‖inner 𝕜 e1 v‖ ^ 2 + ‖inner 𝕜 e2 v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    intro v
    have h_sum := bV.orthonormal.sum_inner_products_le (s := {i0V, i1V}) v
    calc
      ‖inner 𝕜 e1 v‖ ^ 2 + ‖inner 𝕜 e2 v‖ ^ 2
          = ∑ i ∈ ({i0V, i1V} : Finset (Fin (Module.finrank 𝕜 V))), ‖inner 𝕜 (bV i) v‖ ^ 2 := by
            rw [Finset.sum_pair h_ne_V]
      _ ≤ ‖v‖ ^ 2 := h_sum
  have h_add_le : ‖S + T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound (S + T) (by norm_num) ?_
    intro v
    rw [one_mul]
    have h_sq : ‖(S + T) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have h_orth_st : inner 𝕜 (S v) (T v) = 0 := by
        simp [S, T, inner_smul_left, inner_smul_right, hf_orth]
      have h_pyth : ‖S v + T v‖ ^ 2 = ‖S v‖ ^ 2 + ‖T v‖ ^ 2 := by
        have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) (S v) (T v) h_orth_st
        linarith
      calc
        ‖(S + T) v‖ ^ 2 = ‖S v + T v‖ ^ 2 := rfl
        _ = ‖S v‖ ^ 2 + ‖T v‖ ^ 2 := h_pyth
        _ = ‖inner 𝕜 e1 v‖ ^ 2 + ‖inner 𝕜 e2 v‖ ^ 2 := by
              simp [S, T, norm_smul, hf1_norm, hf2_norm]
        _ ≤ ‖v‖ ^ 2 := h_bessel v
    nlinarith [norm_nonneg ((S + T) v), norm_nonneg v]
  have h_add_ge : 1 ≤ ‖S + T‖ := by
    have := (S + T).le_opNorm e1
    have heq : (S + T) e1 = f1 := by simp [hSe1, hTe1]
    rw [heq, hf1_norm, he1_norm, mul_one] at this
    exact this
  have h_add_norm : ‖S + T‖ = 1 := le_antisymm h_add_le h_add_ge
  have h_sub_le : ‖S - T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound (S - T) (by norm_num) ?_
    intro v
    rw [one_mul]
    have h_sq : ‖(S - T) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have h_orth_st : inner 𝕜 (S v) (-T v) = 0 := by
        simp [S, T, inner_smul_left, inner_smul_right, hf_orth]
      have h_pyth : ‖S v - T v‖ ^ 2 = ‖S v‖ ^ 2 + ‖T v‖ ^ 2 := by
        rw [sub_eq_add_neg]
        have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) (S v) (-T v) h_orth_st
        rw [norm_neg] at h
        linarith
      calc
        ‖(S - T) v‖ ^ 2 = ‖S v - T v‖ ^ 2 := rfl
        _ = ‖S v‖ ^ 2 + ‖T v‖ ^ 2 := h_pyth
        _ = ‖inner 𝕜 e1 v‖ ^ 2 + ‖inner 𝕜 e2 v‖ ^ 2 := by
              simp [S, T, norm_smul, hf1_norm, hf2_norm]
        _ ≤ ‖v‖ ^ 2 := h_bessel v
    nlinarith [norm_nonneg ((S - T) v), norm_nonneg v]
  have h_sub_ge : 1 ≤ ‖S - T‖ := by
    have := (S - T).le_opNorm e1
    have heq : (S - T) e1 = f1 := by simp [hSe1, hTe1]
    rw [heq, hf1_norm, he1_norm, mul_one] at this
    exact this
  have h_sub_norm : ‖S - T‖ = 1 := le_antisymm h_sub_le h_sub_ge
  -- Milestone 5: Contradiction via the parallelogram equality (2 = 4).
  have h_para := core_parallelogram s h_norm S T
  rw [h_add_norm, h_sub_norm, hS_norm, hT_norm] at h_para
  norm_num at h_para

-- Zone 6: Non-Vacuity Witness (Exemption 1: background hypotheses minus contradictory assumption)
/--
Certifies that the background dimension hypotheses of `non_euclidean_operator_norm`
are jointly satisfiable by `V = W = EuclideanSpace ℝ (Fin 2)`.
-/
lemma non_euclidean_operator_norm_witness :
    1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
  simp

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.non_euclidean_operator_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms non_euclidean_operator_norm

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.non_euclidean_operator_norm_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms non_euclidean_operator_norm_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6
