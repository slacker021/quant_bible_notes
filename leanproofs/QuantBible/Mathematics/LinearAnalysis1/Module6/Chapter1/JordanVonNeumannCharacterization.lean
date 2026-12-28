-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.ParallelogramAndApollonius

/-!
# Volume: Linear Analysis 1
# Chapter: Module 6 - Inner Product Spaces (Chapter 1)
# Target: The Jordan-von Neumann Characterization of Inner Product Norms
# Markdown Proof: [[Proof of the Jordan-von Neumann Characterization of Inner Product Norms]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 6
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `𝔽 ∈ {ℝ, ℂ}` is formalized via Mathlib's `[RCLike 𝕜]`.
  For Parts 2 and 3, the Markdown inner product is linear in the first slot and
  conjugate-linear in the second slot (Axler convention). We prove every axiom
  explicitly directly from the polarization formulas.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module6.Chapter1

-- Zone 3: Part 1 (Necessity of the Parallelogram Equality)

section Part1Necessity

variable {𝕜 : Type*} [RCLike 𝕜]
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]

include 𝕜 in
/--
Part 1 (Necessity of the Parallelogram Equality):
Any norm induced by an inner product over `𝕜 ∈ {ℝ, ℂ}` satisfies the parallelogram equality:
`‖x + y‖^2 + ‖x - y‖^2 = 2 * (‖x‖^2 + ‖y‖^2)` for all `x, y ∈ U`.
-/
theorem jvn_necessity (x y : U) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
  parallelogram_equality (𝕜 := 𝕜) x y

end Part1Necessity

-- Zone 4: Part 2 (Sufficiency in the Real Case, 𝔽 = ℝ)

section Part2RealSufficiency

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/--
The real polarization bilinear form associated with a norm on `U`:
`jvnRealIP u v := (1 / 4) * (‖u + v‖^2 - ‖u - v‖^2)`.
-/
noncomputable def jvnRealIP (u v : U) : ℝ :=
  (1 / 4 : ℝ) * (‖u + v‖ ^ 2 - ‖u - v‖ ^ 2)

omit [NormedSpace ℝ U] in
/-- Step 1 (Symmetry): `jvnRealIP u v = jvnRealIP v u`. -/
theorem jvnRealIP_symm (u v : U) : jvnRealIP u v = jvnRealIP v u := by
  unfold jvnRealIP
  rw [add_comm u v, norm_sub_rev u v]

/-- Step 2 (Positivity, Definiteness, and Norm Recovery): `jvnRealIP v v = ‖v‖^2`. -/
theorem jvnRealIP_self_eq_norm_sq (v : U) : jvnRealIP v v = ‖v‖ ^ 2 := by
  unfold jvnRealIP
  have h2 : ‖v + v‖ = 2 * ‖v‖ := by
    rw [show v + v = (2 : ℝ) • v by rw [two_smul], norm_smul, Real.norm_of_nonneg (by norm_num)]
  rw [h2, sub_self, norm_zero]
  ring

theorem jvnRealIP_self_nonneg (v : U) : 0 ≤ jvnRealIP v v := by
  rw [jvnRealIP_self_eq_norm_sq]
  exact sq_nonneg ‖v‖

theorem jvnRealIP_sqrt_self (v : U) : Real.sqrt (jvnRealIP v v) = ‖v‖ := by
  rw [jvnRealIP_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]

theorem jvnRealIP_self_eq_zero_iff (v : U) : jvnRealIP v v = 0 ↔ v = 0 := by
  rw [jvnRealIP_self_eq_norm_sq]
  constructor
  · intro h
    have hn : ‖v‖ = 0 := sq_eq_zero_iff.mp h
    exact norm_eq_zero.mp hn
  · intro h
    subst h
    simp

omit [NormedSpace ℝ U] in
/-- Helper: `jvnRealIP 0 v = 0`. -/
theorem jvnRealIP_zero_left (v : U) : jvnRealIP 0 v = 0 := by
  unfold jvnRealIP
  simp [norm_neg]

omit [NormedSpace ℝ U] in
/-- Helper: `jvnRealIP (-u) v = -jvnRealIP u v`. -/
theorem jvnRealIP_neg_left (u v : U) : jvnRealIP (-u) v = -jvnRealIP u v := by
  unfold jvnRealIP
  have h1 : ‖-u + v‖ = ‖u - v‖ := by
    rw [show -u + v = -(u - v) by abel, norm_neg]
  have h2 : ‖-u - v‖ = ‖u + v‖ := by
    rw [show -u - v = -(u + v) by abel, norm_neg]
  rw [h1, h2]
  ring

/--
Step 3 (Additivity in the First Slot):
Under the parallelogram equality, `jvnRealIP (u + w) v = jvnRealIP u v + jvnRealIP w v`.
-/
theorem jvnRealIP_add_left
    (hpara : ∀ x y : U, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2))
    (u w v : U) :
    jvnRealIP (u + w) v = jvnRealIP u v + jvnRealIP w v := by
  have h_mid : ∀ x y : U,
      jvnRealIP (x + y) v + jvnRealIP (x - y) v = 2 * jvnRealIP x v := by
    intro x y
    have h4 := hpara (x + v) y
    have h5 := hpara (x - v) y
    have h4a : x + v + y = x + y + v := by abel
    have h4b : x + v - y = x - y + v := by abel
    have h5a : x - v + y = x + y - v := by abel
    have h5b : x - v - y = x - y - v := by abel
    rw [h4a, h4b] at h4
    rw [h5a, h5b] at h5
    unfold jvnRealIP
    linarith
  have h_dbl : ∀ x : U, jvnRealIP (x + x) v = 2 * jvnRealIP x v := by
    intro x
    have h := h_mid x x
    rw [sub_self, jvnRealIP_zero_left, add_zero] at h
    exact h
  let x : U := (1 / 2 : ℝ) • (u + w)
  let y : U := (1 / 2 : ℝ) • (u - w)
  have hxy_add : x + y = u := by
    simp only [x, y, ← smul_add]
    rw [show u + w + (u - w) = (2 : ℝ) • u by rw [two_smul]; abel, smul_smul]
    norm_num
  have hxy_sub : x - y = w := by
    simp only [x, y, ← smul_sub]
    rw [show u + w - (u - w) = (2 : ℝ) • w by rw [two_smul]; abel, smul_smul]
    norm_num
  have h2x : x + x = u + w := by
    rw [← two_smul ℝ x]
    simp only [x, smul_smul]
    norm_num
  have h := h_mid x y
  rw [hxy_add, hxy_sub, ← h_dbl x, h2x] at h
  linarith

/-- Step 4a (`ℕ`-homogeneity in the first slot). -/
theorem jvnRealIP_nat_smul_left
    (hpara : ∀ x y : U, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2))
    (n : ℕ) (u v : U) :
    jvnRealIP ((n : ℝ) • u) v = (n : ℝ) * jvnRealIP u v := by
  induction n with
  | zero =>
    simp [jvnRealIP_zero_left]
  | succ k ih =>
    push_cast
    rw [add_smul, one_smul, jvnRealIP_add_left hpara, ih]
    ring

/-- Step 4b (`ℤ`-homogeneity in the first slot). -/
theorem jvnRealIP_int_smul_left
    (hpara : ∀ x y : U, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2))
    (m : ℤ) (u v : U) :
    jvnRealIP ((m : ℝ) • u) v = (m : ℝ) * jvnRealIP u v := by
  cases m with
  | ofNat n =>
    simpa using jvnRealIP_nat_smul_left hpara n u v
  | negSucc n =>
    have h1 : (Int.negSucc n : ℝ) = -((n + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [h1, neg_smul, jvnRealIP_neg_left, jvnRealIP_nat_smul_left hpara]
    ring

/-- Step 4c (`ℚ`-homogeneity in the first slot). -/
theorem jvnRealIP_rat_smul_left
    (hpara : ∀ x y : U, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2))
    (q : ℚ) (u v : U) :
    jvnRealIP ((q : ℝ) • u) v = (q : ℝ) * jvnRealIP u v := by
  have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have h_inv : jvnRealIP (((q.den : ℝ)⁻¹) • u) v = (q.den : ℝ)⁻¹ * jvnRealIP u v := by
    have h := jvnRealIP_nat_smul_left hpara q.den (((q.den : ℝ)⁻¹) • u) v
    rw [smul_smul, mul_inv_cancel₀ hden_ne, one_smul] at h
    field_simp [hden_ne] at h ⊢
    linarith
  have hq : (q : ℝ) = (q.num : ℝ) * (q.den : ℝ)⁻¹ := by
    rw [Rat.cast_def]
    ring
  rw [hq, mul_smul, jvnRealIP_int_smul_left hpara, h_inv]
  ring

/--
Step 4d (`ℝ`-homogeneity in the first slot):
Continuity of `t ↦ jvnRealIP (t • u) v - t * jvnRealIP u v` combined with density of `ℚ` in `ℝ`.
-/
theorem jvnRealIP_smul_left
    (hpara : ∀ x y : U, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2))
    (r : ℝ) (u v : U) :
    jvnRealIP (r • u) v = r * jvnRealIP u v := by
  let f : ℝ → ℝ := fun t => jvnRealIP (t • u) v - t * jvnRealIP u v
  have hf_cont : Continuous f := by
    dsimp only [f, jvnRealIP]
    fun_prop
  have hf_rat : ∀ q : ℚ, f (q : ℝ) = 0 := by
    intro q
    dsimp only [f]
    rw [jvnRealIP_rat_smul_left hpara, sub_self]
  have hf_eq : f = 0 :=
    Rat.denseRange_cast.equalizer hf_cont continuous_const (funext hf_rat)
  have hfr : f r = 0 := congrFun hf_eq r
  dsimp only [f] at hfr
  linarith

/--
Part 2 (Sufficiency in the Real Case):
If a real norm on `U` satisfies the parallelogram equality, then `jvnRealIP` satisfies
all axioms of a real inner product (symmetry, positivity, definiteness, norm recovery,
additivity and homogeneity in the first slot).
-/
theorem jvn_real_sufficiency
    (hpara : ∀ x y : U, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) :
    (∀ u v : U, jvnRealIP u v = jvnRealIP v u) ∧
    (∀ v : U, 0 ≤ jvnRealIP v v) ∧
    (∀ v : U, Real.sqrt (jvnRealIP v v) = ‖v‖) ∧
    (∀ v : U, jvnRealIP v v = 0 ↔ v = 0) ∧
    (∀ u w v : U, jvnRealIP (u + w) v = jvnRealIP u v + jvnRealIP w v) ∧
    (∀ (r : ℝ) (u v : U), jvnRealIP (r • u) v = r * jvnRealIP u v) :=
  ⟨jvnRealIP_symm,
   jvnRealIP_self_nonneg,
   jvnRealIP_sqrt_self,
   jvnRealIP_self_eq_zero_iff,
   jvnRealIP_add_left hpara,
   jvnRealIP_smul_left hpara⟩

end Part2RealSufficiency

-- Zone 5: Part 3 (Sufficiency in the Complex Case, 𝔽 = ℂ)

section Part3ComplexSufficiency

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]

/--
The complex polarization form associated with a complex norm on `U`
(linear in the first slot, conjugate-linear in the second slot):
`jvnComplexIP u v := ⟨u, v⟩_ℝ + i ⟨u, i v⟩_ℝ`.
-/
noncomputable def jvnComplexIP (u v : U) : ℂ :=
  (jvnRealIP u v : ℂ) + Complex.I * (jvnRealIP u (Complex.I • v) : ℂ)

/-- Equation (12): `jvnRealIP (i • x) (i • y) = jvnRealIP x y`. -/
theorem jvnRealIP_I_smul_both (x y : U) :
    jvnRealIP (Complex.I • x) (Complex.I • y) = jvnRealIP x y := by
  unfold jvnRealIP
  have h1 : ‖Complex.I • x + Complex.I • y‖ = ‖x + y‖ := by
    rw [← smul_add, norm_smul, Complex.norm_I, one_mul]
  have h2 : ‖Complex.I • x - Complex.I • y‖ = ‖x - y‖ := by
    rw [← smul_sub, norm_smul, Complex.norm_I, one_mul]
  rw [h1, h2]

/-- Equation (13): `jvnRealIP (i • u) v = -jvnRealIP u (i • v)`. -/
theorem jvnRealIP_I_smul_left (u v : U) :
    jvnRealIP (Complex.I • u) v = -jvnRealIP u (Complex.I • v) := by
  have h := jvnRealIP_I_smul_both (Complex.I • u) v
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, jvnRealIP_neg_left] at h
  linarith

/--
Part 3 (Sufficiency in the Complex Case):
If a complex norm on `U` satisfies the parallelogram equality, then `jvnComplexIP` satisfies
all axioms of a complex inner product (positivity, definiteness, norm recovery, additivity
and `ℂ`-homogeneity in the first slot, and conjugate symmetry).
-/
theorem jvn_complex_sufficiency
    (hpara : ∀ x y : U, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) :
    (∀ v : U, jvnComplexIP v v = (‖v‖ ^ 2 : ℂ)) ∧
    (∀ v : U, jvnComplexIP v v = 0 ↔ v = 0) ∧
    (∀ u w v : U, jvnComplexIP (u + w) v = jvnComplexIP u v + jvnComplexIP w v) ∧
    (∀ (c : ℂ) (u v : U), jvnComplexIP (c • u) v = c * jvnComplexIP u v) ∧
    (∀ u v : U, starRingEnd ℂ (jvnComplexIP v u) = jvnComplexIP u v) := by
  have h_self : ∀ v : U, jvnComplexIP v v = (‖v‖ ^ 2 : ℂ) := by
    intro v
    have h_zero : jvnRealIP v (Complex.I • v) = 0 := by
      have h1 : jvnRealIP v (Complex.I • v) = jvnRealIP (Complex.I • v) v :=
        jvnRealIP_symm v (Complex.I • v)
      have h2 : jvnRealIP (Complex.I • v) v = -jvnRealIP v (Complex.I • v) :=
        jvnRealIP_I_smul_left v v
      linarith
    unfold jvnComplexIP
    rw [h_zero, jvnRealIP_self_eq_norm_sq]
    simp
  have h_def : ∀ v : U, jvnComplexIP v v = 0 ↔ v = 0 := by
    intro v
    rw [h_self]
    constructor
    · intro h
      have hr : ‖v‖ ^ 2 = 0 := by exact_mod_cast h
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hr)
    · intro h
      subst h
      simp
  have h_add : ∀ u w v : U, jvnComplexIP (u + w) v = jvnComplexIP u v + jvnComplexIP w v := by
    intro u w v
    unfold jvnComplexIP
    rw [jvnRealIP_add_left hpara u w v, jvnRealIP_add_left hpara u w (Complex.I • v)]
    push_cast
    ring
  have h_real_smul : ∀ (r : ℝ) (u v : U),
      jvnComplexIP ((r : ℂ) • u) v = (r : ℂ) * jvnComplexIP u v := by
    intro r u v
    unfold jvnComplexIP
    have hsm : ((r : ℂ) • u) = r • u := rfl
    rw [hsm, jvnRealIP_smul_left hpara r u v, jvnRealIP_smul_left hpara r u (Complex.I • v)]
    push_cast
    ring
  have h_I_smul : ∀ u v : U, jvnComplexIP (Complex.I • u) v = Complex.I * jvnComplexIP u v := by
    intro u v
    unfold jvnComplexIP
    rw [jvnRealIP_I_smul_left u v, jvnRealIP_I_smul_both u v]
    push_cast
    ring_nf
    simp [Complex.I_sq]
  have h_smul : ∀ (c : ℂ) (u v : U), jvnComplexIP (c • u) v = c * jvnComplexIP u v := by
    intro c u v
    have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
    rw [hc, add_smul, h_add, h_real_smul, mul_smul, h_real_smul, h_I_smul]
    ring
  have h_conj : ∀ u v : U, starRingEnd ℂ (jvnComplexIP v u) = jvnComplexIP u v := by
    intro u v
    unfold jvnComplexIP
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [jvnRealIP_symm v u, jvnRealIP_symm v (Complex.I • u), jvnRealIP_I_smul_left u v]
    push_cast
    ring
  exact ⟨h_self, h_def, h_add, h_smul, h_conj⟩

end Part3ComplexSufficiency

-- Zone 6: Part 4 (Classification of ℓ^p Norms on ℝ²)

section Part4LpClassification

/-- The `ℓ^p` norm functional on `ℝ²`: `‖(x, y)‖_p := (|x|^p + |y|^p)^(1/p)`. -/
noncomputable def lpNormR2 (p : ℝ) (v : ℝ × ℝ) : ℝ :=
  (|v.1| ^ p + |v.2| ^ p) ^ (1 / p)

/--
Part 4a (Sufficiency, `p = 2`):
`lpNormR2 2 (x, y)` equals the Euclidean norm on `EuclideanSpace ℝ (Fin 2)`.
-/
theorem lpNormR2_two_eq_euclidean (x y : ℝ) :
    lpNormR2 2 (x, y) = ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]‖ := by
  unfold lpNormR2
  rw [EuclideanSpace.norm_eq]
  rw [Real.sqrt_eq_rpow]
  congr 1
  simp [Fin.sum_univ_two, sq_abs]

/--
Part 4b (Necessity, `p = 2`):
If `p > 0` and `lpNormR2 p` satisfies the parallelogram equality, then `p = 2`.
-/
theorem lpNormR2_parallelogram_iff_eq_two (p : ℝ) (hp : 0 < p) :
    (∀ u v : ℝ × ℝ,
      lpNormR2 p (u + v) ^ 2 + lpNormR2 p (u - v) ^ 2 =
        2 * (lpNormR2 p u ^ 2 + lpNormR2 p v ^ 2)) ↔ p = 2 := by
  constructor
  · intro hpara
    have h := hpara (1, 0) (0, 1)
    have h_u : lpNormR2 p (1, 0) = 1 := by
      unfold lpNormR2
      simp [Real.zero_rpow hp.ne']
    have h_v : lpNormR2 p (0, 1) = 1 := by
      unfold lpNormR2
      simp [Real.zero_rpow hp.ne']
    have h_add : lpNormR2 p ((1, 0) + (0, 1)) = (2 : ℝ) ^ (1 / p) := by
      unfold lpNormR2
      simp; norm_num
    have h_sub : lpNormR2 p ((1, 0) - (0, 1)) = (2 : ℝ) ^ (1 / p) := by
      unfold lpNormR2
      simp; norm_num
    rw [h_u, h_v, h_add, h_sub] at h
    have h_pow : (2 : ℝ) ^ (2 / p) = (2 : ℝ) ^ (1 : ℝ) := by
      have hsq : ((2 : ℝ) ^ (1 / p)) ^ 2 = (2 : ℝ) ^ (2 / p) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / p)) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        push_cast
        ring
      rw [hsq] at h
      simp only [Real.rpow_one]
      linarith
    have h_exp : 2 / p = 1 :=
      (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)).mp h_pow
    field_simp [hp.ne'] at h_exp
    linarith
  · intro hp2
    subst hp2
    intro u v
    unfold lpNormR2
    have hsq : ∀ a b : ℝ,
        ((|a| ^ (2 : ℝ) + |b| ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ 2 = a ^ 2 + b ^ 2 := by
      intro a b
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      norm_num [sq_abs]
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    rw [hsq, hsq, hsq, hsq]
    ring

end Part4LpClassification

-- Zone 7: Non-Vacuity Witness and Axiom Audit

/-- Non-vacuity witness: `ℝ²` with the Euclidean norm satisfies the parallelogram equality. -/
example : ∀ x y : EuclideanSpace ℝ (Fin 2),
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
  jvn_necessity (𝕜 := ℝ)

/-- Non-vacuity witness: `lpNormR2 1` fails the parallelogram equality. -/
example : ¬ (∀ u v : ℝ × ℝ,
    lpNormR2 1 (u + v) ^ 2 + lpNormR2 1 (u - v) ^ 2 =
      2 * (lpNormR2 1 u ^ 2 + lpNormR2 1 v ^ 2)) := by
  intro h
  have h12 : (1 : ℝ) = 2 := (lpNormR2_parallelogram_iff_eq_two 1 (by norm_num)).mp h
  norm_num at h12

/-- info: 'QuantBible.LinearAnalysis1.Module6.Chapter1.jvn_necessity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms jvn_necessity

/-- info: 'QuantBible.LinearAnalysis1.Module6.Chapter1.jvn_real_sufficiency' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms jvn_real_sufficiency

/-- info: 'QuantBible.LinearAnalysis1.Module6.Chapter1.jvn_complex_sufficiency' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms jvn_complex_sufficiency

/-- info: 'QuantBible.LinearAnalysis1.Module6.Chapter1.lpNormR2_parallelogram_iff_eq_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lpNormR2_parallelogram_iff_eq_two

end QuantBible.LinearAnalysis1.Module6.Chapter1
