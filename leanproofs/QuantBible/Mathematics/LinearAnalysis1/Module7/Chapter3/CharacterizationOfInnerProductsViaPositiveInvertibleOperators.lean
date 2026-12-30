-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 3 - Positive Operators
# Target: Theorem: Characterization of Inner Products via Positive Invertible Operators
# Markdown Proof: [[Proof of Characterization of Inner Products via Positive Invertible Operators.md]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 7, Section 7C
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized to any scalar field `𝕜` with `[RCLike 𝕜]` (covering both `ℝ` and `ℂ`).
  Mathlib's `InnerProductSpace.Core 𝕜 V` uses the convention that the inner product is
  conjugate-linear in the first slot and linear in the second slot; all positivity,
  self-adjointness, and representation statements are invariant under this convention.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, `[FiniteDimensional 𝕜 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
section TwistedForm

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/--
Defines the sesquilinear form `⟨u, v⟩_T := ⟨T u, v⟩` associated with a linear operator
`T` on an inner product space `V`.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 7, Section 7C.
-/
def twistedForm (T : V →ₗ[𝕜] V) (u v : V) : 𝕜 :=
  inner 𝕜 (T u) v

/--
Verifies that `twistedForm` reduces to the ambient inner product when `T` is the identity map.
-/
lemma twisted_form_id_bridge (u v : V) :
    twistedForm (LinearMap.id : V →ₗ[𝕜] V) u v = inner 𝕜 u v := rfl

end TwistedForm

-- Zone 4: Private Algebraic Helper Lemmas
section Helpers

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/--
Shows that a positive symmetric linear map `T` satisfies the Cauchy-Schwarz-like vanishing
property: if `re ⟨T v, v⟩ = 0`, then `⟨T v, w⟩ = 0` for every `w` in `V`.
-/
private lemma positive_inner_eq_zero_of_self_eq_zero
    (T : V →ₗ[𝕜] V)
    (h_symm : T.IsSymmetric)
    (h_pos : ∀ x : V, 0 ≤ RCLike.re (inner 𝕜 (T x) x))
    (v : V)
    (hv : RCLike.re (inner 𝕜 (T v) v) = 0)
    (w : V) :
    inner 𝕜 (T v) w = 0 := by
  by_contra h_ne
  let c : 𝕜 := inner 𝕜 (T v) w
  have h_quad : ∀ t : ℝ,
      0 ≤ -2 * t * ‖c‖ ^ 2 + t ^ 2 * (‖c‖ ^ 2 * RCLike.re (inner 𝕜 (T w) w)) := by
    intro t
    let u : V := v - (t : 𝕜) • (starRingEnd 𝕜 c • w)
    have h_eval := h_pos u
    have h_sym : inner 𝕜 (T w) v = starRingEnd 𝕜 c := by
      calc
        inner 𝕜 (T w) v = inner 𝕜 w (T v) := h_symm w v
        _ = starRingEnd 𝕜 (inner 𝕜 (T v) w) := (inner_conj_symm w (T v)).symm
    have h_expand :
        inner 𝕜 (T u) u =
          inner 𝕜 (T v) v
          - 2 * (t : 𝕜) * (starRingEnd 𝕜 c * c)
          + (t : 𝕜) ^ 2 * (starRingEnd 𝕜 c * c) * inner 𝕜 (T w) w := by
      simp only [u, map_sub, map_smul, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, RCLike.conj_ofReal, starRingEnd_self_apply,
        h_sym]
      simp only [c]
      ring
    have h_re :
        RCLike.re (inner 𝕜 (T u) u) =
          RCLike.re (inner 𝕜 (T v) v)
          - 2 * t * ‖c‖ ^ 2
          + t ^ 2 * (‖c‖ ^ 2 * RCLike.re (inner 𝕜 (T w) w)) := by
      rw [h_expand]
      have h_cc : starRingEnd 𝕜 c * c = (‖c‖ ^ 2 : 𝕜) := by
        exact RCLike.conj_mul c
      rw [h_cc]
      push_cast
      simp only [map_add, map_sub]
      rw [show (2 : 𝕜) * (t : 𝕜) * (‖c‖ : 𝕜) ^ 2 = ((2 * t * ‖c‖ ^ 2 : ℝ) : 𝕜) by push_cast; ring]
      rw [show (t : 𝕜) ^ 2 * (‖c‖ : 𝕜) ^ 2 * inner 𝕜 (T w) w =
        ((t ^ 2 * ‖c‖ ^ 2 : ℝ) : 𝕜) * inner 𝕜 (T w) w by push_cast; ring]
      rw [RCLike.ofReal_re, RCLike.re_ofReal_mul]
      ring
    linarith [h_eval, h_re, hv]
  have h_a_pos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h_ne)
  let M : ℝ := RCLike.re (inner 𝕜 (T w) w) + 1
  have h_M_pos : 0 < M := by linarith [h_pos w]
  have h_bad := h_quad (1 / M)
  have h_lt :
      -2 * (1 / M) * ‖c‖ ^ 2 + (1 / M) ^ 2 * (‖c‖ ^ 2 * RCLike.re (inner 𝕜 (T w) w)) < 0 := by
    have h_eq :
        -2 * (1 / M) * ‖c‖ ^ 2 + (1 / M) ^ 2 * (‖c‖ ^ 2 * RCLike.re (inner 𝕜 (T w) w)) =
          -(‖c‖ ^ 2 / M ^ 2) * (2 * M - RCLike.re (inner 𝕜 (T w) w)) := by
      field_simp
      ring
    rw [h_eq]
    have h_f1 : 0 < ‖c‖ ^ 2 / M ^ 2 := div_pos h_a_pos (sq_pos_of_pos h_M_pos)
    have h_f2 : 0 < 2 * M - RCLike.re (inner 𝕜 (T w) w) := by
      simp only [M]
      linarith [h_pos w]
    nlinarith
  linarith

end Helpers

-- Zone 5: Primary Target Theorem
section MainTheorem

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]

/--
Part (a), forward direction: if `twistedForm T` is an inner product on `V`,
then `T` is symmetric, positive semidefinite, and bijective (invertible).
-/
theorem characterization_part_a_forward
    (T : V →ₗ[𝕜] V)
    (h_ip : ∃ c : InnerProductSpace.Core 𝕜 V, ∀ u v : V, c.inner u v = twistedForm T u v) :
    T.IsSymmetric ∧
    (∀ v : V, 0 ≤ RCLike.re (inner 𝕜 (T v) v)) ∧
    Function.Bijective T := by
  obtain ⟨c, hc⟩ := h_ip
  -- Milestone 1: Positivity of `T`.
  have h_pos : ∀ v : V, 0 ≤ RCLike.re (inner 𝕜 (T v) v) := by
    intro v
    have h_eq : inner 𝕜 (T v) v = c.inner v v := (hc v v).symm
    rw [h_eq]
    exact c.re_inner_nonneg v
  -- Milestone 2: Symmetry (self-adjointness) of `T`.
  have h_symm : T.IsSymmetric := by
    intro u v
    calc
      inner 𝕜 (T u) v = twistedForm T u v := rfl
      _ = c.inner u v := (hc u v).symm
      _ = starRingEnd 𝕜 (c.inner v u) := (c.conj_inner_symm u v).symm
      _ = starRingEnd 𝕜 (twistedForm T v u) := by rw [hc v u]
      _ = starRingEnd 𝕜 (inner 𝕜 (T v) u) := rfl
      _ = inner 𝕜 u (T v) := inner_conj_symm u (T v)
  -- Milestone 3: Injectivity of `T`, hence bijectivity by finite dimensionality.
  have h_inj : Function.Injective T := by
    intro u v huv
    have h_sub : T (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have h_zero : c.inner (u - v) (u - v) = 0 := by
      rw [hc (u - v) (u - v), twistedForm, h_sub, inner_zero_left]
    exact sub_eq_zero.mp (c.definite (u - v) h_zero)
  have h_bij : Function.Bijective T :=
    ⟨h_inj, LinearMap.injective_iff_surjective.mp h_inj⟩
  exact ⟨h_symm, h_pos, h_bij⟩

omit [FiniteDimensional 𝕜 V] in
/--
Part (a), reverse direction: if `T` is symmetric, positive semidefinite, and bijective,
then `twistedForm T` defines an inner product on `V`.
-/
theorem characterization_part_a_reverse
    (T : V →ₗ[𝕜] V)
    (h_symm : T.IsSymmetric)
    (h_pos : ∀ v : V, 0 ≤ RCLike.re (inner 𝕜 (T v) v))
    (h_bij : Function.Bijective T) :
    ∃ c : InnerProductSpace.Core 𝕜 V, ∀ u v : V, c.inner u v = twistedForm T u v := by
  let c : InnerProductSpace.Core 𝕜 V :=
    { inner := twistedForm T
      conj_inner_symm := fun u v => by
        calc
          starRingEnd 𝕜 (twistedForm T v u)
            = starRingEnd 𝕜 (inner 𝕜 (T v) u) := rfl
          _ = inner 𝕜 u (T v) := inner_conj_symm u (T v)
          _ = inner 𝕜 (T u) v := (h_symm u v).symm
          _ = twistedForm T u v := rfl
      re_inner_nonneg := fun v => h_pos v
      definite := fun v hv => by
        have h_re : RCLike.re (inner 𝕜 (T v) v) = 0 := by
          change RCLike.re (twistedForm T v v) = 0
          rw [hv, map_zero]
        have h_all : ∀ w : V, inner 𝕜 (T v) w = 0 :=
          positive_inner_eq_zero_of_self_eq_zero T h_symm h_pos v h_re
        have h_Tv : T v = 0 := by
          exact inner_self_eq_zero.mp (h_all (T v))
        exact h_bij.1 (h_Tv.trans (map_zero T).symm)
      add_left := fun u₁ u₂ v => by
        simp [twistedForm, map_add, inner_add_left]
      smul_left := fun u v r => by
        simp [twistedForm, map_smul, inner_smul_left] }
  exact ⟨c, fun _ _ => rfl⟩

/--
Part (a): `twistedForm T` is an inner product on `V` if and only if `T` is symmetric,
positive semidefinite, and bijective (invertible).
-/
theorem characterization_part_a (T : V →ₗ[𝕜] V) :
    (∃ c : InnerProductSpace.Core 𝕜 V, ∀ u v : V, c.inner u v = twistedForm T u v) ↔
      T.IsSymmetric ∧
      (∀ v : V, 0 ≤ RCLike.re (inner 𝕜 (T v) v)) ∧
      Function.Bijective T :=
  ⟨characterization_part_a_forward T, fun ⟨hs, hp, hb⟩ =>
    characterization_part_a_reverse T hs hp hb⟩

/--
Part (b): every inner product on a finite-dimensional inner product space `V` is of the form
`twistedForm T` for some symmetric, positive semidefinite, bijective linear operator `T`.
-/
theorem characterization_part_b
    (c : InnerProductSpace.Core 𝕜 V) :
    ∃ T : V →ₗ[𝕜] V,
      T.IsSymmetric ∧
      (∀ v : V, 0 ≤ RCLike.re (inner 𝕜 (T v) v)) ∧
      Function.Bijective T ∧
      (∀ u v : V, twistedForm T u v = c.inner u v) := by
  have : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  -- Milestone 1: For each `u : V`, represent the linear functional `v ↦ c.inner u v`
  -- via the Riesz representation isomorphism `InnerProductSpace.toDual 𝕜 V`.
  let φ : V → (V →L[𝕜] 𝕜) := fun u =>
    let f : V →ₗ[𝕜] 𝕜 :=
      { toFun := fun v => c.inner u v
        map_add' := fun v₁ v₂ => by
          have h1 : c.inner u (v₁ + v₂) = starRingEnd 𝕜 (c.inner (v₁ + v₂) u) :=
            (c.conj_inner_symm u (v₁ + v₂)).symm
          rw [h1, c.add_left, map_add, c.conj_inner_symm, c.conj_inner_symm]
        map_smul' := fun r v => by
          have h1 : c.inner u (r • v) = starRingEnd 𝕜 (c.inner (r • v) u) :=
            (c.conj_inner_symm u (r • v)).symm
          rw [h1, c.smul_left, map_mul, starRingEnd_self_apply, c.conj_inner_symm]
          simp }
    f.toContinuousLinearMap
  let Tfun : V → V := fun u => (InnerProductSpace.toDual 𝕜 V).symm (φ u)
  -- Milestone 2: Verify the defining identity `⟨Tfun u, v⟩ = c.inner u v`.
  have h_repr : ∀ u v : V, inner 𝕜 (Tfun u) v = c.inner u v := by
    intro u v
    exact InnerProductSpace.toDual_symm_apply (𝕜 := 𝕜) (E := V) (x := v) (y := φ u)
  -- Milestone 3: Verify linearity of `Tfun`.
  let T : V →ₗ[𝕜] V :=
    { toFun := Tfun
      map_add' := fun u₁ u₂ => by
        apply ext_inner_right 𝕜
        intro v
        rw [h_repr, inner_add_left, h_repr, h_repr, c.add_left]
      map_smul' := fun r u => by
        apply ext_inner_right 𝕜
        intro v
        rw [h_repr, inner_smul_left, h_repr, c.smul_left]
        rfl }
  have h_twisted : ∀ u v : V, c.inner u v = twistedForm T u v := by
    intro u v
    exact (h_repr u v).symm
  -- Milestone 4: Apply Part (a) to conclude positivity, symmetry, and bijectivity of `T`.
  obtain ⟨h_symm, h_pos, h_bij⟩ := characterization_part_a_forward T ⟨c, h_twisted⟩
  exact ⟨T, h_symm, h_pos, h_bij, fun u v => (h_twisted u v).symm⟩

end MainTheorem

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `characterization_part_a` and `characterization_part_b`
are jointly satisfiable on the nontrivial space `EuclideanSpace ℝ (Fin 2)` by the
positive invertible diagonal operator `T(x₁, x₂) = (2 x₁, 3 x₂)`.
-/
lemma characterization_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      T.IsSymmetric ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), 0 ≤ RCLike.re (inner ℝ (T v) v)) ∧
      Function.Bijective T ∧
      (∃ x : EuclideanSpace ℝ (Fin 2), x ≠ 0) ∧
      (∃ c : InnerProductSpace.Core ℝ (EuclideanSpace ℝ (Fin 2)),
        ∀ u v, c.inner u v = twistedForm T u v) := by
  let scale : Fin 2 → ℝ := fun i => if i = 0 then 2 else 3
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 (fun i => scale i * x i)
      map_add' := fun x y => by
        ext i
        simp [mul_add]
      map_smul' := fun r x => by
        ext i
        simp [mul_left_comm] }
  have h_symm : T.IsSymmetric := by
    intro u v
    simp [T, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, scale]
    ring
  have h_pos : ∀ v : EuclideanSpace ℝ (Fin 2), 0 ≤ RCLike.re (inner ℝ (T v) v) := by
    intro v
    simp [T, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, scale]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have h_inj : Function.Injective T := by
    intro u v huv
    ext i
    have hi := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) => w i) huv
    fin_cases i <;> exact (by simp [T, scale] at hi; exact hi)
  have h_bij : Function.Bijective T :=
    ⟨h_inj, LinearMap.injective_iff_surjective.mp h_inj⟩
  have h_nontriv : ∃ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 := by
    refine ⟨EuclideanSpace.single 0 1, ?_⟩
    intro h
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
    simp [EuclideanSpace.single] at h0
  exact ⟨T, h_symm, h_pos, h_bij, h_nontriv,
    characterization_part_a_reverse T h_symm h_pos h_bij⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.twisted_form_id_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twisted_form_id_bridge

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.characterization_part_a_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms characterization_part_a_forward

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.characterization_part_a_reverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms characterization_part_a_reverse

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.characterization_part_a' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms characterization_part_a

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.characterization_part_b' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms characterization_part_b

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.characterization_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms characterization_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3
