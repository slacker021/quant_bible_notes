-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 2 - Derivatives and Algebraic Operations
# Target: Conservation of Total Mechanical Energy in Gravitational Systems
# Markdown Proof: [[Proof of Conservation of Total Mechanical Energy in Gravitational Systems]]
# Primary Source: Quant Bible Real Analysis 1, Module 5, Chapter 2
# Signature Fidelity Note: Every premise mirrors the Markdown statement block:
  `n : ℕ` with `hn : 2 ≤ n` represents $n \ge 2$ point masses in $\mathbb{R}^3$,
  `m : Fin n → ℝ` with `hm : ∀ i, 0 < m i` represents constant positive masses,
  `G : ℝ` with `hG : 0 < G` represents the gravitational constant,
  `I : Set ℝ` with `h_open : IsOpen I` (and `h_conn : IsPreconnected I` for constancy)
  models an open time interval $I \subseteq \mathbb{R}$,
  `r, v, a : Fin n → ℝ → Fin 3 → ℝ` represent position, velocity, and acceleration curves
  with componentwise derivatives `h_vel` and `h_acc`,
  `h_no_coll` expresses $\vec{r}_i(t) \neq \vec{r}_j(t)$ for $i \neq j$,
  and `h_newton` expresses Newton's gravitational equations of motion.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2

-- Zone 3: Supporting Definitions
/-- Euclidean dot product in `ℝ³`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  ∑ k : Fin 3, u k * v k

/-- Euclidean norm in `ℝ³`. -/
noncomputable def norm3 (u : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (dot3 u u)

/-- Total kinetic energy of an N-body system. -/
noncomputable def kineticEnergy {n : ℕ} (m : Fin n → ℝ) (v : Fin n → ℝ → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, m i * dot3 (v i t) (v i t)

/-- Total Newtonian gravitational potential energy of an N-body system. -/
noncomputable def potentialEnergy {n : ℕ} (G : ℝ) (m : Fin n → ℝ)
    (r : Fin n → ℝ → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * G * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (m i * m j) / norm3 (r i t - r j t)

/-- Total mechanical energy `E(t) = K(t) + U(t)` of an N-body gravitational system. -/
noncomputable def totalEnergy {n : ℕ} (G : ℝ) (m : Fin n → ℝ)
    (r v : Fin n → ℝ → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  kineticEnergy m v t + potentialEnergy G m r t

-- Zone 4: Helper Lemmas
private lemma dot3_comm (u v : Fin 3 → ℝ) : dot3 u v = dot3 v u := by
  simp only [dot3, mul_comm]

private lemma dot3_neg_left (u v : Fin 3 → ℝ) : dot3 (-u) v = -dot3 u v := by
  simp only [dot3, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private lemma dot3_sub_right (u v w : Fin 3 → ℝ) :
    dot3 u (v - w) = dot3 u v - dot3 u w := by
  simp only [dot3, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma dot3_self_pos_of_ne_zero {u : Fin 3 → ℝ} (hu : u ≠ 0) : 0 < dot3 u u := by
  have h_exists : ∃ k : Fin 3, u k ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  rcases h_exists with ⟨k₀, hk₀⟩
  have h_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ u k * u k :=
    fun k _ => mul_self_nonneg (u k)
  have h_pos : 0 < u k₀ * u k₀ := mul_self_pos.mpr hk₀
  exact Finset.sum_pos' h_nonneg ⟨k₀, Finset.mem_univ k₀, h_pos⟩

private lemma norm3_neg (u : Fin 3 → ℝ) : norm3 (-u) = norm3 u := by
  simp only [norm3, dot3, Pi.neg_apply, neg_mul_neg]

private lemma hasDerivAt_dot3 {u v : ℝ → Fin 3 → ℝ} {du dv : Fin 3 → ℝ} {t : ℝ}
    (hu : ∀ k : Fin 3, HasDerivAt (fun s => u s k) (du k) t)
    (hv : ∀ k : Fin 3, HasDerivAt (fun s => v s k) (dv k) t) :
    HasDerivAt (fun s => dot3 (u s) (v s)) (dot3 du (v t) + dot3 (u t) dv) t := by
  unfold dot3
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hu k).mul (hv k)

private lemma hasDerivAt_inv_norm3 {u : ℝ → Fin 3 → ℝ} {du : Fin 3 → ℝ} {t : ℝ}
    (hu : ∀ k : Fin 3, HasDerivAt (fun s => u s k) (du k) t)
    (hne : u t ≠ 0) :
    HasDerivAt (fun s => (norm3 (u s))⁻¹) (-(dot3 (u t) du) / (norm3 (u t)) ^ 3) t := by
  have hg_pos : 0 < dot3 (u t) (u t) := dot3_self_pos_of_ne_zero hne
  have hg_ne : dot3 (u t) (u t) ≠ 0 := ne_of_gt hg_pos
  have hr_pos : 0 < norm3 (u t) := Real.sqrt_pos.mpr hg_pos
  have hr_ne : norm3 (u t) ≠ 0 := ne_of_gt hr_pos
  have hg : HasDerivAt (fun s => dot3 (u s) (u s)) (2 * dot3 (u t) du) t := by
    have h := hasDerivAt_dot3 hu hu
    have heq : dot3 du (u t) + dot3 (u t) du = 2 * dot3 (u t) du := by
      rw [dot3_comm du (u t)]; ring
    rwa [heq] at h
  have hsqrt : HasDerivAt (fun s => norm3 (u s)) (dot3 (u t) du / norm3 (u t)) t := by
    have h := hg.sqrt hg_ne
    have heq : (2 * dot3 (u t) du) / (2 * Real.sqrt (dot3 (u t) (u t))) =
        dot3 (u t) du / norm3 (u t) := by
      unfold norm3; field_simp
    rwa [heq] at h
  have hinv := hsqrt.inv hr_ne
  have heq : -(dot3 (u t) du / norm3 (u t)) / (norm3 (u t)) ^ 2 =
      -(dot3 (u t) du) / (norm3 (u t)) ^ 3 := by
    field_simp
  rwa [heq] at hinv

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
For an N-body gravitational system (`n ≥ 2`) with constant positive masses `m_i > 0`,
gravitational constant `G > 0`, and non-colliding twice-differentiable trajectories on
an open interval `I`, the total mechanical energy `E(t) = K(t) + U(t)` satisfies
`dE/dt = 0` at every `t ∈ I`.
-/
theorem conservation_of_mechanical_energy_deriv_zero
    {n : ℕ}
    (_hn : 2 ≤ n)
    (I : Set ℝ)
    (_h_open : IsOpen I)
    (G : ℝ)
    (_hG : 0 < G)
    (m : Fin n → ℝ)
    (_hm : ∀ i, 0 < m i)
    (r v a : Fin n → ℝ → Fin 3 → ℝ)
    (h_vel : ∀ i, ∀ t ∈ I, ∀ k : Fin 3, HasDerivAt (fun s => r i s k) (v i t k) t)
    (h_acc : ∀ i, ∀ t ∈ I, ∀ k : Fin 3, HasDerivAt (fun s => v i s k) (a i t k) t)
    (h_no_coll : ∀ i j, i ≠ j → ∀ t ∈ I, r i t ≠ r j t)
    (h_newton : ∀ i, ∀ t ∈ I, ∀ k : Fin 3,
      m i * a i t k = -G * ∑ j ∈ Finset.univ.erase i,
        (m i * m j) / (norm3 (r i t - r j t)) ^ 3 * (r i t k - r j t k)) :
    ∀ t ∈ I, HasDerivAt (totalEnergy G m r v) 0 t := by
  intro t ht
  -- Step 1: Derivative of kinetic energy K(t)
  have hK : HasDerivAt (kineticEnergy m v)
      (-G * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (m i * m j) / (norm3 (r i t - r j t)) ^ 3 * dot3 (r i t - r j t) (v i t)) t := by
    have h_sum : HasDerivAt
        (fun s => ∑ i : Fin n, m i * dot3 (v i s) (v i s))
        (∑ i : Fin n, m i * (2 * dot3 (v i t) (a i t))) t :=
      HasDerivAt.fun_sum fun i _ => by
        have hd := hasDerivAt_dot3 (h_acc i t ht) (h_acc i t ht)
        have heq : dot3 (a i t) (v i t) + dot3 (v i t) (a i t) = 2 * dot3 (v i t) (a i t) := by
          rw [dot3_comm (a i t) (v i t)]; ring
        rw [heq] at hd
        exact hd.const_mul (m i)
    have hK_raw : HasDerivAt (kineticEnergy m v)
        ((1 / 2 : ℝ) * ∑ i : Fin n, m i * (2 * dot3 (v i t) (a i t))) t :=
      h_sum.const_mul (1 / 2 : ℝ)
    have h_val : (1 / 2 : ℝ) * ∑ i : Fin n, m i * (2 * dot3 (v i t) (a i t)) =
        -G * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          (m i * m j) / (norm3 (r i t - r j t)) ^ 3 * dot3 (r i t - r j t) (v i t) := by
      have h1 : (1 / 2 : ℝ) * ∑ i : Fin n, m i * (2 * dot3 (v i t) (a i t)) =
          ∑ i : Fin n, ∑ k : Fin 3, v i t k * (m i * a i t k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold dot3
        rw [show (1 / 2 : ℝ) * (m i * (2 * ∑ k : Fin 3, v i t k * a i t k)) =
            m i * ∑ k : Fin 3, v i t k * a i t k by ring]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1]
      have h2 : ∑ i : Fin n, ∑ k : Fin 3, v i t k * (m i * a i t k) =
          ∑ i : Fin n, ∑ k : Fin 3, v i t k * (-G * ∑ j ∈ Finset.univ.erase i,
            (m i * m j) / (norm3 (r i t - r j t)) ^ 3 * (r i t k - r j t k)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        rw [h_newton i t ht k]
      rw [h2]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.univ.erase i)]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold dot3
      simp_rw [Pi.sub_apply]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rwa [h_val] at hK_raw
  -- Step 2: Derivative of potential energy U(t)
  have hU : HasDerivAt (potentialEnergy G m r)
      (G * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (m i * m j) / (norm3 (r i t - r j t)) ^ 3 * dot3 (r i t - r j t) (v i t)) t := by
    have h_inner : ∀ i : Fin n, HasDerivAt
        (fun s => ∑ j ∈ Finset.univ.erase i, (m i * m j) / norm3 (r i s - r j s))
        (∑ j ∈ Finset.univ.erase i, (m i * m j) *
          (-(dot3 (r i t - r j t) (v i t - v j t)) / (norm3 (r i t - r j t)) ^ 3)) t := by
      intro i
      refine HasDerivAt.fun_sum fun j hj => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hne : r i t - r j t ≠ 0 := sub_ne_zero.mpr (h_no_coll i j hij t ht)
      have hdiff : ∀ k : Fin 3, HasDerivAt (fun s => (r i s - r j s) k) ((v i t - v j t) k) t :=
        fun k => (h_vel i t ht k).sub (h_vel j t ht k)
      have hinv := hasDerivAt_inv_norm3 hdiff hne
      simpa only [div_eq_mul_inv] using hinv.const_mul (m i * m j)
    have h_sum : HasDerivAt
        (fun s => ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (m i * m j) / norm3 (r i s - r j s))
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (m i * m j) *
          (-(dot3 (r i t - r j t) (v i t - v j t)) / (norm3 (r i t - r j t)) ^ 3)) t :=
      HasDerivAt.fun_sum fun i _ => h_inner i
    have hU_raw : HasDerivAt (potentialEnergy G m r)
        (-(1 / 2 : ℝ) * G * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (m i * m j) *
          (-(dot3 (r i t - r j t) (v i t - v j t)) / (norm3 (r i t - r j t)) ^ 3)) t :=
      h_sum.const_mul (-(1 / 2 : ℝ) * G)
    -- Index swap symmetry on the double sum
    let F : Fin n → Fin n → ℝ := fun i j =>
      (m i * m j) / (norm3 (r i t - r j t)) ^ 3 * dot3 (r i t - r j t) (v i t)
    have h_swap :
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          (m i * m j) / (norm3 (r i t - r j t)) ^ 3 * dot3 (r i t - r j t) (v j t) =
        -∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F i j := by
      have h_eq1 :
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            (m i * m j) / (norm3 (r i t - r j t)) ^ 3 * dot3 (r i t - r j t) (v j t) =
          ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then
            (m i * m j) / (norm3 (r i t - r j t)) ^ 3 * dot3 (r i t - r j t) (v j t) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j; simp [ne_comm]
      have h_eq2 :
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F i j =
          ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then F i j else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j; simp [ne_comm]
      rw [h_eq1, h_eq2, Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · simp [hij]
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ne_eq, not_false_eq_true, ↓reduceIte, F]
        have hr_symm : norm3 (r j t - r i t) = norm3 (r i t - r j t) := by
          rw [show r j t - r i t = -(r i t - r j t) by abel, norm3_neg]
        have hd_symm : dot3 (r j t - r i t) (v i t) = -dot3 (r i t - r j t) (v i t) := by
          rw [show r j t - r i t = -(r i t - r j t) by abel, dot3_neg_left]
        rw [hr_symm, hd_symm]
        ring
    have h_val :
        -(1 / 2 : ℝ) * G * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (m i * m j) *
          (-(dot3 (r i t - r j t) (v i t - v j t)) / (norm3 (r i t - r j t)) ^ 3) =
        G * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F i j := by
      have h_split :
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (m i * m j) *
            (-(dot3 (r i t - r j t) (v i t - v j t)) / (norm3 (r i t - r j t)) ^ 3) =
          -(∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F i j) +
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              (m i * m j) / (norm3 (r i t - r j t)) ^ 3 * dot3 (r i t - r j t) (v j t) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [dot3_sub_right]
        dsimp only [F]
        ring
      rw [h_split, h_swap]
      ring
    rwa [h_val] at hU_raw
  -- Step 3: Sum rule dE/dt = dK/dt + dU/dt = 0
  have hE : HasDerivAt (totalEnergy G m r v)
      (-G * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (m i * m j) / (norm3 (r i t - r j t)) ^ 3 * dot3 (r i t - r j t) (v i t) +
      G * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (m i * m j) / (norm3 (r i t - r j t)) ^ 3 * dot3 (r i t - r j t) (v i t)) t :=
    hK.add hU
  have hzero :
      -G * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (m i * m j) / (norm3 (r i t - r j t)) ^ 3 * dot3 (r i t - r j t) (v i t) +
      G * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (m i * m j) / (norm3 (r i t - r j t)) ^ 3 * dot3 (r i t - r j t) (v i t) = 0 := by ring
  rwa [hzero] at hE

/--
On a connected open time interval `I ⊆ ℝ`, the total mechanical energy `E(t)` of a
non-colliding N-body gravitational system is constant: `E(t₁) = E(t₂)` for all `t₁, t₂ ∈ I`.
-/
theorem conservation_of_mechanical_energy_const
    {n : ℕ}
    (hn : 2 ≤ n)
    (I : Set ℝ)
    (h_open : IsOpen I)
    (h_conn : IsPreconnected I)
    (G : ℝ)
    (hG : 0 < G)
    (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i)
    (r v a : Fin n → ℝ → Fin 3 → ℝ)
    (h_vel : ∀ i, ∀ t ∈ I, ∀ k : Fin 3, HasDerivAt (fun s => r i s k) (v i t k) t)
    (h_acc : ∀ i, ∀ t ∈ I, ∀ k : Fin 3, HasDerivAt (fun s => v i s k) (a i t k) t)
    (h_no_coll : ∀ i j, i ≠ j → ∀ t ∈ I, r i t ≠ r j t)
    (h_newton : ∀ i, ∀ t ∈ I, ∀ k : Fin 3,
      m i * a i t k = -G * ∑ j ∈ Finset.univ.erase i,
        (m i * m j) / (norm3 (r i t - r j t)) ^ 3 * (r i t k - r j t k)) :
    ∀ t₁ ∈ I, ∀ t₂ ∈ I, totalEnergy G m r v t₁ = totalEnergy G m r v t₂ := by
  have hderiv := conservation_of_mechanical_energy_deriv_zero
    hn I h_open G hG m hm r v a h_vel h_acc h_no_coll h_newton
  have hdiff : DifferentiableOn ℝ (totalEnergy G m r v) I :=
    fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt
  have hfderiv_zero : ∀ t ∈ I, fderivWithin ℝ (totalEnergy G m r v) I t = 0 := by
    intro t ht
    have hf : HasFDerivWithinAt (totalEnergy G m r v) (0 : ℝ →L[ℝ] ℝ) I t := by
      simpa using (hderiv t ht).hasDerivWithinAt.hasFDerivWithinAt
    exact hf.fderivWithin (h_open.uniqueDiffOn t ht)
  have hconv : Convex ℝ I := (isPreconnected_iff_ordConnected.mp h_conn).convex
  intro t₁ ht₁ t₂ ht₂
  exact hconv.is_const_of_fderivWithin_eq_zero hdiff hfderiv_zero ht₁ ht₂

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
private lemma hasDerivAt_half (t : ℝ) : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := by
  simpa [one_div] using (hasDerivAt_id t).div_const (2 : ℝ)

private lemma hasDerivAt_cos_half (t : ℝ) :
    HasDerivAt (fun s => Real.cos (s / 2)) (-(1 / 2) * Real.sin (t / 2)) t := by
  have h := (Real.hasDerivAt_cos (t / 2)).comp t (hasDerivAt_half t)
  exact (show HasDerivAt (fun s => Real.cos (s / 2)) (-Real.sin (t / 2) * (1 / 2)) t from h) |>
    fun h' => by convert h' using 1; ring

private lemma hasDerivAt_sin_half (t : ℝ) :
    HasDerivAt (fun s => Real.sin (s / 2)) ((1 / 2) * Real.cos (t / 2)) t := by
  have h := (Real.hasDerivAt_sin (t / 2)).comp t (hasDerivAt_half t)
  exact (show HasDerivAt (fun s => Real.sin (s / 2)) (Real.cos (t / 2) * (1 / 2)) t from h) |>
    fun h' => by convert h' using 1; ring

/--
Certifies that all premises of `conservation_of_mechanical_energy_const` are jointly
satisfiable by a concrete non-static 2-body circular orbit with `G = 1`, `m = (1, 1)`,
and angular velocity `ω = 1/2` on `I = Set.univ`.
-/
lemma conservation_of_mechanical_energy_witness :
    ∃ (G : ℝ) (m : Fin 2 → ℝ) (r v a : Fin 2 → ℝ → Fin 3 → ℝ),
      0 < G ∧
      (∀ i, 0 < m i) ∧
      (∀ i, ∀ t ∈ (Set.univ : Set ℝ), ∀ k : Fin 3, HasDerivAt (fun s => r i s k) (v i t k) t) ∧
      (∀ i, ∀ t ∈ (Set.univ : Set ℝ), ∀ k : Fin 3, HasDerivAt (fun s => v i s k) (a i t k) t) ∧
      (∀ i j, i ≠ j → ∀ t ∈ (Set.univ : Set ℝ), r i t ≠ r j t) ∧
      (∀ i, ∀ t ∈ (Set.univ : Set ℝ), ∀ k : Fin 3,
        m i * a i t k = -G * ∑ j ∈ Finset.univ.erase i,
          (m i * m j) / (norm3 (r i t - r j t)) ^ 3 * (r i t k - r j t k)) ∧
      v 0 0 ≠ 0 := by
  let r : Fin 2 → ℝ → Fin 3 → ℝ := fun i t k =>
    let sgn : ℝ := if i = 0 then 1 else -1
    if k = 0 then sgn * Real.cos (t / 2)
    else if k = 1 then sgn * Real.sin (t / 2)
    else 0
  let v : Fin 2 → ℝ → Fin 3 → ℝ := fun i t k =>
    let sgn : ℝ := if i = 0 then 1 else -1
    if k = 0 then sgn * (-(1 / 2) * Real.sin (t / 2))
    else if k = 1 then sgn * ((1 / 2) * Real.cos (t / 2))
    else 0
  let a : Fin 2 → ℝ → Fin 3 → ℝ := fun i t k =>
    let sgn : ℝ := if i = 0 then 1 else -1
    if k = 0 then sgn * (-(1 / 4) * Real.cos (t / 2))
    else if k = 1 then sgn * (-(1 / 4) * Real.sin (t / 2))
    else 0
  have h_dist : ∀ i j : Fin 2, i ≠ j → ∀ t : ℝ, norm3 (r i t - r j t) = 2 := by
    intro i j hij t
    have hdot : dot3 (r i t - r j t) (r i t - r j t) = 4 := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp [dot3, r, Fin.sum_univ_three]
        nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
      · simp [dot3, r, Fin.sum_univ_three]
        nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
      · exact absurd rfl hij
    unfold norm3
    rw [hdot, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨1, fun _ => 1, r, v, a, by norm_num, fun _ => by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro i t _ k
    fin_cases k
    · simpa [r, v] using (hasDerivAt_cos_half t).const_mul (if i = 0 then (1 : ℝ) else -1)
    · simpa [r, v] using (hasDerivAt_sin_half t).const_mul (if i = 0 then (1 : ℝ) else -1)
    · simpa [r, v] using hasDerivAt_const t (0 : ℝ)
  · intro i t _ k
    fin_cases k
    · have h' := ((hasDerivAt_sin_half t).const_mul (-(1 / 2 : ℝ))).const_mul
        (if i = 0 then (1 : ℝ) else -1)
      have heq : (if i = 0 then (1 : ℝ) else -1) * (-(1 / 2) * ((1 / 2) * Real.cos (t / 2))) =
          a i t 0 := by simp [a]; ring
      exact heq ▸ h'
    · have h' := ((hasDerivAt_cos_half t).const_mul (1 / 2 : ℝ)).const_mul
        (if i = 0 then (1 : ℝ) else -1)
      have heq : (if i = 0 then (1 : ℝ) else -1) * ((1 / 2) * (-(1 / 2) * Real.sin (t / 2))) =
          a i t 1 := by simp [a]; ring
      exact heq ▸ h'
    · simpa [v, a] using hasDerivAt_const t (0 : ℝ)
  · intro i j hij t _ h_eq
    have hd := h_dist i j hij t
    rw [h_eq, sub_self] at hd
    unfold norm3 dot3 at hd
    simp only [Fin.sum_univ_three, Pi.zero_apply, mul_zero, add_zero, Real.sqrt_zero] at hd
    norm_num at hd
  · intro i t _ k
    fin_cases i
    · change (1 : ℝ) * a 0 t k = -1 * ∑ j ∈ Finset.univ.erase (0 : Fin 2),
        (1 * 1) / (norm3 (r 0 t - r j t)) ^ 3 * (r 0 t k - r j t k)
      have h_erase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      rw [h_erase, Finset.sum_singleton, h_dist 0 1 (by decide) t]
      fin_cases k <;> simp [r, a] <;> ring
    · change (1 : ℝ) * a 1 t k = -1 * ∑ j ∈ Finset.univ.erase (1 : Fin 2),
        (1 * 1) / (norm3 (r 1 t - r j t)) ^ 3 * (r 1 t k - r j t k)
      have h_erase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      rw [h_erase, Finset.sum_singleton, h_dist 1 0 (by decide) t]
      fin_cases k <;> simp [r, a] <;> ring
  · intro h_eq
    have h1 := congr_fun h_eq 1
    simp [v] at h1

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.conservation_of_mechanical_energy_deriv_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conservation_of_mechanical_energy_deriv_zero

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.conservation_of_mechanical_energy_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conservation_of_mechanical_energy_const

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.conservation_of_mechanical_energy_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conservation_of_mechanical_energy_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2
