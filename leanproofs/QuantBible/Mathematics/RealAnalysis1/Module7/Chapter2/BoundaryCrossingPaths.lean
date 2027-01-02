import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.MetricSpace.Basic

/-!
# Volume: Mathematics / Real Analysis 1
# Chapter: Module 7 - Multivariate Functions, Limits, and Continuity / Chapter 2
# Target: Theorem: Boundary-Crossing Theorem for Paths in R^m
# Markdown Proof: [[Proof of the Boundary-Crossing Theorem for Paths in R^m]]
# Primary Source: Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): `0 < m` in
  `sphere_complement_not_path_connected` so the exterior point `(2r, 0, …, 0)` exists in `ℝᵐ`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2

open Metric Set Topology

-- Zone 3: Novel Domain Definitions and Bridge Lemmas (None required; canonical Mathlib types used)

-- Zone 4: Private Helper Lemmas
/--
A point outside the frontier of `M` lies either in `interior M` or in `interior Mᶜ`.
-/
private lemma mem_interior_or_interior_compl_of_not_mem_frontier
    {α : Type*} [TopologicalSpace α] {M : Set α} {x : α} (hx : x ∉ frontier M) :
    x ∈ interior M ∨ x ∈ interior Mᶜ := by
  by_cases h : x ∈ closure M
  · left
    by_contra hni
    exact hx ⟨h, hni⟩
  · right
    rw [mem_interior_iff_mem_nhds]
    exact Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds h) (fun y hy hyM =>
      hy (subset_closure hyM))

-- Zone 5: Primary Target Theorems
/--
**Boundary-Crossing Theorem for Paths in `ℝᵐ`.**
Let `M ⊆ ℝᵐ`, `x₀ ∈ interior M`, `x₁ ∈ interior Mᶜ`, and `α < β`.
If `Γ : ℝ → ℝᵐ` is continuous on `[α, β]` with `Γ α = x₀` and `Γ β = x₁`,
then there exists `t ∈ [α, β]` such that `Γ t ∈ frontier M`.
-/
theorem boundary_crossing_path
    {m : ℕ}
    (M : Set (EuclideanSpace ℝ (Fin m)))
    (x₀ x₁ : EuclideanSpace ℝ (Fin m))
    (α β : ℝ)
    (Γ : ℝ → EuclideanSpace ℝ (Fin m))
    (hx₀ : x₀ ∈ interior M)
    (hx₁ : x₁ ∈ interior Mᶜ)
    (hαβ : α < β)
    (hΓ : ContinuousOn Γ (Icc α β))
    (hΓα : Γ α = x₀)
    (hΓβ : Γ β = x₁) :
    ∃ t ∈ Icc α β, Γ t ∈ frontier M := by
  by_contra h_no_cross
  push Not at h_no_cross
  let A : Set ℝ := {t ∈ Icc α β | Γ t ∈ interior M}
  let B : Set ℝ := {t ∈ Icc α β | Γ t ∈ interior Mᶜ}
  have hAB_disj : ∀ t, ¬ (t ∈ A ∧ t ∈ B) := by
    rintro t ⟨⟨_, htM⟩, ⟨_, htMc⟩⟩
    exact interior_subset htMc (interior_subset htM)
  have hα_mem_A : α ∈ A := ⟨⟨le_rfl, le_of_lt hαβ⟩, hΓα.symm ▸ hx₀⟩
  have hβ_mem_B : β ∈ B := ⟨⟨le_of_lt hαβ, le_rfl⟩, hΓβ.symm ▸ hx₁⟩
  have hA_ne : A.Nonempty := ⟨α, hα_mem_A⟩
  have hA_bdd : BddAbove A := ⟨β, fun _ ht => ht.1.2⟩
  set s : ℝ := sSup A
  have hs_ge_α : α ≤ s := le_csSup hA_bdd hα_mem_A
  have hs_le_β : s ≤ β := csSup_le hA_ne fun _ ht => ht.1.2
  have hs_mem_Icc : s ∈ Icc α β := ⟨hs_ge_α, hs_le_β⟩
  have hs_or : Γ s ∈ interior M ∨ Γ s ∈ interior Mᶜ :=
    mem_interior_or_interior_compl_of_not_mem_frontier (h_no_cross s hs_mem_Icc)
  rcases hs_or with hs_int | hs_ext
  · -- Case 1: s ∈ A
    have hs_mem_A : s ∈ A := ⟨hs_mem_Icc, hs_int⟩
    have hs_lt_β : s < β := lt_of_le_of_ne hs_le_β (fun h => hAB_disj β ⟨h ▸ hs_mem_A, hβ_mem_B⟩)
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp isOpen_interior (Γ s) hs_int
    have hcont_at : ContinuousWithinAt Γ (Icc α β) s := hΓ s hs_mem_Icc
    rw [Metric.continuousWithinAt_iff] at hcont_at
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont_at ε hε_pos
    let t₁ : ℝ := min β (s + δ / 2)
    have ht₁_gt_s : s < t₁ := lt_min hs_lt_β (by linarith)
    have ht₁_Icc : t₁ ∈ Icc α β := ⟨le_trans hs_ge_α (le_of_lt ht₁_gt_s), min_le_left _ _⟩
    have ht₁_dist : dist t₁ s < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt_s)]
      have : t₁ ≤ s + δ / 2 := min_le_right _ _
      linarith
    have ht₁_in_ball : Γ t₁ ∈ Metric.ball (Γ s) ε := hδ ht₁_Icc ht₁_dist
    have ht₁_mem_A : t₁ ∈ A := ⟨ht₁_Icc, hε_sub ht₁_in_ball⟩
    have ht₁_le_s : t₁ ≤ s := le_csSup hA_bdd ht₁_mem_A
    linarith
  · -- Case 2: s ∈ B
    have hs_mem_B : s ∈ B := ⟨hs_mem_Icc, hs_ext⟩
    have hα_lt_s : α < s := lt_of_le_of_ne hs_ge_α (fun h => hAB_disj α ⟨hα_mem_A, h ▸ hs_mem_B⟩)
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp isOpen_interior (Γ s) hs_ext
    have hcont_at : ContinuousWithinAt Γ (Icc α β) s := hΓ s hs_mem_Icc
    rw [Metric.continuousWithinAt_iff] at hcont_at
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont_at ε hε_pos
    have hub : ∀ t ∈ A, t ≤ max α (s - δ) := by
      intro t htA
      by_contra hgt
      push Not at hgt
      have ht_le_s : t ≤ s := le_csSup hA_bdd htA
      have ht_gt_sδ : s - δ < t := lt_of_le_of_lt (le_max_right _ _) hgt
      have ht_dist : dist t s < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht_le_s)]
        linarith
      have ht_in_ball : Γ t ∈ Metric.ball (Γ s) ε := hδ htA.1 ht_dist
      have ht_mem_B : t ∈ B := ⟨htA.1, hε_sub ht_in_ball⟩
      exact hAB_disj t ⟨htA, ht_mem_B⟩
    have hs_le_max : s ≤ max α (s - δ) := csSup_le hA_ne hub
    have hmax_lt_s : max α (s - δ) < s := max_lt hα_lt_s (by linarith)
    linarith

/--
**Corollary:** For `m ≥ 1` and `r > 0`, the complement `ℝᵐ \ S(0; r)` of the sphere
of radius `r` centered at `0` is not path-connected.
-/
theorem sphere_complement_not_path_connected
    {m : ℕ} (hm : 0 < m) (r : ℝ) (hr : 0 < r) :
    ¬ IsPathConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) r)ᶜ := by
  intro hpc
  let M : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 r
  let x₀ : EuclideanSpace ℝ (Fin m) := 0
  let i₀ : Fin m := ⟨0, hm⟩
  let x₁ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i₀ (2 * r)
  have hx₀_dist : dist x₀ 0 = 0 := dist_self 0
  have hx₀_compl : x₀ ∈ (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) r)ᶜ := by
    rw [Set.mem_compl_iff, Metric.mem_sphere, hx₀_dist]
    exact ne_of_lt hr
  have hx₁_norm : ‖x₁‖ = 2 * r := by
    rw [show x₁ = EuclideanSpace.single i₀ (2 * r) from rfl, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < 2 * r)]
  have hx₁_dist : dist x₁ 0 = 2 * r := by
    simpa [dist_zero_right] using hx₁_norm
  have hx₁_compl : x₁ ∈ (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) r)ᶜ := by
    rw [Set.mem_compl_iff, Metric.mem_sphere, hx₁_dist]
    exact ne_of_gt (by linarith : r < 2 * r)
  have hx₀_int : x₀ ∈ interior M := by
    rw [Metric.isOpen_ball.interior_eq]
    exact Metric.mem_ball_self hr
  have hx₁_ext : x₁ ∈ interior Mᶜ := by
    have hE_open : IsOpen {x : EuclideanSpace ℝ (Fin m) | r < dist x 0} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hE_sub : {x : EuclideanSpace ℝ (Fin m) | r < dist x 0} ⊆ Mᶜ := by
      intro x hx hxM
      have h1 : dist x 0 < r := hxM
      have h2 : r < dist x 0 := hx
      linarith
    have hx₁_E : x₁ ∈ {x : EuclideanSpace ℝ (Fin m) | r < dist x 0} := by
      change r < dist x₁ 0
      linarith [hx₁_dist]
    exact interior_maximal hE_sub hE_open hx₁_E
  obtain ⟨γ, hγ_mem⟩ := hpc.joinedIn x₀ hx₀_compl x₁ hx₁_compl
  let Γ : ℝ → EuclideanSpace ℝ (Fin m) := fun t => γ (Set.projIcc (0 : ℝ) 1 zero_le_one t)
  have hΓ_cont : ContinuousOn Γ (Icc 0 1) :=
    (γ.continuous.comp continuous_projIcc).continuousOn
  have hΓ0 : Γ 0 = x₀ := by
    simp [Γ, Set.projIcc_left]
  have hΓ1 : Γ 1 = x₁ := by
    simp [Γ, Set.projIcc_right]
  obtain ⟨t, ht_Icc, ht_fr⟩ :=
    boundary_crossing_path M x₀ x₁ 0 1 Γ hx₀_int hx₁_ext zero_lt_one hΓ_cont hΓ0 hΓ1
  have ht_sphere : Γ t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) r := by
    have h_cl : Γ t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r :=
      Metric.closure_ball_subset_closedBall ht_fr.1
    have h_not_ball : Γ t ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r := by
      simpa [M, Metric.isOpen_ball.interior_eq] using ht_fr.2
    rw [Metric.mem_sphere]
    exact le_antisymm h_cl (le_of_not_gt h_not_ball)
  have ht_compl : Γ t ∈ (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) r)ᶜ := by
    have h_eq : Γ t = γ ⟨t, ht_Icc⟩ := by
      simp [Γ, Set.projIcc_of_mem zero_le_one ht_Icc]
    rw [h_eq]
    exact hγ_mem ⟨t, ht_Icc⟩
  exact ht_compl ht_sphere

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `boundary_crossing_path` are simultaneously satisfiable
in `ℝ¹` using the unit ball `B(0; 1)` and the linear path `Γ(t) = (2t)` on `[0, 1]`.
-/
lemma boundary_crossing_path_nonvacuity :
    ∃ (M : Set (EuclideanSpace ℝ (Fin 1)))
      (x₀ x₁ : EuclideanSpace ℝ (Fin 1))
      (α β : ℝ)
      (Γ : ℝ → EuclideanSpace ℝ (Fin 1)),
      x₀ ∈ interior M ∧ x₁ ∈ interior Mᶜ ∧ α < β ∧
      ContinuousOn Γ (Icc α β) ∧ Γ α = x₀ ∧ Γ β = x₁ ∧
      ∃ t ∈ Icc α β, Γ t ∈ frontier M := by
  let M : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (2 : ℝ)
  let Γ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t => EuclideanSpace.single 0 (2 * t)
  have hx₀ : x₀ ∈ interior M := by
    rw [Metric.isOpen_ball.interior_eq]
    exact Metric.mem_ball_self one_pos
  have hx₁ : x₁ ∈ interior Mᶜ := by
    have hE_open : IsOpen {x : EuclideanSpace ℝ (Fin 1) | 1 < dist x 0} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hE_sub : {x : EuclideanSpace ℝ (Fin 1) | 1 < dist x 0} ⊆ Mᶜ := by
      intro x hx hxM
      have h1 : dist x 0 < 1 := hxM
      have h2 : 1 < dist x 0 := hx
      linarith
    have hx₁_E : x₁ ∈ {x : EuclideanSpace ℝ (Fin 1) | 1 < dist x 0} := by
      change 1 < dist x₁ 0
      have : dist x₁ 0 = 2 := by
        rw [dist_zero_right, show x₁ = EuclideanSpace.single 0 (2 : ℝ) from rfl, PiLp.norm_single]
        norm_num
      linarith
    exact interior_maximal hE_sub hE_open hx₁_E
  have hΓ : ContinuousOn Γ (Icc 0 1) := by
    have hcont : Continuous Γ := by
      have hlin : Continuous (fun t : ℝ => (2 * t) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
        (continuous_const.mul continuous_id).smul continuous_const
      convert hlin using 1
      ext t i
      fin_cases i
      simp [Γ]
    exact hcont.continuousOn
  have hΓ0 : Γ 0 = x₀ := by
    ext i; fin_cases i; simp [Γ, x₀]
  have hΓ1 : Γ 1 = x₁ := by
    ext i; fin_cases i; simp [Γ, x₁]
  have hcross := boundary_crossing_path M x₀ x₁ 0 1 Γ hx₀ hx₁ zero_lt_one hΓ hΓ0 hΓ1
  exact ⟨M, x₀, x₁, 0, 1, Γ, hx₀, hx₁, zero_lt_one, hΓ, hΓ0, hΓ1, hcross⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.boundary_crossing_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundary_crossing_path

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.sphere_complement_not_path_connected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphere_complement_not_path_connected

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2
