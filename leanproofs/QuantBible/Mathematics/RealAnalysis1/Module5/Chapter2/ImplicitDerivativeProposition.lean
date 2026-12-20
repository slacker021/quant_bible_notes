-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Order.IntermediateValue

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 2 - The Algebra of Derivatives
# Target: Proposition: The Implicit Derivative Proposition
# Markdown Proof: [[Proof of The Implicit Derivative Proposition]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
  Theorem 5.5 and Exercise 5.2 (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the patched Markdown statement block 1-to-1:
  `U : Set ℝ` is an open neighborhood of `t₀ : ℝ` (`hU_open : IsOpen U`, `ht₀ : t₀ ∈ U`),
  `x y : ℝ → ℝ` are differentiable at `t₀` (`hx_deriv : HasDerivAt x x' t₀`,
  `hy_deriv : HasDerivAt y y' t₀`), `x` is continuous and strictly monotone on `U`
  (`hx_cont : ContinuousOn x U`, `hx_mono : StrictMonoOn x U ∨ StrictAntiOn x U`),
  and `hx'_ne : x' ≠ 0`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2

-- Zone 3: Supporting Helper Lemma (Open Image and Continuous Inverse on U)
private lemma strictMono_image_nhds_and_continuousAt
    {U : Set ℝ} {x : ℝ → ℝ} {u : ℝ}
    (hU_open : IsOpen U)
    (hu : u ∈ U)
    (hx_cont : ContinuousOn x U)
    (hx_mono : StrictMonoOn x U) :
    x '' U ∈ nhds (x u) ∧ ContinuousAt (Function.invFunOn x U) (x u) := by
  have h_ball : ∃ r > 0, Metric.ball u r ⊆ U := Metric.isOpen_iff.mp hU_open u hu
  obtain ⟨r, hr_pos, hr_sub⟩ := h_ball
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hIcc_sub : Set.Icc (u - δ) (u + δ) ⊆ U := by
    intro s hs
    apply hr_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hδ_eq : δ = r / 2 := rfl
    constructor <;> linarith [hs.1, hs.2, hδ_eq]
  have h_le : u - δ ≤ u + δ := by linarith
  have h_left_mem : u - δ ∈ U := hIcc_sub ⟨le_rfl, h_le⟩
  have h_right_mem : u + δ ∈ U := hIcc_sub ⟨h_le, le_rfl⟩
  have hx_lt_l : x (u - δ) < x u := hx_mono h_left_mem hu (by linarith)
  have hx_lt_r : x u < x (u + δ) := hx_mono hu h_right_mem (by linarith)
  have h_Ioo_sub : Set.Ioo (x (u - δ)) (x (u + δ)) ⊆ x '' Set.Icc (u - δ) (u + δ) := by
    intro v hv
    have h_ivt : Set.Icc (x (u - δ)) (x (u + δ)) ⊆ x '' Set.Icc (u - δ) (u + δ) :=
      intermediate_value_Icc h_le (hx_cont.mono hIcc_sub)
    exact h_ivt ⟨hv.1.le, hv.2.le⟩
  have h_nhds : x '' U ∈ nhds (x u) := by
    apply Filter.mem_of_superset (IsOpen.mem_nhds isOpen_Ioo ⟨hx_lt_l, hx_lt_r⟩)
    exact h_Ioo_sub.trans (Set.image_mono hIcc_sub)
  have h_inj : Set.InjOn x U := hx_mono.injOn
  have h_cont_at : ContinuousAt (Function.invFunOn x U) (x u) := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let η : ℝ := min δ (ε / 2)
    have hη_pos : 0 < η := lt_min hδ_pos (half_pos hε)
    have hη_le_δ : η ≤ δ := min_le_left _ _
    have hη_lt_ε : η < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
    have hl_mem : u - η ∈ U := hIcc_sub ⟨by linarith, by linarith⟩
    have hr_mem : u + η ∈ U := hIcc_sub ⟨by linarith, by linarith⟩
    have hxl : x (u - η) < x u := hx_mono hl_mem hu (by linarith)
    have hxr : x u < x (u + η) := hx_mono hu hr_mem (by linarith)
    have h_inv_u : Function.invFunOn x U (x u) = u := h_inj.leftInvOn_invFunOn hu
    refine ⟨min (x u - x (u - η)) (x (u + η) - x u),
      lt_min (sub_pos.mpr hxl) (sub_pos.mpr hxr), ?_⟩
    intro v hv
    rw [Real.dist_eq, abs_lt] at hv
    have hv_l : x (u - η) < v := by linarith [min_le_left (x u - x (u - η)) (x (u + η) - x u)]
    have hv_r : v < x (u + η) := by linarith [min_le_right (x u - x (u - η)) (x (u + η) - x u)]
    have h_sub_η : Set.Icc (u - η) (u + η) ⊆ U := by
      intro s hs
      exact hIcc_sub ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h_ivt_η : Set.Icc (x (u - η)) (x (u + η)) ⊆ x '' Set.Icc (u - η) (u + η) :=
      intermediate_value_Icc (by linarith) (hx_cont.mono h_sub_η)
    obtain ⟨w, hw_mem, hw_eq⟩ := h_ivt_η ⟨hv_l.le, hv_r.le⟩
    have hw_U : w ∈ U := h_sub_η hw_mem
    have h_inv_v : Function.invFunOn x U v = w := by
      rw [← hw_eq]
      exact h_inj.leftInvOn_invFunOn hw_U
    rw [h_inv_v, h_inv_u, Real.dist_eq, abs_lt]
    constructor <;> linarith [hw_mem.1, hw_mem.2]
  exact ⟨h_nhds, h_cont_at⟩

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Proves the implicit derivative proposition: if `U ⊆ ℝ` is an open neighborhood of `t₀`,
`x` and `y` are differentiable at `t₀` with derivatives `x'` and `y'`, `x` is continuous
and strictly monotone on `U`, and `x' ≠ 0`, then there exists an inverse function
`t : ℝ → ℝ` for `x` on `U` that is continuous on `x '' U`, differentiable at `x t₀` with
derivative `x'⁻¹`, and satisfies `(y ∘ t)'(x t₀) = y' / x'`.
-/
theorem implicit_derivative_proposition
    (U : Set ℝ)
    (x y : ℝ → ℝ)
    (t₀ x' y' : ℝ)
    (hU_open : IsOpen U)
    (ht₀ : t₀ ∈ U)
    (hx_cont : ContinuousOn x U)
    (hx_mono : StrictMonoOn x U ∨ StrictAntiOn x U)
    (hx_deriv : HasDerivAt x x' t₀)
    (hy_deriv : HasDerivAt y y' t₀)
    (hx'_ne : x' ≠ 0) :
    ∃ t : ℝ → ℝ,
      t (x t₀) = t₀ ∧
      (∀ u ∈ U, t (x u) = u) ∧
      (∀ v ∈ x '' U, x (t v) = v) ∧
      ContinuousOn t (x '' U) ∧
      HasDerivAt t x'⁻¹ (x t₀) ∧
      HasDerivAt (y ∘ t) (y' / x') (x t₀) := by
  let t : ℝ → ℝ := Function.invFunOn x U
  have h_inj : Set.InjOn x U := by
    rcases hx_mono with hm | ha
    · exact hm.injOn
    · exact ha.injOn
  have h_left : ∀ u ∈ U, t (x u) = u := fun u hu => h_inj.leftInvOn_invFunOn hu
  have h_right : ∀ v ∈ x '' U, x (t v) = v := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := hv
    rw [h_left u hu]
  have h_t0 : t (x t₀) = t₀ := h_left t₀ ht₀
  have h_local : ∀ u ∈ U, x '' U ∈ nhds (x u) ∧ ContinuousAt t (x u) := by
    intro u hu
    rcases hx_mono with hm | ha
    · exact strictMono_image_nhds_and_continuousAt hU_open hu hx_cont hm
    · have hneg_mono : StrictMonoOn (fun s => -x s) U := ha.neg
      have hneg_cont : ContinuousOn (fun s => -x s) U := hx_cont.neg
      obtain ⟨h_nhds_neg, h_cont_neg⟩ :=
        strictMono_image_nhds_and_continuousAt hU_open hu hneg_cont hneg_mono
      have h_inv_eq : ∀ v, Function.invFunOn (fun s => -x s) U (-v) = t v := by
        intro v
        by_cases hv : v ∈ x '' U
        · obtain ⟨w, hw, rfl⟩ := hv
          rw [h_left w hw]
          exact hneg_mono.injOn.leftInvOn_invFunOn hw
        · have hnv : -v ∉ (fun s => -x s) '' U := by
            intro ⟨w, hw, hweq⟩
            exact hv ⟨w, hw, by linarith⟩
          simp only [Function.invFunOn, t]
          have h2 : ¬ ∃ w ∈ U, x w = v := fun h => hv h
          simp [h2]
      have h_nhds : x '' U ∈ nhds (x u) := by
        have h_pre : (fun v : ℝ => -v) ⁻¹' ((fun s => -x s) '' U) = x '' U := by
          ext v; simp only [Set.mem_preimage, Set.mem_image]
          constructor
          · rintro ⟨w, hw, hweq⟩; exact ⟨w, hw, by linarith⟩
          · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
        rw [← h_pre]
        exact (continuous_neg.continuousAt.tendsto).eventually h_nhds_neg
      have h_cont_at : ContinuousAt t (x u) := by
        have h_comp : ContinuousAt (fun v => Function.invFunOn (fun s => -x s) U (-v)) (x u) :=
          h_cont_neg.comp continuous_neg.continuousAt
        exact h_comp.congr (Filter.Eventually.of_forall h_inv_eq)
      exact ⟨h_nhds, h_cont_at⟩
  have h_cont_on : ContinuousOn t (x '' U) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact (h_local u hu).2.continuousWithinAt
  have h_nhds_t0 : x '' U ∈ nhds (x t₀) := (h_local t₀ ht₀).1
  have h_cont_t0 : ContinuousAt t (x t₀) := (h_local t₀ ht₀).2
  have h_ev_right : ∀ᶠ v in nhds (x t₀), x (t v) = v :=
    Filter.mem_of_superset h_nhds_t0 h_right
  have ht_deriv : HasDerivAt t x'⁻¹ (x t₀) := by
    apply HasDerivAt.of_local_left_inverse h_cont_t0 _ hx'_ne h_ev_right
    rwa [h_t0]
  have hy_comp_deriv : HasDerivAt (y ∘ t) (y' / x') (x t₀) := by
    rw [div_eq_mul_inv]
    exact (by rwa [h_t0] : HasDerivAt y y' (t (x t₀))).comp (x t₀) ht_deriv
  exact ⟨t, h_t0, h_left, h_right, h_cont_on, ht_deriv, hy_comp_deriv⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `implicit_derivative_proposition` are jointly satisfiable
by the concrete open set `U = Set.univ`, `x t = 2 * t + 1`, `y t = t ^ 2` at `t₀ = 1`.
-/
lemma implicit_derivative_proposition_witness :
    ∃ (U : Set ℝ) (x y : ℝ → ℝ) (t₀ x' y' : ℝ),
      IsOpen U ∧
      t₀ ∈ U ∧
      ContinuousOn x U ∧
      (StrictMonoOn x U ∨ StrictAntiOn x U) ∧
      HasDerivAt x x' t₀ ∧
      HasDerivAt y y' t₀ ∧
      x' ≠ 0 := by
  refine ⟨Set.univ, fun t => 2 * t + 1, fun t => t ^ 2, 1, 2, 2,
    isOpen_univ, Set.mem_univ 1, ?_, Or.inl ?_, ?_, ?_, by norm_num⟩
  · exact (continuous_const.mul continuous_id |>.add continuous_const).continuousOn
  · intro a _ b _ hab
    linarith
  · simpa using ((hasDerivAt_id (1 : ℝ)).const_mul 2).add_const 1
  · simpa using hasDerivAt_pow 2 (1 : ℝ)

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.implicit_derivative_proposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms implicit_derivative_proposition

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.implicit_derivative_proposition_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms implicit_derivative_proposition_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2
