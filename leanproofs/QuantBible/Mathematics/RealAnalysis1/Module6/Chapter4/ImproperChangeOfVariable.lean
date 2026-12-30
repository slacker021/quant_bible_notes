-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.Basic

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 4
# Target: Theorem: Change of Variable (Substitution) for Improper Integrals
# Markdown Proof: [[Proof of Change of Variable (Substitution) for Improper Integrals]]
# Primary Source: Vladimir A. Zorich, *Mathematical Analysis I*, 2016, Section 6.5.2,
  Change of Variable in Improper Integrals (ISBN: 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The theorem `improper_change_of_variable` treats finite singular upper endpoints
  `a < b` and `α < β` using `Set.Ico` and left-hand filters `nhdsWithin _ (Set.Iio _)`.
  The theorem `improper_change_of_variable_atTop` treats infinite upper endpoints
  `b = β = ∞` using `Set.Ici` and `Filter.atTop`. In both theorems, `φ ∈ C¹` is
  represented atomically via `φ'` with `HasDerivWithinAt` and `ContinuousOn φ'`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4

open Filter MeasureTheory Set Topology intervalIntegral

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes the finite-interval accumulation identity `G Y = F (φ Y)` from the
Chapter 3 Change of Variable Formula on `[α, Y]`.
-/
private lemma accumulation_eq_of_Icc
    (a α Y : ℝ)
    (φ φ' f : ℝ → ℝ)
    (h_αY : α < Y)
    (h_phi_a : φ α = a)
    (h_phi_Y : a ≤ φ Y)
    (h_phi_deriv : ∀ t ∈ Set.Icc α Y, HasDerivWithinAt φ (φ' t) (Set.Icc α Y) t)
    (h_phi'_cont : ContinuousOn φ' (Set.Icc α Y))
    (h_img : ∀ t ∈ Set.Icc α Y, φ t ∈ Set.Icc a (φ Y))
    (h_f_cont : ContinuousOn f (Set.Icc a (φ Y))) :
    (∫ t in α..Y, f (φ t) * φ' t) = ∫ x in a..φ Y, f x := by
  have _ : a ≤ φ Y := h_phi_Y
  have h_uIcc : Set.uIcc α Y = Set.Icc α Y := Set.uIcc_of_le (le_of_lt h_αY)
  have h_deriv_uIcc : ∀ t ∈ Set.uIcc α Y, HasDerivWithinAt φ (φ' t) (Set.uIcc α Y) t := by
    rw [h_uIcc]
    exact h_phi_deriv
  have h_phi'_cont_uIcc : ContinuousOn φ' (Set.uIcc α Y) := by
    rw [h_uIcc]
    exact h_phi'_cont
  have h_f_cont_img : ContinuousOn f (φ '' Set.uIcc α Y) := by
    refine h_f_cont.mono ?_
    rintro x ⟨t, ht, rfl⟩
    rw [h_uIcc] at ht
    exact h_img t ht
  have h_phi_cont_uIcc : ContinuousOn φ (Set.uIcc α Y) :=
    fun t ht => (h_deriv_uIcc t ht).continuousWithinAt
  have h_deriv_Ioo :
      ∀ x ∈ Set.Ioo (min α Y) (max α Y), HasDerivWithinAt φ (φ' x) (Set.Ioi x) x := by
    intro x hx
    rw [min_eq_left (le_of_lt h_αY), max_eq_right (le_of_lt h_αY)] at hx
    have h_mem : x ∈ Set.Icc α Y := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have h_nhds : Set.Icc α Y ∈ nhdsWithin x (Set.Ioi x) :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT hx.2)
        (fun y hy => ⟨le_of_lt (hx.1.trans hy.1), le_of_lt hy.2⟩)
    exact (h_phi_deriv x h_mem).mono_of_mem_nhdsWithin h_nhds
  have h_cov :
      (∫ t in α..Y, f (φ t) * φ' t) = ∫ x in φ α..φ Y, f x :=
    integral_comp_mul_deriv'' h_phi_cont_uIcc h_deriv_Ioo h_phi'_cont_uIcc h_f_cont_img
  rw [h_phi_a] at h_cov
  exact h_cov

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the Change of Variable (Substitution) Formula for improper integrals
on half-open intervals `[a, b)` and `[α, β)` with finite upper endpoints:
the improper integral of `f` on `[a, b)` converges to `L` if and only if the
transformed improper integral of `f (φ t) * φ' t` on `[α, β)` converges to `L`.
-/
theorem improper_change_of_variable
    (a b α β L : ℝ)
    (φ φ' ψ f : ℝ → ℝ)
    (h_ab : a < b)
    (h_αβ : α < β)
    (h_phi_deriv : ∀ t ∈ Set.Ico α β, HasDerivWithinAt φ (φ' t) (Set.Ico α β) t)
    (h_phi'_cont : ContinuousOn φ' (Set.Ico α β))
    (h_phi_mono : StrictMonoOn φ (Set.Ico α β))
    (h_phi_a : φ α = a)
    (h_phi_img : ∀ t ∈ Set.Ico α β, φ t ∈ Set.Ico a b)
    (h_phi_lim : Tendsto φ (nhdsWithin β (Set.Iio β)) (nhdsWithin b (Set.Iio b)))
    (h_psi_mem : ∀ x ∈ Set.Ico a b, ψ x ∈ Set.Ico α β)
    (h_psi_right_inv : ∀ x ∈ Set.Ico a b, φ (ψ x) = x)
    (h_psi_lim : Tendsto ψ (nhdsWithin b (Set.Iio b)) (nhdsWithin β (Set.Iio β)))
    (h_f_cont : ContinuousOn f (Set.Ico a b)) :
    Tendsto (fun X => ∫ x in a..X, f x) (nhdsWithin b (Set.Iio b)) (𝓝 L) ↔
      Tendsto (fun Y => ∫ t in α..Y, f (φ t) * φ' t) (nhdsWithin β (Set.Iio β)) (𝓝 L) := by
  let F : ℝ → ℝ := fun X => ∫ x in a..X, f x
  let G : ℝ → ℝ := fun Y => ∫ t in α..Y, f (φ t) * φ' t
  -- Step 1 & Step 2: Establish G Y = F (φ Y) for all Y ∈ [α, β).
  have h_GF : ∀ Y ∈ Set.Ico α β, G Y = F (φ Y) := by
    intro Y hY
    rcases eq_or_lt_of_le hY.1 with rfl | h_αY
    · change (∫ t in α..α, f (φ t) * φ' t) = ∫ x in a..φ α, f x
      rw [h_phi_a, integral_same, integral_same]
    · have h_sub : Set.Icc α Y ⊆ Set.Ico α β := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hY.2⟩
      have h_phi_deriv' : ∀ t ∈ Set.Icc α Y, HasDerivWithinAt φ (φ' t) (Set.Icc α Y) t :=
        fun t ht => (h_phi_deriv t (h_sub ht)).mono h_sub
      have h_phi'_cont' : ContinuousOn φ' (Set.Icc α Y) := h_phi'_cont.mono h_sub
      have h_img' : ∀ t ∈ Set.Icc α Y, φ t ∈ Set.Icc a (φ Y) := by
        intro t ht
        refine ⟨?_, ?_⟩
        · exact (h_phi_img t (h_sub ht)).1
        · exact h_phi_mono.monotoneOn (h_sub ht) hY ht.2
      have h_f_sub : Set.Icc a (φ Y) ⊆ Set.Ico a b :=
        fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 (h_phi_img Y hY).2⟩
      have h_f_cont' : ContinuousOn f (Set.Icc a (φ Y)) := h_f_cont.mono h_f_sub
      have h_a_le : a ≤ φ Y := (h_phi_img Y hY).1
      exact accumulation_eq_of_Icc a α Y φ φ' f h_αY h_phi_a h_a_le
        h_phi_deriv' h_phi'_cont' h_img' h_f_cont'
  -- Step 2b: Establish F X = G (ψ X) for all X ∈ [a, b).
  have h_FG : ∀ X ∈ Set.Ico a b, F X = G (ψ X) := by
    intro X hX
    have h_sym := h_GF (ψ X) (h_psi_mem X hX)
    rw [h_psi_right_inv X hX] at h_sym
    exact h_sym.symm
  -- Step 3: Transport convergence in both directions via composite limits.
  constructor
  · intro h_F
    have h_ev : (fun Y => F (φ Y)) =ᶠ[nhdsWithin β (Set.Iio β)] G := by
      filter_upwards [Ioo_mem_nhdsLT h_αβ] with Y hY
      exact (h_GF Y ⟨le_of_lt hY.1, hY.2⟩).symm
    exact (h_F.comp h_phi_lim).congr' h_ev
  · intro h_G
    have h_ev : (fun X => G (ψ X)) =ᶠ[nhdsWithin b (Set.Iio b)] F := by
      filter_upwards [Ioo_mem_nhdsLT h_ab] with X hX
      exact (h_FG X ⟨le_of_lt hX.1, hX.2⟩).symm
    exact (h_G.comp h_psi_lim).congr' h_ev

/--
Establishes the Change of Variable (Substitution) Formula for improper integrals
on infinite half-lines `[a, ∞)` and `[α, ∞)`: the improper integral of `f` on
`[a, ∞)` converges to `L` if and only if the transformed improper integral of
`f (φ t) * φ' t` on `[α, ∞)` converges to `L`.
-/
theorem improper_change_of_variable_atTop
    (a α L : ℝ)
    (φ φ' ψ f : ℝ → ℝ)
    (h_phi_deriv : ∀ t ∈ Set.Ici α, HasDerivWithinAt φ (φ' t) (Set.Ici α) t)
    (h_phi'_cont : ContinuousOn φ' (Set.Ici α))
    (h_phi_mono : StrictMonoOn φ (Set.Ici α))
    (h_phi_a : φ α = a)
    (h_phi_img : ∀ t ∈ Set.Ici α, φ t ∈ Set.Ici a)
    (h_phi_lim : Tendsto φ atTop atTop)
    (h_psi_mem : ∀ x ∈ Set.Ici a, ψ x ∈ Set.Ici α)
    (h_psi_right_inv : ∀ x ∈ Set.Ici a, φ (ψ x) = x)
    (h_psi_lim : Tendsto ψ atTop atTop)
    (h_f_cont : ContinuousOn f (Set.Ici a)) :
    Tendsto (fun X => ∫ x in a..X, f x) atTop (𝓝 L) ↔
      Tendsto (fun Y => ∫ t in α..Y, f (φ t) * φ' t) atTop (𝓝 L) := by
  let F : ℝ → ℝ := fun X => ∫ x in a..X, f x
  let G : ℝ → ℝ := fun Y => ∫ t in α..Y, f (φ t) * φ' t
  have h_GF : ∀ Y ∈ Set.Ici α, G Y = F (φ Y) := by
    intro Y hY
    rcases eq_or_lt_of_le hY.out with rfl | h_αY
    · change (∫ t in α..α, f (φ t) * φ' t) = ∫ x in a..φ α, f x
      rw [h_phi_a, integral_same, integral_same]
    · have h_sub : Set.Icc α Y ⊆ Set.Ici α := fun t ht => ht.1
      have h_phi_deriv' : ∀ t ∈ Set.Icc α Y, HasDerivWithinAt φ (φ' t) (Set.Icc α Y) t :=
        fun t ht => (h_phi_deriv t (h_sub ht)).mono h_sub
      have h_phi'_cont' : ContinuousOn φ' (Set.Icc α Y) := h_phi'_cont.mono h_sub
      have h_img' : ∀ t ∈ Set.Icc α Y, φ t ∈ Set.Icc a (φ Y) := by
        intro t ht
        refine ⟨h_phi_img t (h_sub ht), h_phi_mono.monotoneOn (h_sub ht) hY ht.2⟩
      have h_f_sub : Set.Icc a (φ Y) ⊆ Set.Ici a := fun x hx => hx.1
      have h_f_cont' : ContinuousOn f (Set.Icc a (φ Y)) := h_f_cont.mono h_f_sub
      have h_a_le : a ≤ φ Y := h_phi_img Y hY
      exact accumulation_eq_of_Icc a α Y φ φ' f h_αY h_phi_a h_a_le
        h_phi_deriv' h_phi'_cont' h_img' h_f_cont'
  have h_FG : ∀ X ∈ Set.Ici a, F X = G (ψ X) := by
    intro X hX
    have h_sym := h_GF (ψ X) (h_psi_mem X hX)
    rw [h_psi_right_inv X hX] at h_sym
    exact h_sym.symm
  constructor
  · intro h_F
    have h_ev : (fun Y => F (φ Y)) =ᶠ[atTop] G := by
      filter_upwards [Filter.eventually_ge_atTop α] with Y hY
      exact (h_GF Y hY).symm
    exact (h_F.comp h_phi_lim).congr' h_ev
  · intro h_G
    have h_ev : (fun X => G (ψ X)) =ᶠ[atTop] F := by
      filter_upwards [Filter.eventually_ge_atTop a] with X hX
      exact (h_FG X hX).symm
    exact (h_G.comp h_psi_lim).congr' h_ev

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `improper_change_of_variable` are jointly
satisfiable by the non-constant mapping `φ(t) = 2 * t` from `[0, 1)` onto `[0, 2)`
with inverse `ψ(x) = x / 2` and non-constant continuous integrand `f(x) = x + 1`.
-/
lemma improper_change_of_variable_witness :
    ∃ (a b α β : ℝ) (φ φ' ψ f : ℝ → ℝ),
      a < b ∧
      α < β ∧
      (∀ t ∈ Set.Ico α β, HasDerivWithinAt φ (φ' t) (Set.Ico α β) t) ∧
      ContinuousOn φ' (Set.Ico α β) ∧
      StrictMonoOn φ (Set.Ico α β) ∧
      φ α = a ∧
      (∀ t ∈ Set.Ico α β, φ t ∈ Set.Ico a b) ∧
      Tendsto φ (nhdsWithin β (Set.Iio β)) (nhdsWithin b (Set.Iio b)) ∧
      (∀ x ∈ Set.Ico a b, ψ x ∈ Set.Ico α β) ∧
      (∀ x ∈ Set.Ico a b, φ (ψ x) = x) ∧
      Tendsto ψ (nhdsWithin b (Set.Iio b)) (nhdsWithin β (Set.Iio β)) ∧
      ContinuousOn f (Set.Ico a b) ∧
      (Set.Ico α β).Nonempty ∧
      (∃ t₁ ∈ Set.Ico α β, ∃ t₂ ∈ Set.Ico α β, φ t₁ ≠ φ t₂) := by
  refine ⟨0, 2, 0, 1, fun t => 2 * t, fun _ => 2, fun x => x / 2, fun x => x + 1,
    by norm_num, by norm_num, ?_, continuousOn_const, ?_, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro t _
    have h := (hasDerivAt_id t).const_mul 2
    simpa using h.hasDerivWithinAt (s := Set.Ico 0 1)
  · intro x _ y _ hxy
    linarith
  · intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun t : ℝ => 2 * t) (𝓝 1) (𝓝 (2 * 1)) :=
        (continuous_const.mul continuous_id).continuousAt
      simpa using h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change 2 * t < 2
      linarith [ht.out]
  · intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x _
    ring
  · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun x : ℝ => x / 2) (𝓝 2) (𝓝 (2 / 2)) :=
        (continuous_id.div_const 2).continuousAt
      simpa using h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change x / 2 < 1
      linarith [hx.out]
  · exact (continuous_id.add continuous_const).continuousOn
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.improper_change_of_variable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms improper_change_of_variable

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.improper_change_of_variable_atTop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms improper_change_of_variable_atTop

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.improper_change_of_variable_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms improper_change_of_variable_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4
