import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.ConservationOfMechanicalEnergy

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.ConservationOfMechanicalEnergy
# Markdown Proof: [[Proof of Conservation of Total Mechanical Energy in Gravitational Systems]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops Newton's gravitational law `h_newton`: two unit masses moving apart at constant
-- velocity (`r₀(t) = (t, 0, 0)`, `r₁(t) = (-t, 0, 0)`) on `I = (0, ∞)` satisfy all
-- regularity and non-collision hypotheses, yet `E(1) ≠ E(2)`.
/--
Demonstrates that removing Newton's equations of motion allows a smooth non-colliding
2-body trajectory whose total mechanical energy is not conserved.
-/
lemma conservation_of_mechanical_energy_sensitivity_counterexample :
    ∃ (I : Set ℝ) (G : ℝ) (m : Fin 2 → ℝ) (r v a : Fin 2 → ℝ → Fin 3 → ℝ),
      IsOpen I ∧
      IsPreconnected I ∧
      0 < G ∧
      (∀ i, 0 < m i) ∧
      (∀ i, ∀ t ∈ I, ∀ k : Fin 3, HasDerivAt (fun s => r i s k) (v i t k) t) ∧
      (∀ i, ∀ t ∈ I, ∀ k : Fin 3, HasDerivAt (fun s => v i s k) (a i t k) t) ∧
      (∀ i j, i ≠ j → ∀ t ∈ I, r i t ≠ r j t) ∧
      ¬ (∀ t₁ ∈ I, ∀ t₂ ∈ I, totalEnergy G m r v t₁ = totalEnergy G m r v t₂) := by
  let I : Set ℝ := Set.Ioi 0
  let r : Fin 2 → ℝ → Fin 3 → ℝ := fun i t k =>
    if k = 0 then (if i = 0 then t else -t) else 0
  let v : Fin 2 → ℝ → Fin 3 → ℝ := fun i _ k =>
    if k = 0 then (if i = 0 then 1 else -1) else 0
  let a : Fin 2 → ℝ → Fin 3 → ℝ := fun _ _ _ => 0
  refine ⟨I, 1, fun _ => 1, r, v, a, isOpen_Ioi, isPreconnected_Ioi,
    by norm_num, fun _ => by norm_num, ?_, ?_, ?_, ?_⟩
  · intro i t _ k
    fin_cases k
    · fin_cases i
      · simpa [r, v] using hasDerivAt_id' t
      · simpa [r, v] using hasDerivAt_neg t
    · exact hasDerivAt_const t 0
    · exact hasDerivAt_const t 0
  · intro i t _ k
    exact hasDerivAt_const t (v i t k)
  · intro i j hij t ht h_eq
    have h0 := congr_fun h_eq 0
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [r] at h0
      have ht_pos : 0 < t := ht
      linarith
    · simp [r] at h0
      have ht_pos : 0 < t := ht
      linarith
    · exact absurd rfl hij
  · intro h_const
    have h12 := h_const 1 (by norm_num [I]) 2 (by norm_num [I])
    have hK1 : kineticEnergy (fun _ : Fin 2 => (1 : ℝ)) v 1 = 1 := by
      unfold kineticEnergy dot3
      simp [Fin.sum_univ_two, v]
      norm_num
    have hK2 : kineticEnergy (fun _ : Fin 2 => (1 : ℝ)) v 2 = 1 := by
      unfold kineticEnergy dot3
      simp [Fin.sum_univ_two, v]
      norm_num
    have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hd1_01 : norm3 (r 0 1 - r 1 1) = 2 := by
      unfold norm3 dot3
      simp [Fin.sum_univ_three, r]
      norm_num [hsq4]
    have hd1_10 : norm3 (r 1 1 - r 0 1) = 2 := by
      unfold norm3 dot3
      simp [Fin.sum_univ_three, r]
      norm_num [hsq4]
    have hd2_01 : norm3 (r 0 2 - r 1 2) = 4 := by
      unfold norm3 dot3
      simp [Fin.sum_univ_three, r]
      norm_num [hsq16]
    have hd2_10 : norm3 (r 1 2 - r 0 2) = 4 := by
      unfold norm3 dot3
      simp [Fin.sum_univ_three, r]
      norm_num [hsq16]
    have hU1 : potentialEnergy 1 (fun _ : Fin 2 => (1 : ℝ)) r 1 = -(1 / 2 : ℝ) := by
      unfold potentialEnergy
      rw [Fin.sum_univ_two]
      have e0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      have e1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      rw [e0, e1, Finset.sum_singleton, Finset.sum_singleton, hd1_01, hd1_10]
      norm_num
    have hU2 : potentialEnergy 1 (fun _ : Fin 2 => (1 : ℝ)) r 2 = -(1 / 4 : ℝ) := by
      unfold potentialEnergy
      rw [Fin.sum_univ_two]
      have e0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      have e1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      rw [e0, e1, Finset.sum_singleton, Finset.sum_singleton, hd2_01, hd2_10]
      norm_num
    unfold totalEnergy at h12
    rw [hK1, hK2, hU1, hU2] at h12
    norm_num at h12

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {n : ℕ}
    (hn : 2 ≤ n)
    (I : Set ℝ)
    (h_open : IsOpen I)
    (G : ℝ)
    (hG : 0 < G)
    (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i)
    (r v : Fin n → ℝ → Fin 3 → ℝ) : True := by
  have _ : 2 ≤ n ∧ IsOpen I ∧ 0 < G ∧ (∀ i, 0 < m i) := ⟨hn, h_open, hG, hm⟩
  fail_if_success
    (have _ : ¬ (∀ t ∈ I, HasDerivAt (totalEnergy G m r v) 0 t) := by tauto)
  fail_if_success
    (have _ : ¬ (∀ t ∈ I, HasDerivAt (totalEnergy G m r v) 0 t) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks.conservation_of_mechanical_energy_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conservation_of_mechanical_energy_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks
