import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.CauchyHeineEquivalence

/-!
# Audit Checks for `CauchyHeineEquivalence`

Sensitivity counterexample: the signum function at `0` has no limit under either the
Heine or Cauchy definition, demonstrated via the sequences `x_n = 1 / (n + 1)` and
`y_n = -1 / (n + 1)`.
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.Checks

/-- Signum function on `ℝ`: `1` for `x > 0`, `0` for `x = 0`, `-1` for `x < 0`. -/
private noncomputable def mySign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

private theorem tendsto_inv_nat_add_one :
    Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- The signum function has no Heine limit at `0` on `Set.univ`. -/
theorem sign_not_heine_limit (A : ℝ) :
    ¬ HeineLimit mySign Set.univ 0 A := by
  intro h
  have hpos_mem : ∀ n : ℕ, (1 / ((n : ℝ) + 1)) ∈ (Set.univ : Set ℝ) ∧ (1 / ((n : ℝ) + 1)) ≠ 0 := by
    intro n
    exact ⟨Set.mem_univ _, by positivity⟩
  have hneg_mem : ∀ n : ℕ, (-(1 / ((n : ℝ) + 1))) ∈ (Set.univ : Set ℝ) ∧ (-(1 / ((n : ℝ) + 1))) ≠ 0 := by
    intro n
    refine ⟨Set.mem_univ _, ?_⟩
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hneg_tendsto : Filter.Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) Filter.atTop (nhds 0) := by
    simpa using tendsto_inv_nat_add_one.neg
  have h1 : Filter.Tendsto (fun n : ℕ => mySign (1 / ((n : ℝ) + 1))) Filter.atTop (nhds A) :=
    h _ hpos_mem tendsto_inv_nat_add_one
  have h2 : Filter.Tendsto (fun n : ℕ => mySign (-(1 / ((n : ℝ) + 1)))) Filter.atTop (nhds A) :=
    h _ hneg_mem hneg_tendsto
  have hconst1 : (fun n : ℕ => mySign (1 / ((n : ℝ) + 1))) = fun _ => (1 : ℝ) := by
    funext n
    unfold mySign
    rw [if_pos (by positivity)]
  have hconst2 : (fun n : ℕ => mySign (-(1 / ((n : ℝ) + 1)))) = fun _ => (-1 : ℝ) := by
    funext n
    unfold mySign
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [if_neg (by linarith), if_pos (by linarith)]
  rw [hconst1] at h1
  rw [hconst2] at h2
  have hA1 : (1 : ℝ) = A := tendsto_nhds_unique tendsto_const_nhds h1
  have hA2 : (-1 : ℝ) = A := tendsto_nhds_unique tendsto_const_nhds h2
  linarith

/-- The signum function has no Cauchy limit at `0` on `Set.univ`. -/
theorem sign_not_cauchy_limit (A : ℝ) :
    ¬ CauchyLimit mySign Set.univ 0 A := fun hc =>
  sign_not_heine_limit A (cauchy_implies_heine hc)

/-- Smoke test: `mySign` does not satisfy `CauchyLimit` at `0` with limit `0`. -/
example : True := by
  fail_if_success
    have : CauchyLimit mySign Set.univ 0 0 := by
      exact fun _ _ => ⟨1, one_pos, fun _ _ _ => rfl⟩
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.Checks
