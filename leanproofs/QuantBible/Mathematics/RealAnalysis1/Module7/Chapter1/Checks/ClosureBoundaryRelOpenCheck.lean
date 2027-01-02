import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.ClosureBoundaryRelOpen

/-!
# Checks for Closedness of Closure and Boundary, and Relative Openness

Hypothesis-sensitivity counterexample and `fail_if_success` smoke test for
`ClosureBoundaryRelOpen`.
-/

namespace QuantBible.RealAnalysis1.Module7.Chapter1.ClosureBoundaryRelOpenCheck

open Set Metric
open QuantBible.RealAnalysis1.Module7.Chapter1.ClosureBoundaryRelOpen

/-- Hypothesis-sensitivity counterexample for Proposition 3:
if `F` is not assumed closed, `G \ F` need not be open.
Here `G = Set.univ` is open and `F = ball 0 1` is open (not closed) in `ℝ^1`. -/
theorem not_isOpen_sdiff_when_F_not_closed :
    ∃ (G F : Set (Euc 1)), IsOpen G ∧ ¬ IsClosed F ∧ ¬ IsOpen (G \ F) := by
  refine ⟨Set.univ, ball (0 : Euc 1) 1, isOpen_univ, ?_, ?_⟩
  · intro hclosed
    have hmem_bdry :
        (WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)) : Euc 1) ∈ closure (ball (0 : Euc 1) 1) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let t : ℝ := max 0 (1 - ε / 2)
      refine ⟨WithLp.toLp 2 (fun _ : Fin 1 => t), ?_, ?_⟩
      · rw [mem_ball, dist_zero_right]
        simp only [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
          Real.sqrt_sq_eq_abs]
        have ht0 : 0 ≤ t := le_max_left _ _
        have ht1 : t < 1 := max_lt (by norm_num) (by linarith)
        rwa [abs_of_nonneg ht0]
      · simp only [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq, sq_abs,
          Real.sqrt_sq_eq_abs]
        have ht1 : t < 1 := max_lt (by norm_num) (by linarith)
        have h1t : 1 - t ≤ ε / 2 := by
          have : 1 - ε / 2 ≤ t := le_max_right _ _
          linarith
        rw [abs_of_pos (sub_pos.mpr ht1)]
        linarith
    rw [hclosed.closure_eq] at hmem_bdry
    rw [mem_ball, dist_zero_right] at hmem_bdry
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs] at hmem_bdry
    norm_num at hmem_bdry
  · intro hopen
    have hmem :
        (WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)) : Euc 1) ∈ Set.univ \ ball (0 : Euc 1) 1 := by
      refine ⟨mem_univ _, ?_⟩
      rw [mem_ball, dist_zero_right]
      simp only [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
        Real.sqrt_sq_eq_abs]
      norm_num
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hopen _ hmem
    let t : ℝ := max 0 (1 - ε / 2)
    let y : Euc 1 := WithLp.toLp 2 (fun _ : Fin 1 => t)
    have hy_ball : y ∈ ball (WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)) : Euc 1) ε := by
      rw [mem_ball]
      simp only [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq, sq_abs,
        Real.sqrt_sq_eq_abs]
      change |t - 1| < ε
      have ht1 : t < 1 := max_lt (by norm_num) (by linarith)
      have h1t : 1 - t ≤ ε / 2 := by
        have : 1 - ε / 2 ≤ t := le_max_right _ _
        linarith
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ht1)]
      linarith
    have hy_notin : y ∉ ball (0 : Euc 1) 1 := (hsub hy_ball).2
    apply hy_notin
    rw [mem_ball, dist_zero_right]
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs]
    change |t| < 1
    have ht0 : 0 ≤ t := le_max_left _ _
    have ht1 : t < 1 := max_lt (by norm_num) (by linarith)
    rwa [abs_of_nonneg ht0]

/-- Smoke test: `isOpen_sdiff_of_isOpen_isClosed` cannot be applied without `IsClosed F`. -/
example :
    True := by
  fail_if_success
    have : IsOpen ((Set.univ : Set (Euc 1)) \ ball 0 1) :=
      isOpen_sdiff_of_isOpen_isClosed isOpen_univ (by exact isOpen_ball)
  trivial

end QuantBible.RealAnalysis1.Module7.Chapter1.ClosureBoundaryRelOpenCheck
