import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.PathConnectedBallsSpheres

/-!
# Checks for Path-Connectedness of Euclidean Balls, Hemispheres, and Spheres

Hypothesis-sensitivity counterexample and `fail_if_success` smoke test verifying that
the dimension hypothesis `m ≥ 2` in `isPathConnected_sphere` cannot be dropped.
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks

/-- Hypothesis-sensitivity counterexample: when `m = 1`, the unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1` is `{-e₀, e₀}`, which is not
path-connected (its image under the continuous coordinate projection `x ↦ x 0`
is not order-connected in `ℝ`). -/
theorem unit_sphere_fin1_not_pathConnected :
    ¬ IsPathConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  intro h
  let proj : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => x 0
  have hproj_cont : Continuous proj := PiLp.continuous_apply 2 (fun _ => ℝ) 0
  have himg_ord : (proj '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1).OrdConnected :=
    (h.image hproj_cont).isConnected.isPreconnected.ordConnected
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he_mem : e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero]
    simp [e]
  have hne_mem : -e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero, norm_neg]
    simp [e]
  have hneg1 : (-1 : ℝ) ∈ proj '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨-e, hne_mem, by simp [proj, e]⟩
  have hpos1 : (1 : ℝ) ∈ proj '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨e, he_mem, by simp [proj, e]⟩
  have h0 : (0 : ℝ) ∈ proj '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    himg_ord.out hneg1 hpos1 ⟨by norm_num, by norm_num⟩
  rcases h0 with ⟨x, hx, hx0⟩
  have hx_norm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hx
  have hx_zero : x = 0 := by
    ext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    exact hx0
  rw [hx_zero, norm_zero] at hx_norm
  norm_num at hx_norm

example : ¬ IsPathConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  fail_if_success
    exact isPathConnected_sphere (by norm_num) (0 : EuclideanSpace ℝ (Fin 1)) zero_lt_one
  exact unit_sphere_fin1_not_pathConnected

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks
