import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.BesselsInequality

/-!
# Audit Check: Bessel's Inequality and Span Equality Criterion
Verifies the exported declarations, signatures, hypothesis sensitivity,
and axiom footprint of
`QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.BesselsInequality`.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.Checks

example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {m : ℕ}
    (e : Fin m → V)
    (h_ortho : Orthonormal 𝕜 e)
    (v : V) :
    ∑ k : Fin m, ‖inner 𝕜 v (e k)‖ ^ 2 ≤ ‖v‖ ^ 2 :=
  bessels_inequality e h_ortho v

example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {m : ℕ}
    (e : Fin m → V)
    (h_ortho : Orthonormal 𝕜 e)
    (v : V) :
    ∑ k : Fin m, ‖inner 𝕜 v (e k)‖ ^ 2 = ‖v‖ ^ 2 ↔
      v ∈ Submodule.span 𝕜 (Set.range e) :=
  bessels_equality_iff_mem_span e h_ortho v

example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (e : Fin 0 → V)
    (v : V) :
    ∑ k : Fin 0, ‖inner 𝕜 v (e k)‖ ^ 2 = ‖v‖ ^ 2 ↔ v = 0 :=
  bessels_equality_empty_list e v

/--
Hypothesis-sensitivity counterexample: dropping the orthonormality premise
allows `e 0 = (2, 0)` and `v = (1, 0)` in `EuclideanSpace ℝ (Fin 2)` to
violate Bessel's inequality (`|⟪v, e 0⟫|² = 4 > 1 = ‖v‖²`).
-/
theorem bessels_counterexample_without_orthonormality :
    ∃ (e : Fin 1 → EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)),
      ¬ Orthonormal ℝ e ∧
      ‖v‖ ^ 2 < ∑ k : Fin 1, ‖inner ℝ v (e k)‖ ^ 2 := by
  let e : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ => WithLp.toLp 2 ![2, 0]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have h_not_ortho : ¬ Orthonormal ℝ e := by
    intro h
    have h_norm : ‖e 0‖ = 1 := h.1 0
    have h_sq : ‖e 0‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e, Fin.sum_univ_two]
      norm_num
    rw [h_norm] at h_sq
    norm_num at h_sq
  have h_viol : ‖v‖ ^ 2 < ∑ k : Fin 1, ‖inner ℝ v (e k)‖ ^ 2 := by
    have hv_sq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [v, Fin.sum_univ_two]
    have h_inner : inner ℝ v (e 0) = 2 := by
      simp [e, v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    rw [hv_sq, Fin.sum_univ_one, h_inner]
    norm_num
  exact ⟨e, v, h_not_ortho, h_viol⟩

/--
Poison-pill smoke test verifying that `linarith` cannot derive the negation
of Bessel's inequality from its hypotheses.
-/
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {m : ℕ}
    (e : Fin m → V)
    (h_ortho : Orthonormal 𝕜 e)
    (v : V) :
    ∑ k : Fin m, ‖inner 𝕜 v (e k)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  fail_if_success (exfalso; linarith)
  exact bessels_inequality e h_ortho v

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.bessels_inequality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bessels_inequality

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.Checks.bessels_counterexample_without_orthonormality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bessels_counterexample_without_orthonormality

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.Checks
