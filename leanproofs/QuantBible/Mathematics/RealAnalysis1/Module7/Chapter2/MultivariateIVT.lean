import Mathlib

/-!
# Multivariate Intermediate Value Theorem on Path-Connected Sets

Formalization of the Multivariate Intermediate Value Theorem on path-connected subsets
of `EuclideanSpace ℝ (Fin m)`.
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2

/-- **Multivariate Intermediate Value Theorem (ordered case).**
Let `E ⊆ EuclideanSpace ℝ (Fin m)` be path-connected, let `f : EuclideanSpace ℝ (Fin m) → ℝ`
be continuous on `E`, and let `a, b ∈ E`. For every `C ∈ [f a, f b]`, there exists `c ∈ E`
such that `f c = C`. -/
theorem multivariate_ivt_le {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    (hE : IsPathConnected E) {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContinuousOn f E) {a b : EuclideanSpace ℝ (Fin m)} (ha : a ∈ E) (hb : b ∈ E)
    {C : ℝ} (hC : C ∈ Set.Icc (f a) (f b)) :
    ∃ c ∈ E, f c = C := by
  by_cases hCa : C = f a
  · exact ⟨a, ha, hCa.symm⟩
  by_cases hCb : C = f b
  · exact ⟨b, hb, hCb.symm⟩
  obtain ⟨Γ, hΓ⟩ := hE.joinedIn a ha b hb
  let g : ℝ → ℝ := fun t => f (Γ (Set.projIcc (0 : ℝ) 1 zero_le_one t))
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    refine hf.comp ?_ ?_
    · exact (Γ.continuous.comp continuous_projIcc).continuousOn
    · intro t _
      exact hΓ (Set.projIcc (0 : ℝ) 1 zero_le_one t)
  have hg0 : g 0 = f a := by
    simp [g, Γ.source]
  have hg1 : g 1 = f b := by
    simp [g, Γ.target]
  have hmem : C ∈ Set.Icc (g 0) (g 1) := by
    simpa [hg0, hg1] using hC
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hg_cont hmem
  exact ⟨Γ (Set.projIcc (0 : ℝ) 1 zero_le_one t), hΓ _, ht⟩

/-- **Multivariate Intermediate Value Theorem on Path-Connected Sets.**
Let `E ⊆ EuclideanSpace ℝ (Fin m)` be path-connected, let `f : EuclideanSpace ℝ (Fin m) → ℝ`
be continuous on `E`, and let `a, b ∈ E`. For every `C` lying between `f a` and `f b`
(either `f a ≤ C ≤ f b` or `f b ≤ C ≤ f a`), there exists `c ∈ E` such that `f c = C`. -/
theorem multivariate_ivt {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    (hE : IsPathConnected E) {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContinuousOn f E) {a b : EuclideanSpace ℝ (Fin m)} (ha : a ∈ E) (hb : b ∈ E)
    {C : ℝ} (hC : C ∈ Set.Icc (f a) (f b) ∨ C ∈ Set.Icc (f b) (f a)) :
    ∃ c ∈ E, f c = C := by
  rcases hC with hle | hge
  · exact multivariate_ivt_le hE hf ha hb hle
  · exact multivariate_ivt_le hE hf hb ha hge

/-- Non-vacuity witness: on `EuclideanSpace ℝ (Fin 2)`, the continuous first-coordinate
function on `Set.univ` attains `1` between `0` and `2 · e₀`. -/
theorem multivariate_ivt_witness :
    ∃ c ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))), c 0 = 1 := by
  let a : EuclideanSpace ℝ (Fin 2) := 0
  let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
  have hf : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) => x 0) Set.univ :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousOn
  have hC : (1 : ℝ) ∈ Set.Icc (a 0) (b 0) ∨ (1 : ℝ) ∈ Set.Icc (b 0) (a 0) := by
    left
    simp [a, b]
  exact multivariate_ivt isPathConnected_univ hf (Set.mem_univ a) (Set.mem_univ b) hC

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.multivariate_ivt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms multivariate_ivt_le

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.multivariate_ivt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms multivariate_ivt

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2
