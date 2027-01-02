import Mathlib

/-!
# Local Properties of Continuous Mappings in `ℝ^m`

Formalization of the five local properties of continuous mappings on a subset `E ⊆ ℝ^m`:
1. Oscillation characterization of continuity at a point (`ω(f; a) = 0`).
2. Local boundedness near a point of continuity.
3. Continuity of compositions.
4. Local sign preservation (and strict lower bound `|f(x)| > |f(a)| / 2`).
5. Local algebra of continuous scalar-valued functions (linear combinations, products,
   reciprocals, and quotients).
-/

open Filter Topology

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2

/-- The local oscillation of `f : E → ℝ^n` at `a ∈ E`, defined in `ℝ≥0∞` as
`inf_{r > 0} ediam (f '' (E ∩ B(a; r)))`. Using `Metric.ediam` avoids requiring a separate
boundedness assumption when taking the supremum over `E ∩ B(a; r)`. -/
noncomputable def localOscillationAt {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (E : Set (EuclideanSpace ℝ (Fin m)))
    (a : EuclideanSpace ℝ (Fin m)) : ENNReal :=
  ⨅ (r : ℝ) (_ : 0 < r), Metric.ediam (f '' (E ∩ Metric.ball a r))

/-- **Part 1: Oscillation Characterization of Continuity.**
A mapping `f : ℝ^m → ℝ^n` is continuous within `E` at `a ∈ E` if and only if its local
oscillation at `a` is zero. -/
theorem continuousWithinAt_iff_oscillationAt_eq_zero {m n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {a : EuclideanSpace ℝ (Fin m)}
    (ha : a ∈ E) :
    ContinuousWithinAt f E a ↔ localOscillationAt f E a = 0 := by
  constructor
  · intro hf
    refine le_antisymm ?_ zero_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε_real : 0 < (ε : ℝ) := by exact_mod_cast hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hf ((ε : ℝ) / 3) (by linarith)
    have hdiam : Metric.ediam (f '' (E ∩ Metric.ball a δ)) ≤ (ε : ENNReal) := by
      refine Metric.ediam_le ?_
      rintro _ ⟨x', hx', rfl⟩ _ ⟨x'', hx'', rfl⟩
      have h1 : dist (f x') (f a) < (ε : ℝ) / 3 :=
        hball hx'.1 (by simpa [Metric.mem_ball] using hx'.2)
      have h2 : dist (f x'') (f a) < (ε : ℝ) / 3 :=
        hball hx''.1 (by simpa [Metric.mem_ball] using hx''.2)
      have hdist : dist (f x') (f x'') ≤ (ε : ℝ) := by
        calc
          dist (f x') (f x'') ≤ dist (f x') (f a) + dist (f a) (f x'') := dist_triangle _ _ _
          _ = dist (f x') (f a) + dist (f x'') (f a) := by rw [dist_comm (f a)]
          _ ≤ (ε : ℝ) / 3 + (ε : ℝ) / 3 := by linarith
          _ ≤ (ε : ℝ) := by linarith
      rw [edist_dist]
      exact (ENNReal.ofReal_le_iff_le_toReal (ENNReal.coe_ne_top)).mpr hdist
    calc
      localOscillationAt f E a
          ≤ Metric.ediam (f '' (E ∩ Metric.ball a δ)) :=
            iInf₂_le δ hδ
      _ ≤ (ε : ENNReal) := hdiam
      _ = 0 + (ε : ENNReal) := by simp
  · intro hosc
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hε_pos : (0 : ENNReal) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
    have hlt : localOscillationAt f E a < ENNReal.ofReal ε := by
      simpa [hosc] using hε_pos
    simp only [localOscillationAt, iInf_lt_iff] at hlt
    obtain ⟨δ, hδ, hdiam⟩ := hlt
    refine ⟨δ, hδ, fun x hxE hxd => ?_⟩
    have hx_mem : x ∈ E ∩ Metric.ball a δ := ⟨hxE, by simpa [Metric.mem_ball] using hxd⟩
    have ha_mem : a ∈ E ∩ Metric.ball a δ := ⟨ha, Metric.mem_ball_self hδ⟩
    have hed : edist (f x) (f a) < ENNReal.ofReal ε :=
      lt_of_le_of_lt
        (Metric.edist_le_ediam_of_mem
          (Set.mem_image_of_mem f hx_mem) (Set.mem_image_of_mem f ha_mem))
        hdiam
    rw [edist_dist] at hed
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hed

/-- **Part 2: Local Boundedness.**
If `f : ℝ^m → ℝ^n` is continuous within `E` at `a`, then `f` is bounded on `E ∩ B(a; δ)`
for some `δ > 0`. -/
theorem locally_bounded_of_continuousWithinAt {m n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {a : EuclideanSpace ℝ (Fin m)}
    (hf : ContinuousWithinAt f E a) :
    ∃ δ > 0, ∃ M > 0, ∀ x ∈ E ∩ Metric.ball a δ, ‖f x‖ < M := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hf 1 one_pos
  refine ⟨δ, hδ, 1 + ‖f a‖, by positivity, fun x hx => ?_⟩
  have h1 : dist (f x) (f a) < 1 := hball hx.1 (by simpa [Metric.mem_ball] using hx.2)
  calc
    ‖f x‖ = dist (f x) 0 := (dist_zero_right _).symm
    _ ≤ dist (f x) (f a) + dist (f a) 0 := dist_triangle _ _ _
    _ = dist (f x) (f a) + ‖f a‖ := by rw [dist_zero_right]
    _ < 1 + ‖f a‖ := by linarith

/-- **Part 3: Continuity of Composition.**
If `f : ℝ^m → ℝ^n` maps `X` into `Y`, `f` is continuous within `X` at `x₀`, and `g : ℝ^n → ℝ^k`
is continuous within `Y` at `f x₀`, then `g ∘ f` is continuous within `X` at `x₀`. -/
theorem continuousWithinAt_comp_euclidean {m n k : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))}
    {Y : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {x₀ : EuclideanSpace ℝ (Fin m)}
    (hmaps : Set.MapsTo f X Y)
    (hf : ContinuousWithinAt f X x₀)
    (hg : ContinuousWithinAt g Y (f x₀)) :
    ContinuousWithinAt (g ∘ f) X x₀ :=
  hg.comp hf hmaps

/-- **Part 4: Local Sign Preservation.**
If a scalar-valued function `f : ℝ^m → ℝ` is continuous within `E` at `a` and `f a ≠ 0`, then
on some ball `E ∩ B(a; δ)`, `f` keeps the sign of `f a` and satisfies `|f a| / 2 < |f x|`. -/
theorem local_sign_preservation_of_continuousWithinAt {m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {a : EuclideanSpace ℝ (Fin m)}
    (hf : ContinuousWithinAt f E a)
    (hne : f a ≠ 0) :
    ∃ δ > 0, ∀ x ∈ E ∩ Metric.ball a δ,
      (0 < f a → 0 < f x) ∧ (f a < 0 → f x < 0) ∧ |f a| / 2 < |f x| := by
  have hε : 0 < |f a| / 2 := half_pos (abs_pos.mpr hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hf (|f a| / 2) hε
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hd : |f x - f a| < |f a| / 2 := by
    simpa [Real.dist_eq] using hball hx.1 (by simpa [Metric.mem_ball] using hx.2)
  have hsub := abs_lt.mp hd
  refine ⟨?_, ?_, ?_⟩
  · intro hpos
    rw [abs_of_pos hpos] at hsub
    linarith
  · intro hneg
    rw [abs_of_neg hneg] at hsub
    linarith
  · have htri : |f a| - |f x| ≤ |f x - f a| := by
      have := abs_sub_abs_le_abs_sub (f a) (f x)
      rwa [abs_sub_comm (f a) (f x)] at this
    linarith

/-- **Part 5a: Linear Combinations.** -/
theorem continuousWithinAt_linear_comb {m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))}
    {f g : EuclideanSpace ℝ (Fin m) → ℝ}
    {a : EuclideanSpace ℝ (Fin m)}
    (α β : ℝ)
    (hf : ContinuousWithinAt f E a)
    (hg : ContinuousWithinAt g E a) :
    ContinuousWithinAt (fun x => α * f x + β * g x) E a :=
  (hf.const_mul α).add (hg.const_mul β)

/-- **Part 5b: Product.** -/
theorem continuousWithinAt_mul_euclidean {m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))}
    {f g : EuclideanSpace ℝ (Fin m) → ℝ}
    {a : EuclideanSpace ℝ (Fin m)}
    (hf : ContinuousWithinAt f E a)
    (hg : ContinuousWithinAt g E a) :
    ContinuousWithinAt (fun x => f x * g x) E a :=
  hf.mul hg

/-- **Part 5c: Reciprocal.** -/
theorem continuousWithinAt_inv_euclidean {m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {a : EuclideanSpace ℝ (Fin m)}
    (hg : ContinuousWithinAt g E a)
    (hne : g a ≠ 0) :
    ContinuousWithinAt (fun x => (g x)⁻¹) E a :=
  hg.inv₀ hne

/-- **Part 5d: Quotient.** -/
theorem continuousWithinAt_div_euclidean {m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))}
    {f g : EuclideanSpace ℝ (Fin m) → ℝ}
    {a : EuclideanSpace ℝ (Fin m)}
    (hf : ContinuousWithinAt f E a)
    (hg : ContinuousWithinAt g E a)
    (hne : g a ≠ 0) :
    ContinuousWithinAt (fun x => f x / g x) E a :=
  hf.div hg hne

/-- Non-vacuity witness for `continuousWithinAt_iff_oscillationAt_eq_zero` using the identity
map on `ℝ^2` over `Set.univ` at `0`. -/
theorem continuousWithinAt_iff_oscillationAt_eq_zero_nonvacuity :
    localOscillationAt (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) Set.univ 0 = 0 :=
  (continuousWithinAt_iff_oscillationAt_eq_zero (Set.mem_univ 0)).mp
    continuous_id.continuousWithinAt

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.continuousWithinAt_iff_oscillationAt_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms continuousWithinAt_iff_oscillationAt_eq_zero

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.locally_bounded_of_continuousWithinAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms locally_bounded_of_continuousWithinAt

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.continuousWithinAt_comp_euclidean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms continuousWithinAt_comp_euclidean

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.local_sign_preservation_of_continuousWithinAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms local_sign_preservation_of_continuousWithinAt

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2
