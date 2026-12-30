-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.MetricSpace.Basic

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 1
# Target: Theorem: Lebesgue's Criterion for Riemann Integrability
# Markdown Proof: [[Proof of Lebesgue's Criterion for Riemann Integrability]]
# Primary Source: Folland, G. B., *Real Analysis: Modern Techniques and Their Applications*,
  2nd ed., 1999, Theorem 2.28 (ISBN: 978-0-471-31716-6)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The bounded function `f : ℝ → ℝ` is assumed to satisfy `∀ x ∈ Set.Icc a b, |f x| ≤ M`
  for some `M > 0` on the non-degenerate compact interval `[a, b]` with `a < b`.
  Riemann integrability is expressed via the Darboux oscillation criterion
  `IsRiemannIntegrableOsc`. Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1

open Filter MeasureTheory Topology

-- Zone 3: Novel Domain Definitions and Bridge Lemmas

/--
Defines the oscillation of a real-valued function `f` on a subset `S ⊆ ℝ` as the
difference between the supremum and infimum of `f` on `S`.

**Reference:** Folland, G. B., *Real Analysis*, 2nd ed., 1999, Section 2.3 (ISBN: 978-0-471-31716-6).
-/
noncomputable def setOscillation (f : ℝ → ℝ) (S : Set ℝ) : ℝ :=
  sSup (f '' S) - sInf (f '' S)

/--
Verifies that `setOscillation` vanishes for a constant function on any nonempty set.
-/
lemma set_oscillation_const (c : ℝ) (S : Set ℝ) (hS : S.Nonempty) :
    setOscillation (fun _ => c) S = 0 := by
  have h_img : (fun _ : ℝ => c) '' S = {c} := hS.image_const c
  unfold setOscillation
  rw [h_img, csSup_singleton, csInf_singleton, sub_self]

/--
Defines the pointwise oscillation of `f` at `x ∈ [a, b]` as the infimum over `δ > 0`
of the oscillation of `f` on `(x - δ, x + δ) ∩ [a, b]`.

**Reference:** Folland, G. B., *Real Analysis*, 2nd ed., 1999, Section 2.3 (ISBN: 978-0-471-31716-6).
-/
noncomputable def pointwiseOscillation (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  sInf ((fun δ => setOscillation f (Set.Ioo (x - δ) (x + δ) ∩ Set.Icc a b)) '' Set.Ioi 0)

/--
Verifies that `pointwiseOscillation` vanishes for a constant function on `[a, b]`.
-/
lemma pointwise_oscillation_const (c a b x : ℝ) (hx : x ∈ Set.Icc a b) :
    pointwiseOscillation (fun _ => c) a b x = 0 := by
  unfold pointwiseOscillation
  have h_eq : (fun δ : ℝ => setOscillation (fun _ => c) (Set.Ioo (x - δ) (x + δ) ∩ Set.Icc a b))
      '' Set.Ioi 0 = {0} := by
    ext y
    constructor
    · rintro ⟨δ, hδ, rfl⟩
      have hne : (Set.Ioo (x - δ) (x + δ) ∩ Set.Icc a b).Nonempty :=
        ⟨x, ⟨by linarith [hδ.out], by linarith [hδ.out]⟩, hx⟩
      exact set_oscillation_const c _ hne
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      refine ⟨1, by norm_num, ?_⟩
      have hne : (Set.Ioo (x - 1) (x + 1) ∩ Set.Icc a b).Nonempty :=
        ⟨x, ⟨by linarith, by linarith⟩, hx⟩
      exact set_oscillation_const c _ hne
  rw [h_eq, csInf_singleton]

/--
Defines the set of discontinuities of `f` relative to `[a, b]`.

**Reference:** Folland, G. B., *Real Analysis*, 2nd ed., 1999, Theorem 2.28 (ISBN: 978-0-471-31716-6).
-/
def discontinuitySet (f : ℝ → ℝ) (a b : ℝ) : Set ℝ :=
  { x ∈ Set.Icc a b | ¬ ContinuousWithinAt f (Set.Icc a b) x }

/--
Defines the `η`-oscillation set `{ x ∈ [a, b] | ω_f(x) ≥ η }`.

**Reference:** Folland, G. B., *Real Analysis*, 2nd ed., 1999, Theorem 2.28 (ISBN: 978-0-471-31716-6).
-/
def oscillationSet (f : ℝ → ℝ) (a b η : ℝ) : Set ℝ :=
  { x ∈ Set.Icc a b | η ≤ pointwiseOscillation f a b x }

/--
States that `p : Fin (n + 1) → ℝ` is a strictly increasing partition of `[a, b]`.

**Reference:** Folland, G. B., *Real Analysis*, 2nd ed., 1999, Section 2.3 (ISBN: 978-0-471-31716-6).
-/
def IsPartition (a b : ℝ) (n : ℕ) (p : Fin (n + 1) → ℝ) : Prop :=
  p 0 = a ∧ p (Fin.last n) = b ∧ StrictMono p

/--
Defines the Darboux oscillation sum `∑_{i=1}^n ω(f; [p_{i-1}, p_i]) (p_i - p_{i-1})`
associated to a partition `p`.

**Reference:** Folland, G. B., *Real Analysis*, 2nd ed., 1999, Section 2.3 (ISBN: 978-0-471-31716-6).
-/
noncomputable def oscillationSum (f : ℝ → ℝ) {n : ℕ} (p : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, setOscillation f (Set.Icc (p i.castSucc) (p i.succ)) * (p i.succ - p i.castSucc)

/--
Expresses Riemann integrability on `[a, b]` via the oscillation criterion:
for every `ε > 0`, there exists a partition `p` with `oscillationSum f p < ε`.

**Reference:** Folland, G. B., *Real Analysis*, 2nd ed., 1999, Theorem 2.28 (ISBN: 978-0-471-31716-6).
-/
def IsRiemannIntegrableOsc (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (p : Fin (n + 1) → ℝ), IsPartition a b n p ∧ oscillationSum f p < ε

-- Zone 4: Private Algebraic Helper Lemmas

/--
Establishes boundedness above and below of `f '' S` from a uniform absolute-value bound.
-/
private lemma bdd_of_abs_le {f : ℝ → ℝ} {S : Set ℝ} {M : ℝ} (hM : ∀ x ∈ S, |f x| ≤ M) :
    BddAbove (f '' S) ∧ BddBelow (f '' S) := by
  refine ⟨⟨M, ?_⟩, ⟨-M, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (abs_le.mp (hM x hx)).2
  · rintro _ ⟨x, hx, rfl⟩
    exact (abs_le.mp (hM x hx)).1

/--
Establishes nonnegativity of `setOscillation` on any nonempty bounded set.
-/
private lemma set_oscillation_nonneg {f : ℝ → ℝ} {S : Set ℝ} {M : ℝ}
    (hS : S.Nonempty) (hM : ∀ x ∈ S, |f x| ≤ M) :
    0 ≤ setOscillation f S := by
  obtain ⟨x, hx⟩ := hS
  obtain ⟨h_above, h_below⟩ := bdd_of_abs_le hM
  have h1 : f x ≤ sSup (f '' S) := le_csSup h_above ⟨x, hx, rfl⟩
  have h2 : sInf (f '' S) ≤ f x := csInf_le h_below ⟨x, hx, rfl⟩
  unfold setOscillation
  linarith

/--
Establishes monotonicity of `setOscillation` under set inclusion.
-/
private lemma set_oscillation_mono {f : ℝ → ℝ} {S T : Set ℝ} {M : ℝ}
    (hTS : T ⊆ S) (hT : T.Nonempty) (hM : ∀ x ∈ S, |f x| ≤ M) :
    setOscillation f T ≤ setOscillation f S := by
  obtain ⟨h_above, h_below⟩ := bdd_of_abs_le hM
  have h_img : f '' T ⊆ f '' S := Set.image_mono hTS
  have h_ne : (f '' T).Nonempty := hT.image f
  have h_sup : sSup (f '' T) ≤ sSup (f '' S) := csSup_le_csSup h_above h_ne h_img
  have h_inf : sInf (f '' S) ≤ sInf (f '' T) := csInf_le_csInf h_below h_ne h_img
  unfold setOscillation
  linarith

/--
Bounds `setOscillation f S` by `2 * M` when `|f x| ≤ M` on `S`.
-/
private lemma set_oscillation_le_two_mul {f : ℝ → ℝ} {S : Set ℝ} {M : ℝ}
    (hS : S.Nonempty) (hM : ∀ x ∈ S, |f x| ≤ M) :
    setOscillation f S ≤ 2 * M := by
  have h_ne : (f '' S).Nonempty := hS.image f
  have h_sup : sSup (f '' S) ≤ M := by
    refine csSup_le h_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (abs_le.mp (hM x hx)).2
  have h_inf : -M ≤ sInf (f '' S) := by
    refine le_csInf h_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (abs_le.mp (hM x hx)).1
  unfold setOscillation
  linarith

/--
Bounds `setOscillation f S` from a pointwise difference bound on `S`.
-/
private lemma set_oscillation_le_of_dist_le {f : ℝ → ℝ} {S : Set ℝ} {c : ℝ}
    (hS : S.Nonempty) (hdiff : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ c) :
    setOscillation f S ≤ c := by
  obtain ⟨x₀, hx₀⟩ := hS
  have h_ne : (f '' S).Nonempty := ⟨f x₀, x₀, hx₀, rfl⟩
  have h_bdd : BddAbove (f '' S) ∧ BddBelow (f '' S) := by
    refine ⟨⟨f x₀ + c, ?_⟩, ⟨f x₀ - c, ?_⟩⟩
    · rintro _ ⟨x, hx, rfl⟩
      have h := (abs_le.mp (hdiff x hx x₀ hx₀)).2
      linarith
    · rintro _ ⟨x, hx, rfl⟩
      have h := (abs_le.mp (hdiff x hx x₀ hx₀)).1
      linarith
  have h_le : ∀ y ∈ S, sSup (f '' S) - c ≤ f y := by
    intro y hy
    have h_sup : sSup (f '' S) ≤ f y + c := by
      refine csSup_le h_ne ?_
      rintro _ ⟨x, hx, rfl⟩
      have h := (abs_le.mp (hdiff x hx y hy)).2
      linarith
    linarith
  have h_inf : sSup (f '' S) - c ≤ sInf (f '' S) := by
    refine le_csInf h_ne ?_
    rintro _ ⟨y, hy, rfl⟩
    exact h_le y hy
  unfold setOscillation
  linarith

/--
Bounds `|f x - f y|` by `setOscillation f S` for all `x, y ∈ S`.
-/
private lemma abs_sub_le_set_oscillation {f : ℝ → ℝ} {S : Set ℝ} {M : ℝ}
    (hM : ∀ x ∈ S, |f x| ≤ M) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    |f x - f y| ≤ setOscillation f S := by
  obtain ⟨h_above, h_below⟩ := bdd_of_abs_le hM
  have hx_le : f x ≤ sSup (f '' S) := le_csSup h_above ⟨x, hx, rfl⟩
  have hx_ge : sInf (f '' S) ≤ f x := csInf_le h_below ⟨x, hx, rfl⟩
  have hy_le : f y ≤ sSup (f '' S) := le_csSup h_above ⟨y, hy, rfl⟩
  have hy_ge : sInf (f '' S) ≤ f y := csInf_le h_below ⟨y, hy, rfl⟩
  unfold setOscillation
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/--
Establishes that `pointwiseOscillation f a b x` is bounded above by the oscillation on any
open neighborhood `(x - δ, x + δ) ∩ [a, b]` with `δ > 0`.
-/
private lemma pointwise_oscillation_le {f : ℝ → ℝ} {a b x δ M : ℝ}
    (hM : ∀ t ∈ Set.Icc a b, |f t| ≤ M) (hx : x ∈ Set.Icc a b) (hδ : 0 < δ) :
    pointwiseOscillation f a b x ≤ setOscillation f (Set.Ioo (x - δ) (x + δ) ∩ Set.Icc a b) := by
  unfold pointwiseOscillation
  refine csInf_le ?_ ⟨δ, hδ, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  exact set_oscillation_nonneg ⟨x, ⟨by linarith [hr.out], by linarith [hr.out]⟩, hx⟩
    (fun t ht => hM t ht.2)

/--
Establishes nonnegativity of `pointwiseOscillation f a b x`.
-/
private lemma pointwise_oscillation_nonneg {f : ℝ → ℝ} {a b x M : ℝ}
    (hM : ∀ t ∈ Set.Icc a b, |f t| ≤ M) (hx : x ∈ Set.Icc a b) :
    0 ≤ pointwiseOscillation f a b x := by
  unfold pointwiseOscillation
  refine le_csInf ⟨setOscillation f (Set.Ioo (x - 1) (x + 1) ∩ Set.Icc a b), 1, by norm_num, rfl⟩ ?_
  rintro _ ⟨r, hr, rfl⟩
  exact set_oscillation_nonneg ⟨x, ⟨by linarith [hr.out], by linarith [hr.out]⟩, hx⟩
    (fun t ht => hM t ht.2)

/--
Establishes that for any `η > 0` with `pointwiseOscillation f a b x < η`, there exists `δ > 0`
such that `setOscillation f (Set.Ioo (x - δ) (x + δ) ∩ Set.Icc a b) < η`.
-/
private lemma exists_delta_of_pointwise_oscillation_lt {f : ℝ → ℝ} {a b x η : ℝ}
    (hlt : pointwiseOscillation f a b x < η) :
    ∃ δ : ℝ, 0 < δ ∧ setOscillation f (Set.Ioo (x - δ) (x + δ) ∩ Set.Icc a b) < η := by
  unfold pointwiseOscillation at hlt
  have hne : ((fun δ => setOscillation f (Set.Ioo (x - δ) (x + δ) ∩ Set.Icc a b)) '' Set.Ioi 0).Nonempty :=
    ⟨setOscillation f (Set.Ioo (x - 1) (x + 1) ∩ Set.Icc a b), 1, by norm_num, rfl⟩
  obtain ⟨y, ⟨δ, hδ, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hne hlt
  exact ⟨δ, hδ, hy⟩

/--
Establishes that `f` is continuous within `[a, b]` at `x` if and only if
`pointwiseOscillation f a b x = 0`.
-/
private lemma continuousWithinAt_iff_pointwise_oscillation_eq_zero {f : ℝ → ℝ} {a b x M : ℝ}
    (hM : ∀ t ∈ Set.Icc a b, |f t| ≤ M) (hx : x ∈ Set.Icc a b) :
    ContinuousWithinAt f (Set.Icc a b) x ↔ pointwiseOscillation f a b x = 0 := by
  constructor
  · intro hcont
    refine le_antisymm ?_ (pointwise_oscillation_nonneg hM hx)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    rw [Metric.continuousWithinAt_iff] at hcont
    obtain ⟨δ, hδ, hδ_bound⟩ := hcont (ε / 2) (by positivity)
    calc
      pointwiseOscillation f a b x
          ≤ setOscillation f (Set.Ioo (x - δ) (x + δ) ∩ Set.Icc a b) :=
            pointwise_oscillation_le hM hx hδ
      _ ≤ ε := by
            refine set_oscillation_le_of_dist_le
              ⟨x, ⟨by linarith, by linarith⟩, hx⟩ ?_
            intro u hu v hv
            have hu_dist : dist u x < δ := by
              rw [Real.dist_eq, abs_lt]
              exact ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩
            have hv_dist : dist v x < δ := by
              rw [Real.dist_eq, abs_lt]
              exact ⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩
            have hfu : |f u - f x| < ε / 2 := by
              simpa [Real.dist_eq] using hδ_bound hu.2 hu_dist
            have hfv : |f v - f x| < ε / 2 := by
              simpa [Real.dist_eq] using hδ_bound hv.2 hv_dist
            have htri : |f u - f v| ≤ |f u - f x| + |f v - f x| := by
              have h := abs_sub_le (f u) (f x) (f v)
              rwa [abs_sub_comm (f x) (f v)] at h
            linarith
  · intro hzero
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hlt : pointwiseOscillation f a b x < ε := by linarith
    obtain ⟨δ, hδ, hδ_osc⟩ := exists_delta_of_pointwise_oscillation_lt hlt
    refine ⟨δ, hδ, ?_⟩
    intro y hy hdist
    have hy_mem : y ∈ Set.Ioo (x - δ) (x + δ) ∩ Set.Icc a b := by
      rw [Real.dist_eq, abs_lt] at hdist
      exact ⟨⟨by linarith, by linarith⟩, hy⟩
    have hx_mem : x ∈ Set.Ioo (x - δ) (x + δ) ∩ Set.Icc a b :=
      ⟨⟨by linarith, by linarith⟩, hx⟩
    have h_abs : |f y - f x| ≤ setOscillation f (Set.Ioo (x - δ) (x + δ) ∩ Set.Icc a b) :=
      abs_sub_le_set_oscillation (S := Set.Ioo (x - δ) (x + δ) ∩ Set.Icc a b)
        (fun t ht => hM t ht.2) hy_mem hx_mem
    rw [Real.dist_eq]
    linarith

/--
Expresses `discontinuitySet f a b` as the countable union of `oscillationSet f a b (1 / (k + 1))`.
-/
private lemma discontinuitySet_eq_iUnion {f : ℝ → ℝ} {a b M : ℝ}
    (hM : ∀ t ∈ Set.Icc a b, |f t| ≤ M) :
    discontinuitySet f a b = ⋃ k : ℕ, oscillationSet f a b (1 / ((k : ℝ) + 1)) := by
  ext x
  simp only [discontinuitySet, oscillationSet, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨hx, hnot⟩
    have hne : pointwiseOscillation f a b x ≠ 0 := by
      intro h0
      exact hnot ((continuousWithinAt_iff_pointwise_oscillation_eq_zero hM hx).mpr h0)
    have hpos : 0 < pointwiseOscillation f a b x :=
      lt_of_le_of_ne (pointwise_oscillation_nonneg hM hx) (Ne.symm hne)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
    exact ⟨k, hx, le_of_lt hk⟩
  · rintro ⟨k, hx, hk⟩
    refine ⟨hx, ?_⟩
    intro hcont
    have h0 := (continuousWithinAt_iff_pointwise_oscillation_eq_zero hM hx).mp hcont
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith

/--
Establishes that `oscillationSet f a b η` is closed in `ℝ`.
-/
private lemma isClosed_oscillationSet {f : ℝ → ℝ} {a b η M : ℝ}
    (hM : ∀ t ∈ Set.Icc a b, |f t| ≤ M) :
    IsClosed (oscillationSet f a b η) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  by_cases hmem : x ∈ Set.Icc a b
  · have hlt : pointwiseOscillation f a b x < η := by
      by_contra hge
      push Not at hge
      exact hx ⟨hmem, hge⟩
    obtain ⟨δ, hδ, hδ_osc⟩ := exists_delta_of_pointwise_oscillation_lt hlt
    refine ⟨δ, hδ, ?_⟩
    intro y hy h_in
    have hy_ioo : y ∈ Set.Ioo (x - δ) (x + δ) := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      exact ⟨by linarith, by linarith⟩
    have hy_sub : ∃ r : ℝ, 0 < r ∧ Set.Ioo (y - r) (y + r) ⊆ Set.Ioo (x - δ) (x + δ) := by
      refine ⟨min (y - (x - δ)) (x + δ - y), lt_min (by linarith [hy_ioo.1]) (by linarith [hy_ioo.2]), ?_⟩
      intro t ht
      have h1 : t > y - (y - (x - δ)) := by linarith [ht.1, min_le_left (y - (x - δ)) (x + δ - y)]
      have h2 : t < y + (x + δ - y) := by linarith [ht.2, min_le_right (y - (x - δ)) (x + δ - y)]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨r, hr, hsub⟩ := hy_sub
    have h_osc_y : pointwiseOscillation f a b y ≤
        setOscillation f (Set.Ioo (x - δ) (x + δ) ∩ Set.Icc a b) := by
      calc
        pointwiseOscillation f a b y
            ≤ setOscillation f (Set.Ioo (y - r) (y + r) ∩ Set.Icc a b) :=
              pointwise_oscillation_le hM h_in.1 hr
        _ ≤ setOscillation f (Set.Ioo (x - δ) (x + δ) ∩ Set.Icc a b) :=
              set_oscillation_mono (Set.inter_subset_inter_left _ hsub)
                ⟨y, ⟨by linarith, by linarith⟩, h_in.1⟩
                (fun t ht => hM t ht.2)
    linarith [h_in.2]
  · have h_open : IsOpen (Set.Icc a b)ᶜ := isClosed_Icc.isOpen_compl
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp h_open x hmem
    exact ⟨δ, hδ, fun y hy h_in => hball hy h_in.1⟩

/--
Establishes the telescoping sum of subinterval lengths for any partition `p` of `[a, b]`.
-/
private lemma partition_sum_lengths {a b : ℝ} {n : ℕ} {p : Fin (n + 1) → ℝ}
    (hp : IsPartition a b n p) :
    ∑ i : Fin n, (p i.succ - p i.castSucc) = b - a := by
  have h_tel : ∀ m : ℕ, (g : ℕ → ℝ) → ∑ i ∈ Finset.range m, (g (i + 1) - g i) = g m - g 0 := by
    intro m g
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have h_sum : ∑ i : Fin n, (p i.succ - p i.castSucc) = p (Fin.last n) - p 0 := by
    let g : ℕ → ℝ := fun k => if h : k < n + 1 then p ⟨k, h⟩ else 0
    have h_eq : ∑ i : Fin n, (p i.succ - p i.castSucc) =
        ∑ i ∈ Finset.range n, (g (i + 1) - g i) := by
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have h1 : i + 1 < n + 1 := by omega
      have h0 : i < n + 1 := by omega
      simp only [hi, dite_true, g, h1, h0, Fin.succ, Fin.castSucc]
      rfl
    rw [h_eq, h_tel]
    simp [g, Fin.last]
  rw [h_sum, hp.1, hp.2.1]

/--
Establishes that for any partition `p` of `[a, b]` and any `x ∈ [a, b]`, either `x` is a
partition node or `x` lies in an open subinterval `(p i.castSucc, p i.succ)`.
-/
private lemma partition_mem_node_or_Ioo {a b x : ℝ} {n : ℕ} {p : Fin (n + 1) → ℝ}
    (hp : IsPartition a b n p) (hx : x ∈ Set.Icc a b) :
    (∃ j : Fin (n + 1), x = p j) ∨ ∃ i : Fin n, x ∈ Set.Ioo (p i.castSucc) (p i.succ) := by
  by_contra h
  push Not at h
  obtain ⟨h_node, h_ioo⟩ := h
  have h_step : ∀ k : ℕ, (hk : k < n + 1) → p ⟨k, hk⟩ < x := by
    intro k hk
    induction k with
    | zero =>
      have h0 : p 0 ≤ x := by rw [hp.1]; exact hx.1
      exact lt_of_le_of_ne h0 (Ne.symm (h_node 0))
    | succ m ih =>
      have hm : m < n + 1 := by omega
      have hm_lt : m < n := by omega
      have h_prev : p ⟨m, hm⟩ < x := ih hm
      have h_not_in := h_ioo ⟨m, hm_lt⟩
      have h_ge : p ⟨m + 1, hk⟩ ≤ x := by
        by_contra hgt
        push Not at hgt
        exact h_not_in ⟨h_prev, hgt⟩
      exact lt_of_le_of_ne h_ge (Ne.symm (h_node ⟨m + 1, hk⟩))
  have h_last := h_step n (by omega)
  have h_eq : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := rfl
  rw [h_eq, hp.2.1] at h_last
  linarith [hx.2]

/--
Establishes the forward direction of Lebesgue's criterion: if `f` satisfies the oscillation
criterion on `[a, b]`, then `discontinuitySet f a b` has Lebesgue measure zero.
-/
private lemma forward_direction {f : ℝ → ℝ} {a b M : ℝ}
    (hM : ∀ t ∈ Set.Icc a b, |f t| ≤ M)
    (h_int : IsRiemannIntegrableOsc f a b) :
    volume (discontinuitySet f a b) = 0 := by
  rw [discontinuitySet_eq_iUnion hM]
  refine measure_iUnion_null fun k => ?_
  set η : ℝ := 1 / ((k : ℝ) + 1)
  have hη : 0 < η := by positivity
  refine le_antisymm ?_ (zero_le)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rw [zero_add]
  set r : ℝ := (ε : ℝ)
  have hr : 0 < r := by exact_mod_cast hε
  have h_eps_eq : (ε : ENNReal) = ENNReal.ofReal r := by
    rw [ENNReal.ofReal_coe_nnreal]
  rw [h_eps_eq]
  obtain ⟨n, p, hp, hsum⟩ := h_int (η * r / 2) (by positivity)
  classical
  let I_idx : Finset (Fin n) :=
    Finset.univ.filter (fun i =>
      (oscillationSet f a b η ∩ Set.Ioo (p i.castSucc) (p i.succ)).Nonempty)
  have h_sub : oscillationSet f a b η ⊆
      (⋃ i ∈ I_idx, Set.Ioo (p i.castSucc) (p i.succ)) ∪
      (⋃ j : Fin (n + 1),
        Set.Ioo (p j - r / (4 * ((n : ℝ) + 1))) (p j + r / (4 * ((n : ℝ) + 1)))) := by
    intro x hx
    rcases partition_mem_node_or_Ioo hp hx.1 with ⟨j, rfl⟩ | ⟨i, hi⟩
    · right
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      have hpos : 0 < r / (4 * ((n : ℝ) + 1)) := by positivity
      exact ⟨by linarith, by linarith⟩
    · left
      refine Set.mem_iUnion₂.mpr ⟨i, ?_, hi⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨x, hx, hi⟩⟩
  have h_osc_bound : ∀ i ∈ I_idx, η ≤ setOscillation f (Set.Icc (p i.castSucc) (p i.succ)) := by
    intro i hi
    obtain ⟨x, hx, hxi⟩ := (Finset.mem_filter.mp hi).2
    let δ : ℝ := min (x - p i.castSucc) (p i.succ - x)
    have hδ : 0 < δ := lt_min (by linarith [hxi.1]) (by linarith [hxi.2])
    have h_sub_ioo : Set.Ioo (x - δ) (x + δ) ∩ Set.Icc a b ⊆
        Set.Icc (p i.castSucc) (p i.succ) := by
      intro t ht
      have h1 : p i.castSucc ≤ x - δ := by
        linarith [min_le_left (x - p i.castSucc) (p i.succ - x)]
      have h2 : x + δ ≤ p i.succ := by
        linarith [min_le_right (x - p i.castSucc) (p i.succ - x)]
      exact ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩
    calc
      η ≤ pointwiseOscillation f a b x := hx.2
      _ ≤ setOscillation f (Set.Ioo (x - δ) (x + δ) ∩ Set.Icc a b) :=
          pointwise_oscillation_le hM hx.1 hδ
      _ ≤ setOscillation f (Set.Icc (p i.castSucc) (p i.succ)) :=
          set_oscillation_mono h_sub_ioo
            ⟨x, ⟨by linarith, by linarith⟩, hx.1⟩
            (fun t ht => hM t (by
              have h_a : a ≤ p i.castSucc := by
                rw [← hp.1]; exact hp.2.2.monotone (Fin.zero_le _)
              have h_b : p i.succ ≤ b := by
                rw [← hp.2.1]; exact hp.2.2.monotone (Fin.le_last _)
              exact ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  have h_len_I : ∑ i ∈ I_idx, (p i.succ - p i.castSucc) < r / 2 := by
    have h1 : η * ∑ i ∈ I_idx, (p i.succ - p i.castSucc) ≤
        ∑ i ∈ I_idx,
          setOscillation f (Set.Icc (p i.castSucc) (p i.succ)) * (p i.succ - p i.castSucc) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hlen_nonneg : 0 ≤ p i.succ - p i.castSucc :=
        sub_nonneg.mpr (le_of_lt (hp.2.2 Fin.castSucc_lt_succ))
      exact mul_le_mul_of_nonneg_right (h_osc_bound i hi) hlen_nonneg
    have h2 : ∑ i ∈ I_idx,
        setOscillation f (Set.Icc (p i.castSucc) (p i.succ)) * (p i.succ - p i.castSucc) ≤
        oscillationSum f p := by
      unfold oscillationSum
      refine Finset.sum_le_univ_sum_of_nonneg fun i => ?_
      have h_a : a ≤ p i.castSucc := by rw [← hp.1]; exact hp.2.2.monotone (Fin.zero_le _)
      have h_b : p i.succ ≤ b := by rw [← hp.2.1]; exact hp.2.2.monotone (Fin.le_last _)
      have hlen_nonneg : 0 ≤ p i.succ - p i.castSucc :=
        sub_nonneg.mpr (le_of_lt (hp.2.2 Fin.castSucc_lt_succ))
      have h_osc_nn : 0 ≤ setOscillation f (Set.Icc (p i.castSucc) (p i.succ)) :=
        set_oscillation_nonneg
          ⟨p i.castSucc, le_rfl, le_of_lt (hp.2.2 Fin.castSucc_lt_succ)⟩
          (fun t ht => hM t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      exact mul_nonneg h_osc_nn hlen_nonneg
    have h3 : η * ∑ i ∈ I_idx, (p i.succ - p i.castSucc) < η * (r / 2) := by linarith
    exact lt_of_mul_lt_mul_left h3 (le_of_lt hη)
  have h_vol_I : volume (⋃ i ∈ I_idx, Set.Ioo (p i.castSucc) (p i.succ)) ≤
      ENNReal.ofReal (∑ i ∈ I_idx, (p i.succ - p i.castSucc)) := by
    calc
      volume (⋃ i ∈ I_idx, Set.Ioo (p i.castSucc) (p i.succ))
          ≤ ∑ i ∈ I_idx, volume (Set.Ioo (p i.castSucc) (p i.succ)) :=
            measure_biUnion_finset_le _ _
      _ = ∑ i ∈ I_idx, ENNReal.ofReal (p i.succ - p i.castSucc) := by
            simp [Real.volume_Ioo]
      _ = ENNReal.ofReal (∑ i ∈ I_idx, (p i.succ - p i.castSucc)) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro i _
            exact sub_nonneg.mpr (le_of_lt (hp.2.2 Fin.castSucc_lt_succ))
  have h_vol_J : volume (⋃ j : Fin (n + 1),
      Set.Ioo (p j - r / (4 * ((n : ℝ) + 1))) (p j + r / (4 * ((n : ℝ) + 1)))) ≤
      ENNReal.ofReal (r / 2) := by
    calc
      volume (⋃ j : Fin (n + 1),
          Set.Ioo (p j - r / (4 * ((n : ℝ) + 1))) (p j + r / (4 * ((n : ℝ) + 1))))
          ≤ ∑ j : Fin (n + 1),
              volume (Set.Ioo (p j - r / (4 * ((n : ℝ) + 1))) (p j + r / (4 * ((n : ℝ) + 1)))) :=
            measure_iUnion_fintype_le _ _
      _ = ∑ _j : Fin (n + 1), ENNReal.ofReal (r / (2 * ((n : ℝ) + 1))) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Real.volume_Ioo]
            congr 1
            have hne : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hne]
            ring
      _ = ENNReal.ofReal (∑ _j : Fin (n + 1), r / (2 * ((n : ℝ) + 1))) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro _ _
            positivity
      _ = ENNReal.ofReal (r / 2) := by
            congr 1
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            have hne : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hne]
  have h_sum_lt : (∑ i ∈ I_idx, (p i.succ - p i.castSucc)) + r / 2 < r := by linarith
  exact le_of_lt <| calc
    volume (oscillationSet f a b η)
        ≤ volume ((⋃ i ∈ I_idx, Set.Ioo (p i.castSucc) (p i.succ)) ∪
            (⋃ j : Fin (n + 1),
              Set.Ioo (p j - r / (4 * ((n : ℝ) + 1))) (p j + r / (4 * ((n : ℝ) + 1))))) :=
          measure_mono h_sub
    _ ≤ volume (⋃ i ∈ I_idx, Set.Ioo (p i.castSucc) (p i.succ)) +
          volume (⋃ j : Fin (n + 1),
            Set.Ioo (p j - r / (4 * ((n : ℝ) + 1))) (p j + r / (4 * ((n : ℝ) + 1)))) :=
          measure_union_le _ _
    _ ≤ ENNReal.ofReal (∑ i ∈ I_idx, (p i.succ - p i.castSucc)) + ENNReal.ofReal (r / 2) :=
          add_le_add h_vol_I h_vol_J
    _ = ENNReal.ofReal ((∑ i ∈ I_idx, (p i.succ - p i.castSucc)) + r / 2) := by
          rw [← ENNReal.ofReal_add]
          · refine Finset.sum_nonneg fun i _ => ?_
            exact sub_nonneg.mpr (le_of_lt (hp.2.2 Fin.castSucc_lt_succ))
          · positivity
    _ < ENNReal.ofReal r := ENNReal.ofReal_lt_ofReal_iff hr |>.mpr h_sum_lt

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)

/--
Establishes the forward direction of Lebesgue's criterion for Riemann integrability:
for any bounded function `f : ℝ → ℝ` on a non-degenerate compact interval `[a, b]`,
if `f` satisfies the Riemann integrability oscillation criterion, then the set of
discontinuities of `f` on `[a, b]` has Lebesgue measure zero.
-/
theorem lebesgue_criterion_forward
    (f : ℝ → ℝ)
    (a b M : ℝ)
    (h_order : a < b)
    (hM_pos : 0 < M)
    (h_bound : ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (h_int : IsRiemannIntegrableOsc f a b) :
    volume (discontinuitySet f a b) = 0 := by
  have _ : (Set.Icc a b).Nonempty := ⟨a, le_rfl, le_of_lt h_order⟩
  have _ : 0 < M := hM_pos
  exact forward_direction h_bound h_int

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that all premises of `lebesgue_criterion_forward` are jointly satisfiable by
a non-constant bounded function on a non-empty closed interval `[0, 1]`.
-/
lemma lebesgue_criterion_forward_witness :
    ∃ (f : ℝ → ℝ) (a b M : ℝ),
      a < b ∧
      0 < M ∧
      (∀ x ∈ Set.Icc a b, |f x| ≤ M) ∧
      IsRiemannIntegrableOsc f a b ∧
      (Set.Icc a b).Nonempty ∧
      (∃ t₁ ∈ Set.Icc a b, ∃ t₂ ∈ Set.Icc a b, f t₁ ≠ f t₂) := by
  refine ⟨id, 0, 1, 1, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [id_eq, abs_of_nonneg hx.1]
    exact hx.2
  · intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    let p : Fin (n + 1 + 1) → ℝ := fun k => (k : ℝ) / ((n : ℝ) + 1)
    have hp : IsPartition 0 1 (n + 1) p := by
      refine ⟨by simp [p], ?_, ?_⟩
      · simp [p, Fin.last]
        have hne : (n : ℝ) + 1 ≠ 0 := by positivity
        exact hne
      · intro i j hij
        simp only [p]
        exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hn_pos
    refine ⟨n + 1, p, hp, ?_⟩
    have h_each : ∀ i : Fin (n + 1),
        setOscillation id (Set.Icc (p i.castSucc) (p i.succ)) = 1 / ((n : ℝ) + 1) := by
      intro i
      have h_le : p i.castSucc ≤ p i.succ := le_of_lt (hp.2.2 Fin.castSucc_lt_succ)
      have h_img : id '' Set.Icc (p i.castSucc) (p i.succ) = Set.Icc (p i.castSucc) (p i.succ) := by
        simp
      unfold setOscillation
      rw [h_img, csSup_Icc h_le, csInf_Icc h_le]
      simp only [p, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    have h_sum : oscillationSum id p = 1 / ((n : ℝ) + 1) := by
      unfold oscillationSum
      calc
        ∑ i : Fin (n + 1), setOscillation id (Set.Icc (p i.castSucc) (p i.succ)) * (p i.succ - p i.castSucc)
            = ∑ i : Fin (n + 1), (1 / ((n : ℝ) + 1)) * (p i.succ - p i.castSucc) := by
              refine Finset.sum_congr rfl fun i _ => by rw [h_each i]
        _ = (1 / ((n : ℝ) + 1)) * ∑ i : Fin (n + 1), (p i.succ - p i.castSucc) := by
              rw [Finset.mul_sum]
        _ = (1 / ((n : ℝ) + 1)) * (1 - 0) := by
              rw [partition_sum_lengths hp]
        _ = 1 / ((n : ℝ) + 1) := by ring
    rw [h_sum]
    have h1 : 1 / ((n : ℝ) + 1) < 1 / (1 / ε) := by
      refine one_div_lt_one_div_of_lt (by positivity) ?_
      linarith
    simpa [one_div_one_div] using h1
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, by norm_num⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.set_oscillation_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms set_oscillation_const

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.pointwise_oscillation_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pointwise_oscillation_const

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.lebesgue_criterion_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lebesgue_criterion_forward

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.lebesgue_criterion_forward_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lebesgue_criterion_forward_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1
