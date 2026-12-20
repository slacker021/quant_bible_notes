-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 4 - Convex Functions and Classical Inequalities
# Target: Theorem: Midpoint-Convexity Characterization of Continuous Mappings
# Markdown Proof: [[Proof of Midpoint-Convexity Characterization of Continuous Mappings]]
# Primary Source: J. L. W. V. Jensen, *Sur les fonctions convexes et les inégalités entre les
  valeurs moyennes*, Acta Mathematica 30 (1906), 175–193.
# Signature Fidelity Note: Formalizes the characterization directly following the two-stage
  proof in the markdown note:
  1. `midpoint_convex_dyadic_le`: by induction on `k : ℕ`, midpoint convexity on a convex set
     `s : Set ℝ` implies the convexity inequality for all dyadic weights `m / 2 ^ k` (`m ≤ 2 ^ k`).
  2. `midpoint_convex_continuous_convexOn`: if `f : ℝ → ℝ` is continuous on a convex set `s`
     and midpoint-convex on `s`, then `ConvexOn ℝ s f`.
  3. `midpoint_convex_continuous_convexOn_Ioo`: direct corollary on an open interval `Set.Ioo a b`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4

-- Zone 3: Supporting Helper Lemmas (Internal Derivation)
private lemma convex_combo_mem {s : Set ℝ} (hs : Convex ℝ s)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ s) (hx₂ : x₂ ∈ s)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * x₁ + t * x₂ ∈ s := by
  have := hs hx₁ hx₂ (by linarith : 0 ≤ 1 - t) ht0 (by ring : (1 - t) + t = 1)
  simpa only [smul_eq_mul] using this

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Stage 1 (Dyadic Convexity): if `f : ℝ → ℝ` is midpoint-convex on a convex set `s ⊆ ℝ`,
then the convexity inequality holds for every dyadic rational `m / 2 ^ k` with `m ≤ 2 ^ k`.
-/
theorem midpoint_convex_dyadic_le
    {s : Set ℝ}
    {f : ℝ → ℝ}
    (hs : Convex ℝ s)
    (hmid : ∀ x₁ ∈ s, ∀ x₂ ∈ s, f ((x₁ + x₂) / 2) ≤ (f x₁ + f x₂) / 2)
    (k : ℕ) :
    ∀ m : ℕ, m ≤ 2 ^ k → ∀ x₁ ∈ s, ∀ x₂ ∈ s,
      f ((1 - (m : ℝ) / (2 : ℝ) ^ k) * x₁ + ((m : ℝ) / (2 : ℝ) ^ k) * x₂) ≤
        (1 - (m : ℝ) / (2 : ℝ) ^ k) * f x₁ + ((m : ℝ) / (2 : ℝ) ^ k) * f x₂ := by
  induction k with
  | zero =>
    intro m hm x₁ _ x₂ _
    have hm' : m = 0 ∨ m = 1 := by omega
    rcases hm' with rfl | rfl <;> norm_num
  | succ k ih =>
    intro m hm x₁ hx₁ x₂ hx₂
    by_cases heven : m % 2 = 0
    · obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j := ⟨m / 2, by omega⟩
      have hj : j ≤ 2 ^ k := by
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      have hfrac : ((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) = (j : ℝ) / (2 : ℝ) ^ k := by
        push_cast
        ring_nf
      rw [hfrac]
      exact ih j hj x₁ hx₁ x₂ hx₂
    · obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j + 1 := ⟨m / 2, by omega⟩
      have hj : j ≤ 2 ^ k := by
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      have hj1 : j + 1 ≤ 2 ^ k := by
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      set t₁ : ℝ := (j : ℝ) / (2 : ℝ) ^ k
      set t₂ : ℝ := ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k
      set t : ℝ := ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)
      have ht_avg : t = (t₁ + t₂) / 2 := by
        dsimp only [t, t₁, t₂]
        push_cast
        ring
      have ht₁_mem : (1 - t₁) * x₁ + t₁ * x₂ ∈ s := by
        refine convex_combo_mem hs hx₁ hx₂ ?_ ?_
        · positivity
        · dsimp only [t₁]
          rw [div_le_one (by positivity)]
          exact_mod_cast hj
      have ht₂_mem : (1 - t₂) * x₁ + t₂ * x₂ ∈ s := by
        refine convex_combo_mem hs hx₁ hx₂ ?_ ?_
        · positivity
        · dsimp only [t₂]
          rw [div_le_one (by positivity)]
          exact_mod_cast hj1
      have harg : (1 - t) * x₁ + t * x₂ =
          (((1 - t₁) * x₁ + t₁ * x₂) + ((1 - t₂) * x₁ + t₂ * x₂)) / 2 := by
        rw [ht_avg]
        ring
      have hstep1 := hmid _ ht₁_mem _ ht₂_mem
      have hih₁ := ih j hj x₁ hx₁ x₂ hx₂
      have hih₂ := ih (j + 1) hj1 x₁ hx₁ x₂ hx₂
      rw [harg]
      calc
        f ((((1 - t₁) * x₁ + t₁ * x₂) + ((1 - t₂) * x₁ + t₂ * x₂)) / 2)
            ≤ (f ((1 - t₁) * x₁ + t₁ * x₂) + f ((1 - t₂) * x₁ + t₂ * x₂)) / 2 := hstep1
        _ ≤ (((1 - t₁) * f x₁ + t₁ * f x₂) + ((1 - t₂) * f x₁ + t₂ * f x₂)) / 2 := by
              linarith
        _ = (1 - t) * f x₁ + t * f x₂ := by
              rw [ht_avg]
              ring

/--
Stage 2 (Midpoint-Convexity Characterization of Continuous Mappings):
If `f : ℝ → ℝ` is continuous and midpoint-convex on a convex set `s ⊆ ℝ`,
then `f` is convex on `s`.
-/
theorem midpoint_convex_continuous_convexOn
    {s : Set ℝ}
    {f : ℝ → ℝ}
    (hs : Convex ℝ s)
    (hcont : ContinuousOn f s)
    (hmid : ∀ x₁ ∈ s, ∀ x₂ ∈ s, f ((x₁ + x₂) / 2) ≤ (f x₁ + f x₂) / 2) :
    ConvexOn ℝ s f := by
  refine ⟨hs, ?_⟩
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  have hb_le : b ≤ 1 := by linarith
  simp only [smul_eq_mul]
  let seq : ℕ → ℝ := fun k => (Nat.floor (b * (2 : ℝ) ^ k) : ℝ) / (2 : ℝ) ^ k
  have hseq_le : ∀ k, seq k ≤ b := by
    intro k
    dsimp only [seq]
    rw [div_le_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)
  have hseq_ge : ∀ k, b - ((1 : ℝ) / 2) ^ k ≤ seq k := by
    intro k
    dsimp only [seq]
    have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hlt : b * (2 : ℝ) ^ k - 1 < (Nat.floor (b * (2 : ℝ) ^ k) : ℝ) := by
      linarith [Nat.lt_floor_add_one (b * (2 : ℝ) ^ k)]
    have hdiv : b - 1 / (2 : ℝ) ^ k ≤ (Nat.floor (b * (2 : ℝ) ^ k) : ℝ) / (2 : ℝ) ^ k := by
      rw [le_div_iff₀ hpow]
      have : (b - 1 / (2 : ℝ) ^ k) * (2 : ℝ) ^ k = b * (2 : ℝ) ^ k - 1 := by
        field_simp
      linarith
    simpa only [one_div_pow] using hdiv
  have hseq_nonneg : ∀ k, 0 ≤ seq k := fun k => by
    dsimp only [seq]
    positivity
  have hseq_le_one : ∀ k, seq k ≤ 1 := fun k => (hseq_le k).trans hb_le
  have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds b) := by
    have hpow0 : Filter.Tendsto (fun k : ℕ => ((1 : ℝ) / 2) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlower : Filter.Tendsto (fun k : ℕ => b - ((1 : ℝ) / 2) ^ k) Filter.atTop (nhds b) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hpow0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds hseq_ge hseq_le
  have hpoint_tendsto :
      Filter.Tendsto (fun k => (1 - seq k) * x₁ + seq k * x₂) Filter.atTop
        (nhds ((1 - b) * x₁ + b * x₂)) :=
    ((tendsto_const_nhds.sub hseq_tendsto).mul tendsto_const_nhds).add
      (hseq_tendsto.mul tendsto_const_nhds)
  have hpoint_mem : ∀ k, (1 - seq k) * x₁ + seq k * x₂ ∈ s := fun k =>
    convex_combo_mem hs hx₁ hx₂ (hseq_nonneg k) (hseq_le_one k)
  have htarget_mem : (1 - b) * x₁ + b * x₂ ∈ s :=
    convex_combo_mem hs hx₁ hx₂ hb hb_le
  have hlhs_tendsto :
      Filter.Tendsto (fun k => f ((1 - seq k) * x₁ + seq k * x₂)) Filter.atTop
        (nhds (f ((1 - b) * x₁ + b * x₂))) :=
    (hcont _ htarget_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpoint_tendsto
        (Filter.Eventually.of_forall hpoint_mem))
  have hrhs_tendsto :
      Filter.Tendsto (fun k => (1 - seq k) * f x₁ + seq k * f x₂) Filter.atTop
        (nhds ((1 - b) * f x₁ + b * f x₂)) :=
    ((tendsto_const_nhds.sub hseq_tendsto).mul tendsto_const_nhds).add
      (hseq_tendsto.mul tendsto_const_nhds)
  have hineq : ∀ k,
      f ((1 - seq k) * x₁ + seq k * x₂) ≤ (1 - seq k) * f x₁ + seq k * f x₂ := by
    intro k
    have hm_le : Nat.floor (b * (2 : ℝ) ^ k) ≤ 2 ^ k := by
      have h1 : b * (2 : ℝ) ^ k ≤ ((2 ^ k : ℕ) : ℝ) := by
        push_cast
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
      exact Nat.floor_le_of_le h1
    exact midpoint_convex_dyadic_le hs hmid k (Nat.floor (b * (2 : ℝ) ^ k)) hm_le x₁ hx₁ x₂ hx₂
  exact le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto (Filter.Eventually.of_forall hineq)

/--
Corollary on an open interval `(a, b) ⊆ ℝ`: if `f : ℝ → ℝ` is continuous and midpoint-convex
on `Set.Ioo a b`, then `f` is convex on `Set.Ioo a b`.
-/
theorem midpoint_convex_continuous_convexOn_Ioo
    {a b : ℝ}
    {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioo a b))
    (hmid : ∀ x₁ ∈ Set.Ioo a b, ∀ x₂ ∈ Set.Ioo a b,
      f ((x₁ + x₂) / 2) ≤ (f x₁ + f x₂) / 2) :
    ConvexOn ℝ (Set.Ioo a b) f :=
  midpoint_convex_continuous_convexOn (convex_Ioo a b) hcont hmid

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `midpoint_convex_continuous_convexOn_Ioo` are jointly satisfiable
on a non-trivial open interval with `f(x) = x ^ 2` on `Set.Ioo (0 : ℝ) 2`.
-/
lemma midpoint_convex_continuous_witness :
    ∃ (a b : ℝ) (f : ℝ → ℝ),
      a < b ∧
      ContinuousOn f (Set.Ioo a b) ∧
      (∀ x₁ ∈ Set.Ioo a b, ∀ x₂ ∈ Set.Ioo a b,
        f ((x₁ + x₂) / 2) ≤ (f x₁ + f x₂) / 2) := by
  refine ⟨0, 2, fun x => x ^ 2, by norm_num, (continuous_pow 2).continuousOn, ?_⟩
  intro x₁ _ x₂ _
  nlinarith [sq_nonneg (x₁ - x₂)]

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.midpoint_convex_dyadic_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms midpoint_convex_dyadic_le

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.midpoint_convex_continuous_convexOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms midpoint_convex_continuous_convexOn

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.midpoint_convex_continuous_convexOn_Ioo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms midpoint_convex_continuous_convexOn_Ioo

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4
