-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.WeierstrassMonotoneConvergence
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.StandardComparisonTest
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 1 - Sequences and Series
# Target: Proposition: Rearrangement of Series
# Markdown Proof: [[Proof of the Series Rearrangement Proposition]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015
# Signature Fidelity Note: Part 1 formalizes absolute invariance under any bijection `σ : ℕ ≃ ℕ`
  for non-negative and absolutely convergent series, mirroring the Markdown proof's finite-sum
  bound and positive/negative decomposition. Part 2 formalizes the structural divergence of the
  positive and negative parts and infinitude of positive/negative terms for conditionally
  convergent series.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1

-- Zone 3: Supporting Definitions

/-- A sequence `a : ℕ → ℝ` converges to `L` in the standard `ε-N` sense. -/
def RearrConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N < n → |a n - L| < ε

/-- A series `∑ a_n` converges if its sequence of partial sums converges. -/
def RearrSeriesConverges (a : ℕ → ℝ) : Prop :=
  ∃ L : ℝ, RearrConvergesTo (partialSum a) L

/-- Helper converting a monotone bounded-above sequence into `RearrConvergesTo` via Weierstrass. -/
lemma monotone_bddAbove_convergesTo {a : ℕ → ℝ} (hmono : Monotone a)
    (hbnd : ∃ M : ℝ, ∀ n : ℕ, a n ≤ M) :
    ∃ L : ℝ, RearrConvergesTo a L := by
  obtain ⟨M, hM⟩ := hbnd
  have hbdd : BddAbove (Set.range a) := ⟨M, by rintro _ ⟨n, rfl⟩; exact hM n⟩
  have h_tendsto : Filter.Tendsto a Filter.atTop (nhds (sSup (Set.range a))) :=
    weierstrass_monotone_nondecreasing_tendsto_sSup a hmono hbdd
  refine ⟨sSup (Set.range a), ?_⟩
  rw [Metric.tendsto_atTop] at h_tendsto
  intro ε hε
  obtain ⟨N, hN⟩ := h_tendsto ε hε
  refine ⟨N, fun n hn => ?_⟩
  have := hN n (le_of_lt hn)
  simpa [Real.dist_eq] using this

/-- Positive part `x⁺_n := max (x n) 0`. -/
def posPart (x : ℕ → ℝ) (n : ℕ) : ℝ := max (x n) 0

/-- Negative part `x⁻_n := max (-x n) 0`. -/
def negPart (x : ℕ → ℝ) (n : ℕ) : ℝ := max (-x n) 0

/-- A series `∑ x_n` converges absolutely if `∑ |x_n|` converges. -/
def RearrAbsolutelyConvergent (x : ℕ → ℝ) : Prop :=
  RearrSeriesConverges (fun n => |x n|)

/-- A series `∑ x_n` converges conditionally if `∑ x_n` converges while `∑ |x_n|` diverges. -/
def ConditionallyConvergent (x : ℕ → ℝ) : Prop :=
  RearrSeriesConverges x ∧ ¬ RearrAbsolutelyConvergent x

-- Zone 4: Supporting Helper Lemmas

lemma posPart_nonneg (x : ℕ → ℝ) (n : ℕ) : 0 ≤ posPart x n :=
  le_max_right _ _

lemma negPart_nonneg (x : ℕ → ℝ) (n : ℕ) : 0 ≤ negPart x n :=
  le_max_right _ _

lemma posPart_le_abs (x : ℕ → ℝ) (n : ℕ) : posPart x n ≤ |x n| := by
  unfold posPart
  exact max_le (le_abs_self _) (abs_nonneg _)

lemma negPart_le_abs (x : ℕ → ℝ) (n : ℕ) : negPart x n ≤ |x n| := by
  unfold negPart
  exact max_le (neg_le_abs _) (abs_nonneg _)

lemma posPart_sub_negPart (x : ℕ → ℝ) (n : ℕ) :
    posPart x n - negPart x n = x n := by
  unfold posPart negPart
  rcases le_or_gt 0 (x n) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring

lemma abs_eq_posPart_add_negPart (x : ℕ → ℝ) (n : ℕ) :
    |x n| = posPart x n + negPart x n := by
  unfold posPart negPart
  rcases le_or_gt 0 (x n) with h | h
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [abs_of_neg h, max_eq_right (by linarith), max_eq_left (by linarith)]; ring

lemma abs_eq_two_posPart_sub (x : ℕ → ℝ) (n : ℕ) :
    |x n| = 2 * posPart x n - x n := by
  linarith [posPart_sub_negPart x n, abs_eq_posPart_add_negPart x n]

lemma abs_eq_two_negPart_add (x : ℕ → ℝ) (n : ℕ) :
    |x n| = 2 * negPart x n + x n := by
  linarith [posPart_sub_negPart x n, abs_eq_posPart_add_negPart x n]

lemma partialSum_mono_of_nonneg {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) :
    Monotone (partialSum x) := by
  intro n m hnm
  unfold partialSum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm) (fun k _ _ => hx k)

lemma partialSum_le_limit_of_nonneg {x : ℕ → ℝ} {S : ℝ}
    (hx : ∀ n, 0 ≤ x n) (hS : RearrConvergesTo (partialSum x) S) (n : ℕ) :
    partialSum x n ≤ S := by
  by_contra hlt
  push Not at hlt
  obtain ⟨N, hN⟩ := hS (partialSum x n - S) (by linarith)
  let m := max n (N + 1)
  have h1 : partialSum x n ≤ partialSum x m :=
    partialSum_mono_of_nonneg hx (le_max_left _ _)
  have h2 : |partialSum x m - S| < partialSum x n - S :=
    hN m (lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_right _ _))
  linarith [(abs_lt.mp h2).2]

lemma partialSum_rearrangement_le_partialSum_of_nonneg
    {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) (σ : ℕ ≃ ℕ) (m : ℕ) :
    ∃ N : ℕ, partialSum (fun k => x (σ k)) m ≤ partialSum x N := by
  let S : Finset ℕ := (Finset.range m).image σ
  refine ⟨S.sup id + 1, ?_⟩
  unfold partialSum
  have h_eq : ∑ k ∈ Finset.range m, x (σ k) = ∑ n ∈ S, x n := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact σ.injective hab
  rw [h_eq]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    rw [Finset.mem_range]
    have hle : n ≤ S.sup id := Finset.le_sup (f := id) hn
    omega
  · intro k _ _
    exact hx k

lemma partialSum_nonneg_le_of_rearrangement
    {x : ℕ → ℝ} {S S' : ℝ} (hx : ∀ n, 0 ≤ x n) (σ : ℕ ≃ ℕ)
    (hS : RearrConvergesTo (partialSum x) S)
    (hS' : RearrConvergesTo (partialSum (fun k => x (σ k))) S') :
    S' ≤ S := by
  by_contra hlt
  push Not at hlt
  obtain ⟨M, hM⟩ := hS' (S' - S) (by linarith)
  have h_close := hM (M + 1) (Nat.lt_succ_self M)
  obtain ⟨N, hN⟩ := partialSum_rearrangement_le_partialSum_of_nonneg hx σ (M + 1)
  have h_le : partialSum x N ≤ S := partialSum_le_limit_of_nonneg hx hS N
  linarith [(abs_lt.mp h_close).1]

lemma convergesTo_unique {a : ℕ → ℝ} {L₁ L₂ : ℝ}
    (h₁ : RearrConvergesTo a L₁) (h₂ : RearrConvergesTo a L₂) : L₁ = L₂ := by
  by_contra hne
  have hpos : 0 < |L₁ - L₂| / 2 := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := h₁ _ hpos
  obtain ⟨N₂, hN₂⟩ := h₂ _ hpos
  let n := max N₁ N₂ + 1
  have h1 := hN₁ n (by omega)
  have h2 := hN₂ n (by omega)
  have htri : |L₁ - L₂| ≤ |a n - L₁| + |a n - L₂| := by
    calc |L₁ - L₂| = |(L₁ - a n) + (a n - L₂)| := by ring_nf
      _ ≤ |L₁ - a n| + |a n - L₂| := abs_add_le _ _
      _ = |a n - L₁| + |a n - L₂| := by rw [abs_sub_comm L₁ (a n)]
  linarith

lemma series_add {x y : ℕ → ℝ} {X Y : ℝ}
    (hx : RearrConvergesTo (partialSum x) X) (hy : RearrConvergesTo (partialSum y) Y) :
    RearrConvergesTo (partialSum (fun n => x n + y n)) (X + Y) := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hy (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 := hN₁ n (lt_of_le_of_lt (le_max_left _ _) hn)
  have h2 := hN₂ n (lt_of_le_of_lt (le_max_right _ _) hn)
  have heq : partialSum (fun k => x k + y k) n = partialSum x n + partialSum y n := by
    simp [partialSum, Finset.sum_add_distrib]
  rw [heq]
  calc |(partialSum x n + partialSum y n) - (X + Y)|
      = |(partialSum x n - X) + (partialSum y n - Y)| := by ring_nf
    _ ≤ |partialSum x n - X| + |partialSum y n - Y| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

lemma series_diff {x y : ℕ → ℝ} {X Y : ℝ}
    (hx : RearrConvergesTo (partialSum x) X) (hy : RearrConvergesTo (partialSum y) Y) :
    RearrConvergesTo (partialSum (fun n => x n - y n)) (X - Y) := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hy (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 := hN₁ n (lt_of_le_of_lt (le_max_left _ _) hn)
  have h2 := hN₂ n (lt_of_le_of_lt (le_max_right _ _) hn)
  have heq : partialSum (fun k => x k - y k) n = partialSum x n - partialSum y n := by
    simp [partialSum, Finset.sum_sub_distrib]
  rw [heq]
  calc |(partialSum x n - partialSum y n) - (X - Y)|
      = |(partialSum x n - X) - (partialSum y n - Y)| := by ring_nf
    _ ≤ |partialSum x n - X| + |partialSum y n - Y| := abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

lemma series_const_mul (c : ℝ) {x : ℕ → ℝ} {X : ℝ}
    (hx : RearrConvergesTo (partialSum x) X) :
    RearrConvergesTo (partialSum (fun n => c * x n)) (c * X) := by
  by_cases hc : c = 0
  · subst hc
    intro ε hε
    refine ⟨0, fun n _ => ?_⟩
    simp [partialSum, hε]
  · intro ε hε
    have hcpos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨N, hN⟩ := hx (ε / |c|) (div_pos hε hcpos)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    have heq : partialSum (fun k => c * x k) n = c * partialSum x n := by
      simp [partialSum, Finset.mul_sum]
    rw [heq, ← mul_sub, abs_mul]
    calc |c| * |partialSum x n - X| < |c| * (ε / |c|) := mul_lt_mul_of_pos_left h1 hcpos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hcpos)

-- Zone 5: Primary Target Theorems (Proposition 1 & Proposition 2)

/-- Proposition 1 (Non-negative case): Every rearrangement of a convergent series of
    non-negative terms converges to the exact same sum. -/
theorem series_rearrangement_nonneg
    {x : ℕ → ℝ} {S : ℝ} (hx : ∀ n, 0 ≤ x n) (σ : ℕ ≃ ℕ)
    (hS : RearrConvergesTo (partialSum x) S) :
    RearrConvergesTo (partialSum (fun k => x (σ k))) S := by
  have hmono : Monotone (partialSum (fun k => x (σ k))) :=
    partialSum_mono_of_nonneg (fun k => hx (σ k))
  have hbnd : ∃ M : ℝ, ∀ m : ℕ, partialSum (fun k => x (σ k)) m ≤ M := by
    refine ⟨S, fun m => ?_⟩
    obtain ⟨N, hN⟩ := partialSum_rearrangement_le_partialSum_of_nonneg hx σ m
    exact le_trans hN (partialSum_le_limit_of_nonneg hx hS N)
  obtain ⟨S', hS'⟩ := monotone_bddAbove_convergesTo hmono hbnd
  have h_le : S' ≤ S := partialSum_nonneg_le_of_rearrangement hx σ hS hS'
  have h_ge : S ≤ S' := by
    have h_inv := partialSum_nonneg_le_of_rearrangement (x := fun k => x (σ k))
      (S := S') (S' := S) (fun k => hx (σ k)) σ.symm hS'
    have h_eq : (fun n => x (σ (σ.symm n))) = x := by
      funext n
      simp
    rw [h_eq] at h_inv
    exact h_inv hS
  have : S' = S := le_antisymm h_le h_ge
  rw [← this]
  exact hS'

/-- Proposition 1 (Absolute convergence invariance): Every rearrangement of an absolutely
    convergent series converges absolutely to the identical sum. -/
theorem series_rearrangement_abs
    {x : ℕ → ℝ} {S A : ℝ} (σ : ℕ ≃ ℕ)
    (hA : RearrConvergesTo (partialSum (fun n => |x n|)) A)
    (hS : RearrConvergesTo (partialSum x) S) :
    RearrConvergesTo (partialSum (fun k => |x (σ k)|)) A ∧
    RearrConvergesTo (partialSum (fun k => x (σ k))) S := by
  have hA_rearr : RearrConvergesTo (partialSum (fun k => |x (σ k)|)) A :=
    series_rearrangement_nonneg (fun n => abs_nonneg (x n)) σ hA
  have hpos_conv : RearrSeriesConverges (posPart x) :=
    monotone_bddAbove_convergesTo (partialSum_mono_of_nonneg (posPart_nonneg x))
      ⟨A, fun n => le_trans
        (Finset.sum_le_sum (fun k _ => posPart_le_abs x k))
        (partialSum_le_limit_of_nonneg (fun k => abs_nonneg (x k)) hA n)⟩
  have hneg_conv : RearrSeriesConverges (negPart x) :=
    monotone_bddAbove_convergesTo (partialSum_mono_of_nonneg (negPart_nonneg x))
      ⟨A, fun n => le_trans
        (Finset.sum_le_sum (fun k _ => negPart_le_abs x k))
        (partialSum_le_limit_of_nonneg (fun k => abs_nonneg (x k)) hA n)⟩
  obtain ⟨Sp, hSp⟩ := hpos_conv
  obtain ⟨Sn, hSn⟩ := hneg_conv
  have hSp_rearr : RearrConvergesTo (partialSum (fun k => posPart x (σ k))) Sp :=
    series_rearrangement_nonneg (posPart_nonneg x) σ hSp
  have hSn_rearr : RearrConvergesTo (partialSum (fun k => negPart x (σ k))) Sn :=
    series_rearrangement_nonneg (negPart_nonneg x) σ hSn
  have hdiff_orig : RearrConvergesTo (partialSum (fun n => posPart x n - negPart x n)) (Sp - Sn) :=
    series_diff hSp hSn
  have hdiff_orig_eq : (fun n => posPart x n - negPart x n) = x := by
    funext n
    exact posPart_sub_negPart x n
  rw [hdiff_orig_eq] at hdiff_orig
  have hS_eq : S = Sp - Sn := convergesTo_unique hS hdiff_orig
  have hdiff_rearr :
      RearrConvergesTo (partialSum (fun k => posPart x (σ k) - negPart x (σ k))) (Sp - Sn) :=
    series_diff hSp_rearr hSn_rearr
  have hdiff_rearr_eq :
      (fun k => posPart x (σ k) - negPart x (σ k)) = (fun k => x (σ k)) := by
    funext k
    exact posPart_sub_negPart x (σ k)
  rw [hdiff_rearr_eq, ← hS_eq] at hdiff_rearr
  exact ⟨hA_rearr, hdiff_rearr⟩

/-- Mathlib bridge: `Equiv.hasSum_iff` states that rearranging a summable series by any
    bijection `σ : ℕ ≃ ℕ` preserves `HasSum`. -/
theorem hasSum_rearrangement_equiv {x : ℕ → ℝ} {S : ℝ} (σ : ℕ ≃ ℕ)
    (h : HasSum x S) : HasSum (fun k => x (σ k)) S :=
  (σ.hasSum_iff (f := x) (a := S)).mpr h

/-- Proposition 2 (Step 8): In a conditionally convergent series, the series of positive
    parts diverges and the series of negative parts diverges. -/
theorem conditionally_convergent_pos_neg_diverge {x : ℕ → ℝ}
    (hx : ConditionallyConvergent x) :
    ¬ RearrSeriesConverges (posPart x) ∧ ¬ RearrSeriesConverges (negPart x) := by
  obtain ⟨⟨S, hS⟩, hnotabs⟩ := hx
  constructor
  · intro ⟨Sp, hSp⟩
    apply hnotabs
    refine ⟨2 * Sp - S, ?_⟩
    have h1 := series_diff (series_const_mul 2 hSp) hS
    have heq : (fun n => 2 * posPart x n - x n) = (fun n => |x n|) := by
      funext n
      exact (abs_eq_two_posPart_sub x n).symm
    rw [heq] at h1
    exact h1
  · intro ⟨Sn, hSn⟩
    apply hnotabs
    refine ⟨2 * Sn + S, ?_⟩
    have h1 := series_add (series_const_mul 2 hSn) hS
    have heq : (fun n => 2 * negPart x n + x n) = (fun n => |x n|) := by
      funext n
      exact (abs_eq_two_negPart_add x n).symm
    rw [heq] at h1
    exact h1

/-- Proposition 2 (Step 8, unboundedness): For a conditionally convergent series, the partial
    sums of both `posPart x` and `negPart x` are unbounded above. -/
theorem conditionally_convergent_pos_neg_unbounded {x : ℕ → ℝ}
    (hx : ConditionallyConvergent x) :
    (∀ M : ℝ, ∃ k : ℕ, M < partialSum (posPart x) k) ∧
    (∀ M : ℝ, ∃ k : ℕ, M < partialSum (negPart x) k) := by
  obtain ⟨hpos_div, hneg_div⟩ := conditionally_convergent_pos_neg_diverge hx
  constructor
  · intro M
    by_contra hall
    push Not at hall
    exact hpos_div (monotone_bddAbove_convergesTo
      (partialSum_mono_of_nonneg (posPart_nonneg x)) ⟨M, hall⟩)
  · intro M
    by_contra hall
    push Not at hall
    exact hneg_div (monotone_bddAbove_convergesTo
      (partialSum_mono_of_nonneg (negPart_nonneg x)) ⟨M, hall⟩)

/-- Proposition 2: A conditionally convergent series has infinitely many strictly positive
    terms and infinitely many strictly negative terms. -/
theorem conditionally_convergent_infinite_pos_neg {x : ℕ → ℝ}
    (hx : ConditionallyConvergent x) :
    {n : ℕ | 0 < x n}.Infinite ∧ {n : ℕ | x n < 0}.Infinite := by
  obtain ⟨hpos_unb, hneg_unb⟩ := conditionally_convergent_pos_neg_unbounded hx
  constructor
  · intro hfin
    let s : Finset ℕ := hfin.toFinset
    let M : ℝ := ∑ n ∈ s, posPart x n
    obtain ⟨k, hk⟩ := hpos_unb M
    have hle : partialSum (posPart x) k ≤ M := by
      unfold partialSum
      calc ∑ n ∈ Finset.range k, posPart x n
          = ∑ n ∈ (Finset.range k).filter (fun n => 0 < x n), posPart x n := by
            symm
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro n _ hn
            simp only [Finset.mem_filter, not_and, not_lt] at hn
            have hxn : x n ≤ 0 := hn (by assumption)
            exact max_eq_right hxn
        _ ≤ ∑ n ∈ s, posPart x n := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro n hn
              simp only [Finset.mem_filter] at hn
              exact hfin.mem_toFinset.mpr hn.2
            · intro n _ _
              exact posPart_nonneg x n
    linarith
  · intro hfin
    let s : Finset ℕ := hfin.toFinset
    let M : ℝ := ∑ n ∈ s, negPart x n
    obtain ⟨k, hk⟩ := hneg_unb M
    have hle : partialSum (negPart x) k ≤ M := by
      unfold partialSum
      calc ∑ n ∈ Finset.range k, negPart x n
          = ∑ n ∈ (Finset.range k).filter (fun n => x n < 0), negPart x n := by
            symm
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro n _ hn
            simp only [Finset.mem_filter, not_and, not_lt] at hn
            have hxn : 0 ≤ x n := hn (by assumption)
            exact max_eq_right (by linarith)
        _ ≤ ∑ n ∈ s, negPart x n := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro n hn
              simp only [Finset.mem_filter] at hn
              exact hfin.mem_toFinset.mpr hn.2
            · intro n _ _
              exact negPart_nonneg x n
    linarith

-- Zone 6: Non-Vacuity Witness and Axiom Check

/-- Non-vacuity witness: the Kronecker-delta series `x n = if n = 0 then 1 else 0`
    converges absolutely to `1` and stays convergent to `1` under any bijection `σ : ℕ ≃ ℕ`. -/
theorem series_rearrangement_witness (σ : ℕ ≃ ℕ) :
    let x : ℕ → ℝ := fun n => if n = 0 then 1 else 0
    RearrConvergesTo (partialSum (fun k => |x (σ k)|)) 1 ∧
    RearrConvergesTo (partialSum (fun k => x (σ k))) 1 := by
  intro x
  have hS : RearrConvergesTo (partialSum x) 1 := by
    intro ε hε
    refine ⟨0, fun n hn => ?_⟩
    have hsum : partialSum x n = 1 := by
      unfold partialSum
      rw [Finset.sum_eq_single 0]
      · simp [x]
      · intro b _ hb
        simp [x, hb]
      · intro h0
        simp only [Finset.mem_range] at h0
        omega
    rw [hsum]
    simpa using hε
  have hA : RearrConvergesTo (partialSum (fun n => |x n|)) 1 := by
    have heq : (fun n => |x n|) = x := by
      funext n
      by_cases hn : n = 0 <;> simp [x, hn]
    rw [heq]
    exact hS
  exact series_rearrangement_abs σ hA hS

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.series_rearrangement_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms series_rearrangement_abs

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.series_rearrangement_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms series_rearrangement_witness

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1
