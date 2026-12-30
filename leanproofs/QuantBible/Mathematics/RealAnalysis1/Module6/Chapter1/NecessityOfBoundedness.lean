/-
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 1
# Target: Theorem: Necessity of Boundedness for Riemann Integrability
# Markdown Proof: [[Proof of the Necessity of Boundedness for Riemann Integrability]]
# Primary Source: Zorich, *Mathematical Analysis I*, 2016, Section 6.1.1 (ISBN: 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The Riemann integrability hypothesis is formulated directly via the ε-δ limit of
  marked-partition Riemann sums over uniform and general strictly ordered partitions
  of `[a, b]`, matching the Markdown derivation.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Archimedean
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Real.Embedding
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1

-- Zone 3: Novel Domain Definitions and Bridge Lemmas

/--
Asserts that `f` admits `I` as its Riemann integral on `[a, b]` in the
marked-partition (mesh-fineness) sense: for every `ε > 0`, there exists `δ > 0`
such that every strictly ordered partition of `[a, b]` with mesh strictly less
than `δ` and every choice of sample tags in its subintervals yields a Riemann
sum within `ε` of `I`.

**Reference:** Zorich, *Mathematical Analysis I*, 2016, Section 6.1.1,
Definition 1, ISBN: `978-3-662-48790-7`.
-/
def HasRiemannIntegral (f : ℝ → ℝ) (a b I : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) (_hn : 0 < n) (x : Fin (n + 1) → ℝ) (ξ : Fin n → ℝ),
        x 0 = a →
        x (Fin.last n) = b →
        (∀ i : Fin n, x i.castSucc < x i.succ) →
        (∀ i : Fin n, x i.succ - x i.castSucc < δ) →
        (∀ i : Fin n, x i.castSucc ≤ ξ i ∧ ξ i ≤ x i.succ) →
        |∑ i : Fin n, f (ξ i) * (x i.succ - x i.castSucc) - I| < ε

/--
Verifies that any constant function `fun _ => c` satisfies `HasRiemannIntegral`
on `[a, b]` with integral `c * (b - a)`, matching the standard elementary value.
-/
lemma has_riemann_integral_const (c a b : ℝ) :
    HasRiemannIntegral (fun _ => c) a b (c * (b - a)) := by
  intro ε hε
  refine ⟨1, by norm_num, ?_⟩
  intro n _hn x ξ hx0 hxn _hord _hmesh _htags
  have h_telescope : ∑ i : Fin n, (x i.succ - x i.castSucc) = b - a := by
    have h_aux : ∀ (m : ℕ) (g : Fin (m + 1) → ℝ),
        ∑ i : Fin m, (g i.succ - g i.castSucc) = g (Fin.last m) - g 0 := by
      intro m
      induction m with
      | zero =>
        intro g
        simp
      | succ m ih =>
        intro g
        rw [Fin.sum_univ_castSucc]
        have h_ih := ih (fun j => g j.castSucc)
        simp only [Fin.succ_castSucc] at *
        have h_last : (Fin.last m).castSucc = (Fin.last m).castSucc := rfl
        rw [h_ih]
        have h_eq : (Fin.last m).succ = Fin.last (m + 1) := rfl
        have h_zero : (Fin.castSucc (0 : Fin (m + 1))) = (0 : Fin (m + 2)) := rfl
        rw [h_eq, h_zero]
        ring
    rw [h_aux n x, hxn, hx0]
  have h_riemann :
      ∑ i : Fin n, c * (x i.succ - x i.castSucc) = c * (b - a) := by
    rw [← Finset.mul_sum, h_telescope]
  rw [h_riemann, sub_self, abs_zero]
  exact hε

-- Zone 4: Private Algebraic Helper Lemmas

/--
Shows that every point of `[a, b]` belongs to some closed subinterval
`[x i.castSucc, x i.succ]` of a strictly ordered partition with endpoints
`x 0 = a` and `x (Fin.last n) = b`.
-/
private lemma mem_subinterval_of_mem_Icc
    {n : ℕ} (hn : 0 < n) (x : Fin (n + 1) → ℝ) (a b y : ℝ)
    (hx0 : x 0 = a)
    (hxn : x (Fin.last n) = b)
    (hord : ∀ i : Fin n, x i.castSucc < x i.succ)
    (hy : a ≤ y ∧ y ≤ b) :
    ∃ i : Fin n, x i.castSucc ≤ y ∧ y ≤ x i.succ := by
  classical
  let P : Fin (n + 1) → Prop := fun j => y ≤ x j
  have h_nonempty : (Finset.univ.filter P).Nonempty := by
    refine ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    dsimp [P]
    rw [hxn]
    exact hy.2
  let j₀ : Fin (n + 1) := (Finset.univ.filter P).min' h_nonempty
  have hj₀_mem : j₀ ∈ Finset.univ.filter P := Finset.min'_mem _ h_nonempty
  have hj₀_ge : y ≤ x j₀ := (Finset.mem_filter.mp hj₀_mem).2
  by_cases hj₀_zero : j₀.val = 0
  · have h_eq : j₀ = 0 := Fin.ext hj₀_zero
    rw [h_eq, hx0] at hj₀_ge
    refine ⟨⟨0, hn⟩, ?_, ?_⟩
    · have h0_eq : (⟨0, hn⟩ : Fin n).castSucc = 0 := Fin.ext rfl
      rw [h0_eq, hx0]
      exact hy.1
    · have h0_lt := hord ⟨0, hn⟩
      have h0_eq : (⟨0, hn⟩ : Fin n).castSucc = 0 := Fin.ext rfl
      rw [h0_eq, hx0] at h0_lt
      linarith [hy.1, hj₀_ge]
  · have hj₀_pos : 0 < j₀.val := Nat.pos_of_ne_zero hj₀_zero
    let k : Fin n := ⟨j₀.val - 1, by omega⟩
    have hk_succ : k.succ = j₀ := Fin.ext (by simp [k]; omega)
    have hk_lt_j₀ : k.castSucc < j₀ := by
      rw [Fin.lt_def]
      exact Nat.sub_lt hj₀_pos Nat.one_pos
    have hk_not_mem : k.castSucc ∉ Finset.univ.filter P := by
      intro hmem
      exact not_lt_of_ge (Finset.min'_le _ _ hmem) hk_lt_j₀
    have hk_le : x k.castSucc ≤ y := by
      have : ¬ (y ≤ x k.castSucc) := fun h =>
        hk_not_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      linarith
    exact ⟨k, hk_le, by rw [hk_succ]; exact hj₀_ge⟩

/--
Shows that if `f` is unbounded on `[a, b]`, then for any strictly ordered
partition of `[a, b]` into `n > 0` subintervals, `f` is unbounded on at least
one subinterval `[x k.castSucc, x k.succ]`.
-/
private lemma exists_unbounded_subinterval
    {f : ℝ → ℝ} {n : ℕ} (hn : 0 < n) (x : Fin (n + 1) → ℝ) (a b : ℝ)
    (hx0 : x 0 = a)
    (hxn : x (Fin.last n) = b)
    (hord : ∀ i : Fin n, x i.castSucc < x i.succ)
    (hunbdd : ¬ ∃ M : ℝ, ∀ y ∈ Set.Icc a b, |f y| ≤ M) :
    ∃ k : Fin n, ∀ B : ℝ, ∃ ξ ∈ Set.Icc (x k.castSucc) (x k.succ), B < |f ξ| := by
  classical
  by_contra h_all_bdd
  push Not at h_all_bdd
  choose M hM using h_all_bdd
  have h_fin_nonempty : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let M_global : ℝ := Finset.univ.sup' h_fin_nonempty M
  apply hunbdd
  refine ⟨M_global, ?_⟩
  intro y hy
  obtain ⟨i, hi_le, hi_ge⟩ := mem_subinterval_of_mem_Icc hn x a b y hx0 hxn hord hy
  have h_local : |f y| ≤ M i := hM i y ⟨hi_le, hi_ge⟩
  have h_max : M i ≤ M_global := Finset.le_sup' M (Finset.mem_univ i)
  linarith

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)

/--
Establishes that every function Riemann integrable on a non-degenerate closed
interval `[a, b]` is bounded on `[a, b]`.
-/
theorem necessity_of_boundedness
    (f : ℝ → ℝ)
    (a b I : ℝ)
    (h_order : a < b)
    (h_int : HasRiemannIntegral f a b I) :
    ∃ M : ℝ, ∀ y ∈ Set.Icc a b, |f y| ≤ M := by
  classical
  by_contra h_unbdd
  -- Milestone 1: Apply the Riemann integrability criterion with tolerance `ε = 1`.
  obtain ⟨δ, hδ_pos, h_riem⟩ := h_int 1 (by norm_num)
  -- Milestone 2: Choose a uniform partition with mesh `(b - a) / n < δ`.
  obtain ⟨n, hn_gt⟩ := exists_nat_gt ((b - a) / δ)
  have h_ba_pos : 0 < b - a := sub_pos.mpr h_order
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := lt_trans (div_pos h_ba_pos hδ_pos) hn_gt
  have hn_pos : 0 < n := by exact_mod_cast hn_pos_real
  let h : ℝ := (b - a) / (n : ℝ)
  have hh_pos : 0 < h := div_pos h_ba_pos hn_pos_real
  have hh_lt_δ : h < δ := by
    rw [div_lt_iff₀ hn_pos_real]
    have h_mul : (b - a) / δ * δ < (n : ℝ) * δ :=
      mul_lt_mul_of_pos_right hn_gt hδ_pos
    rw [div_mul_cancel₀ _ (ne_of_gt hδ_pos)] at h_mul
    linarith
  let x : Fin (n + 1) → ℝ := fun i => a + (i.val : ℝ) * h
  have hx0 : x 0 = a := by simp [x]
  have hxn : x (Fin.last n) = b := by
    simp only [x, Fin.val_last, h]
    rw [mul_div_cancel₀ _ (ne_of_gt hn_pos_real)]
    ring
  have h_step : ∀ i : Fin n, x i.succ - x i.castSucc = h := by
    intro i
    simp only [x, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  have h_ord : ∀ i : Fin n, x i.castSucc < x i.succ := by
    intro i
    linarith [h_step i, hh_pos]
  have h_mesh : ∀ i : Fin n, x i.succ - x i.castSucc < δ := by
    intro i
    rw [h_step i]
    exact hh_lt_δ
  -- Milestone 3: Locate a subinterval `[x k, x (k + 1)]` on which `f` is unbounded.
  obtain ⟨k, hk_unbdd⟩ :=
    exists_unbounded_subinterval hn_pos x a b hx0 hxn h_ord h_unbdd
  -- Milestone 4: Fix sample tags on all subintervals except `k`, forming `S*`.
  let S_star : ℝ :=
    ∑ i ∈ Finset.univ.erase k, f (x i.castSucc) * (x i.succ - x i.castSucc)
  -- Milestone 5: Choose `ξ_k ∈ [x k, x (k + 1)]` with `|f ξ_k| > (|S* - I| + 2) / Δx_k`.
  have h_dx_pos : 0 < x k.succ - x k.castSucc := by
    rw [h_step k]
    exact hh_pos
  have h_dx_ne : x k.succ - x k.castSucc ≠ 0 := ne_of_gt h_dx_pos
  let B : ℝ := (|S_star - I| + 2) / (x k.succ - x k.castSucc)
  obtain ⟨ξ_k, hξk_mem, hξk_large⟩ := hk_unbdd B
  -- Milestone 6: Assemble the marked partition `(P, ξ)` and verify tag membership.
  let ξ : Fin n → ℝ := fun i => if i = k then ξ_k else x i.castSucc
  have h_tags : ∀ i : Fin n, x i.castSucc ≤ ξ i ∧ ξ i ≤ x i.succ := by
    intro i
    by_cases hik : i = k
    · subst hik
      simpa [ξ] using hξk_mem
    · simp only [ξ, ite_eq_right hik]
      exact ⟨le_rfl, le_of_lt (h_ord i)⟩
  -- Milestone 7: Decompose the Riemann sum into the `k`-th term and `S*`.
  have h_sum_split :
      ∑ i : Fin n, f (ξ i) * (x i.succ - x i.castSucc) =
        f ξ_k * (x k.succ - x k.castSucc) + S_star := by
    have h_erase :=
      Finset.add_sum_erase Finset.univ
        (fun i : Fin n => f (ξ i) * (x i.succ - x i.castSucc))
        (Finset.mem_univ k)
    rw [← h_erase]
    have h_k_term : f (ξ k) * (x k.succ - x k.castSucc) =
        f ξ_k * (x k.succ - x k.castSucc) := by simp [ξ]
    have h_rest :
        ∑ i ∈ Finset.univ.erase k, f (ξ i) * (x i.succ - x i.castSucc) = S_star := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      simp [ξ, ite_eq_right hik]
    rw [h_k_term, h_rest]
  -- Milestone 8: Apply the reverse triangle inequality to obtain `|σ - I| > 2`.
  have h_prod_large : |f ξ_k| * (x k.succ - x k.castSucc) > |S_star - I| + 2 := by
    have h_mul := mul_lt_mul_of_pos_right hξk_large h_dx_pos
    simpa [B, div_mul_cancel₀ _ h_dx_ne] using h_mul
  have h_abs_term :
      |f ξ_k * (x k.succ - x k.castSucc)| = |f ξ_k| * (x k.succ - x k.castSucc) := by
    rw [abs_mul, abs_of_pos h_dx_pos]
  have h_lower :
      |∑ i : Fin n, f (ξ i) * (x i.succ - x i.castSucc) - I| > 2 := by
    rw [h_sum_split]
    have h_rearr :
        f ξ_k * (x k.succ - x k.castSucc) + S_star - I =
          f ξ_k * (x k.succ - x k.castSucc) - (I - S_star) := by ring
    rw [h_rearr]
    have h_rev :
        |f ξ_k * (x k.succ - x k.castSucc)| - |I - S_star| ≤
          |f ξ_k * (x k.succ - x k.castSucc) - (I - S_star)| :=
      abs_sub_abs_le_abs_sub _ _
    have h_sym : |I - S_star| = |S_star - I| := abs_sub_comm I S_star
    linarith [h_rev, h_sym, h_abs_term, h_prod_large]
  -- Milestone 9: Derive the contradiction `2 < |σ - I| < 1`.
  have h_upper :
      |∑ i : Fin n, f (ξ i) * (x i.succ - x i.castSucc) - I| < 1 :=
    h_riem n hn_pos x ξ hx0 hxn h_ord h_mesh h_tags
  linarith [h_lower, h_upper]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that all premises of `necessity_of_boundedness` are jointly
satisfiable by a constant non-zero function on a non-empty non-degenerate
closed interval `[0, 1]`.
-/
lemma necessity_of_boundedness_witness :
    ∃ (f : ℝ → ℝ) (a b I : ℝ),
      a < b ∧
      HasRiemannIntegral f a b I ∧
      (Set.Icc a b).Nonempty ∧
      (∃ x ∈ Set.Icc a b, f x ≠ 0) := by
  refine ⟨fun _ => 1, 0, 1, 1 * (1 - 0), by norm_num, ?_, ?_, ?_⟩
  · exact has_riemann_integral_const 1 0 1
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨0, ⟨by norm_num, by norm_num⟩, by norm_num⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.has_riemann_integral_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms has_riemann_integral_const

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.necessity_of_boundedness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms necessity_of_boundedness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.necessity_of_boundedness_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms necessity_of_boundedness_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1
