-- Zone 1: Targeted Imports
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Real.Pointwise
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sort
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 1
# Target: Theorem: Darboux's Theorem on Limits of Upper and Lower Sums
# Markdown Proof: [[Proof of Darboux's Theorem on Limits of Upper and Lower Sums]]
# Primary Source: Rudin, W., *Principles of Mathematical Analysis*, 3rd ed., 1976,
  Theorem 6.6 (ISBN 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
Represents a finite strictly increasing partition of the closed interval
`[a, b]`.

**Reference:** Rudin, W., *Principles of Mathematical Analysis*, 3rd ed., 1976,
Definition 6.1 (ISBN 978-0070542358).
-/
structure IntervalPartition (a b : ℝ) where
  n : ℕ
  pts : Fin (n + 1) → ℝ
  strictMono : StrictMono pts
  left_eq : pts 0 = a
  right_eq : pts (Fin.last n) = b

/--
Defines the mesh (norm) of an interval partition as the maximum length among
its subintervals, defaulting to `0` when `n = 0`.

**Reference:** Rudin, W., *Principles of Mathematical Analysis*, 3rd ed., 1976,
Definition 6.1 (ISBN 978-0070542358).
-/
noncomputable def IntervalPartition.mesh {a b : ℝ} (P : IntervalPartition a b) : ℝ :=
  Finset.univ.fold max 0 (fun i : Fin P.n => P.pts i.succ - P.pts i.castSucc)

/--
Verifies that the trivial one-subinterval partition of `[a, b]` has mesh
equal to `b - a`.
-/
lemma interval_partition_trivial_mesh (a b : ℝ) (h_order : a < b) :
    let P : IntervalPartition a b := {
      n := 1
      pts := ![a, b]
      strictMono := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all
      left_eq := rfl
      right_eq := rfl
    }
    P.mesh = b - a := by
  intro P
  change max (b - a) 0 = b - a
  exact max_eq_left (sub_nonneg.mpr h_order.le)

/--
Defines the upper Darboux sum of a real-valued function `f` over an interval
partition `P`.

**Reference:** Rudin, W., *Principles of Mathematical Analysis*, 3rd ed., 1976,
Definition 6.1 (ISBN 978-0070542358).
-/
noncomputable def upperDarbouxSum {a b : ℝ} (f : ℝ → ℝ) (P : IntervalPartition a b) : ℝ :=
  ∑ i : Fin P.n,
    sSup (f '' Set.Icc (P.pts i.castSucc) (P.pts i.succ)) * (P.pts i.succ - P.pts i.castSucc)

/--
Defines the lower Darboux sum of a real-valued function `f` over an interval
partition `P`.

**Reference:** Rudin, W., *Principles of Mathematical Analysis*, 3rd ed., 1976,
Definition 6.1 (ISBN 978-0070542358).
-/
noncomputable def lowerDarbouxSum {a b : ℝ} (f : ℝ → ℝ) (P : IntervalPartition a b) : ℝ :=
  ∑ i : Fin P.n,
    sInf (f '' Set.Icc (P.pts i.castSucc) (P.pts i.succ)) * (P.pts i.succ - P.pts i.castSucc)

/--
Defines the upper Darboux integral of `f` on `[a, b]` as the infimum of all
upper Darboux sums.

**Reference:** Rudin, W., *Principles of Mathematical Analysis*, 3rd ed., 1976,
Definition 6.2 (ISBN 978-0070542358).
-/
noncomputable def upperDarbouxIntegral (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  sInf (Set.range (upperDarbouxSum f : IntervalPartition a b → ℝ))

/--
Defines the lower Darboux integral of `f` on `[a, b]` as the supremum of all
lower Darboux sums.

**Reference:** Rudin, W., *Principles of Mathematical Analysis*, 3rd ed., 1976,
Definition 6.2 (ISBN 978-0070542358).
-/
noncomputable def lowerDarbouxIntegral (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup (Set.range (lowerDarbouxSum f : IntervalPartition a b → ℝ))

open scoped Pointwise

/--
Verifies that the lower Darboux sum of `f` is the negation of the upper
Darboux sum of `-f`.
-/
lemma lower_darboux_sum_eq_neg_upper {a b : ℝ} (f : ℝ → ℝ) (P : IntervalPartition a b) :
    lowerDarbouxSum f P = -upperDarbouxSum (fun x => -f x) P := by
  simp only [lowerDarbouxSum, upperDarbouxSum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h_img : (fun x => -f x) '' Set.Icc (P.pts i.castSucc) (P.pts i.succ) =
      -(f '' Set.Icc (P.pts i.castSucc) (P.pts i.succ)) := by
    ext y
    simp only [Set.mem_image, Set.mem_neg]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by ring⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨x, hx, by linarith⟩
  rw [h_img, Real.sSup_neg]
  ring

/--
Verifies that the lower Darboux integral of `f` is the negation of the upper
Darboux integral of `-f`.
-/
lemma lower_darboux_integral_eq_neg_upper (a b : ℝ) (f : ℝ → ℝ) :
    lowerDarbouxIntegral a b f = -upperDarbouxIntegral a b (fun x => -f x) := by
  unfold lowerDarbouxIntegral upperDarbouxIntegral
  have h_range : Set.range (upperDarbouxSum (fun x => -f x) : IntervalPartition a b → ℝ) =
      -(Set.range (lowerDarbouxSum f : IntervalPartition a b → ℝ)) := by
    ext y
    simp only [Set.mem_range, Set.mem_neg]
    constructor
    · rintro ⟨P, rfl⟩
      exact ⟨P, by rw [lower_darboux_sum_eq_neg_upper]⟩
    · rintro ⟨P, hP⟩
      exact ⟨P, by rw [lower_darboux_sum_eq_neg_upper] at hP; linarith⟩
  rw [h_range, Real.sInf_neg, neg_neg]

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes that every subinterval length of a partition is strictly positive
and bounded above by the mesh.
-/
private lemma subinterval_len_le_mesh {a b : ℝ} (P : IntervalPartition a b) (i : Fin P.n) :
    P.pts i.succ - P.pts i.castSucc ≤ P.mesh := by
  unfold IntervalPartition.mesh
  have h_mem : ∀ (s : Finset (Fin P.n)), i ∈ s →
      P.pts i.succ - P.pts i.castSucc ≤ s.fold max 0 (fun j => P.pts j.succ - P.pts j.castSucc) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      intro hi
      rw [Finset.fold_insert hk]
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact le_max_left _ _
      · exact le_trans (ih hi') (le_max_right _ _)
  exact h_mem Finset.univ (Finset.mem_univ i)

/--
Establishes that every partition point lies within the ambient interval `[a, b]`.
-/
private lemma partition_pts_mem_Icc {a b : ℝ} (P : IntervalPartition a b) (j : Fin (P.n + 1)) :
    P.pts j ∈ Set.Icc a b := by
  constructor
  · exact le_trans (le_of_eq P.left_eq.symm)
      (P.strictMono.monotone (show (0 : Fin (P.n + 1)) ≤ j from Fin.zero_le j))
  · exact le_trans (P.strictMono.monotone (show j ≤ Fin.last P.n from Fin.le_last j))
      (le_of_eq P.right_eq)

/--
Establishes that the set of partition points of a partition forms a finite set.
-/
private noncomputable def partitionPointSet {a b : ℝ} (P : IntervalPartition a b) : Finset ℝ :=
  by
    classical
    exact Finset.univ.image P.pts

/--
Establishes the cardinality of the partition point set.
-/
private lemma card_partitionPointSet {a b : ℝ} (P : IntervalPartition a b) :
    (partitionPointSet P).card = P.n + 1 := by
  classical
  simp only [partitionPointSet]
  rw [Finset.card_image_of_injective _ P.strictMono.injective, Finset.card_fin]

/--
Establishes that the endpoints `a` and `b` lie in `partitionPointSet P`.
-/
private lemma endpoints_mem_partitionPointSet {a b : ℝ} (P : IntervalPartition a b) :
    a ∈ partitionPointSet P ∧ b ∈ partitionPointSet P := by
  classical
  simp only [partitionPointSet]
  constructor
  · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, P.left_eq⟩
  · exact Finset.mem_image.mpr ⟨Fin.last P.n, Finset.mem_univ _, P.right_eq⟩

/--
Establishes that every element of `partitionPointSet P` lies in `[a, b]`.
-/
private lemma partitionPointSet_subset_Icc {a b : ℝ} (P : IntervalPartition a b) :
    ∀ x ∈ partitionPointSet P, x ∈ Set.Icc a b := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
  exact partition_pts_mem_Icc P j

/--
Constructs the common refinement `P ∪ P₀` of two partitions `P` and `P₀` of
`[a, b]` by sorting the union of their point sets.
-/
private noncomputable def commonRefinement {a b : ℝ} (h_order : a < b)
    (P P₀ : IntervalPartition a b) : IntervalPartition a b := by
  classical
  let S : Finset ℝ := partitionPointSet P ∪ partitionPointSet P₀
  have ha : a ∈ S := Finset.mem_union_left _ (endpoints_mem_partitionPointSet P).1
  have hb : b ∈ S := Finset.mem_union_left _ (endpoints_mem_partitionPointSet P).2
  have h_card : 2 ≤ S.card := by
    have h_pair : ({a, b} : Finset ℝ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
    calc
      2 = ({a, b} : Finset ℝ).card := (Finset.card_pair (ne_of_lt h_order)).symm
      _ ≤ S.card := Finset.card_le_card h_pair
  let n : ℕ := S.card - 1
  have hn : S.card = n + 1 := by omega
  let e : Fin (n + 1) ≃o S := S.orderIsoOfFin hn
  refine {
    n := n
    pts := fun j => (e j).val
    strictMono := fun i j hij => e.strictMono hij
    left_eq := ?_
    right_eq := ?_
  }
  · have h_min : ∀ x ∈ S, a ≤ x := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact (partitionPointSet_subset_Icc P x h).1
      · exact (partitionPointSet_subset_Icc P₀ x h).1
    have h_le : (e 0).val ≤ a := by
      have h0 : (e 0).val ≤ (e (e.symm ⟨a, ha⟩)).val := e.monotone (Fin.zero_le _)
      have h1 : (e (e.symm ⟨a, ha⟩)).val = a := congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)
      exact h1 ▸ h0
    exact le_antisymm h_le (h_min (e 0).val (e 0).property)
  · have h_max : ∀ x ∈ S, x ≤ b := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact (partitionPointSet_subset_Icc P x h).2
      · exact (partitionPointSet_subset_Icc P₀ x h).2
    have h_ge : b ≤ (e (Fin.last n)).val := by
      have h0 : (e (e.symm ⟨b, hb⟩)).val ≤ (e (Fin.last n)).val := e.monotone (Fin.le_last _)
      have h1 : (e (e.symm ⟨b, hb⟩)).val = b := congrArg Subtype.val (e.apply_symm_apply ⟨b, hb⟩)
      exact h1 ▸ h0
    exact le_antisymm (h_max (e (Fin.last n)).val (e (Fin.last n)).property) h_ge

/--
Establishes that the point set of `commonRefinement h_order P P₀` equals the
union of the point sets of `P` and `P₀`.
-/
private lemma partitionPointSet_commonRefinement {a b : ℝ} (h_order : a < b)
    (P P₀ : IntervalPartition a b) :
    partitionPointSet (commonRefinement h_order P P₀) =
      partitionPointSet P ∪ partitionPointSet P₀ := by
  classical
  ext x
  simp only [partitionPointSet, commonRefinement, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    let S : Finset ℝ := partitionPointSet P ∪ partitionPointSet P₀
    have ha : a ∈ S := Finset.mem_union_left _ (endpoints_mem_partitionPointSet P).1
    have hb : b ∈ S := Finset.mem_union_left _ (endpoints_mem_partitionPointSet P).2
    have h_card : 2 ≤ S.card := by
      have h_pair : ({a, b} : Finset ℝ) ⊆ S := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      calc
        2 = ({a, b} : Finset ℝ).card := (Finset.card_pair (ne_of_lt h_order)).symm
        _ ≤ S.card := Finset.card_le_card h_pair
    have hn : S.card = (S.card - 1) + 1 := by omega
    have h_val : ((S.orderIsoOfFin hn j).val : ℝ) = x := hj.2
    rw [← h_val]
    exact (S.orderIsoOfFin hn j).property
  · intro hx
    let S : Finset ℝ := partitionPointSet P ∪ partitionPointSet P₀
    have ha : a ∈ S := Finset.mem_union_left _ (endpoints_mem_partitionPointSet P).1
    have hb : b ∈ S := Finset.mem_union_left _ (endpoints_mem_partitionPointSet P).2
    have h_card : 2 ≤ S.card := by
      have h_pair : ({a, b} : Finset ℝ) ⊆ S := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      calc
        2 = ({a, b} : Finset ℝ).card := (Finset.card_pair (ne_of_lt h_order)).symm
        _ ≤ S.card := Finset.card_le_card h_pair
    have hn : S.card = (S.card - 1) + 1 := by omega
    refine ⟨(S.orderIsoOfFin hn).symm ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
    exact congrArg Subtype.val ((S.orderIsoOfFin hn).apply_symm_apply ⟨x, hx⟩)

/--
Establishes that a partition is bounded above and below by `M` and `-M` on each
subinterval when `|f x| ≤ M` on `[a, b]`.
-/
private lemma sSup_subinterval_bounds {a b M : ℝ} (f : ℝ → ℝ) (P : IntervalPartition a b)
    (h_bdd : ∀ x ∈ Set.Icc a b, |f x| ≤ M) (i : Fin P.n) :
    -M ≤ sSup (f '' Set.Icc (P.pts i.castSucc) (P.pts i.succ)) ∧
    sSup (f '' Set.Icc (P.pts i.castSucc) (P.pts i.succ)) ≤ M := by
  have h_sub : Set.Icc (P.pts i.castSucc) (P.pts i.succ) ⊆ Set.Icc a b := by
    intro x hx
    exact ⟨le_trans (partition_pts_mem_Icc P i.castSucc).1 hx.1,
      le_trans hx.2 (partition_pts_mem_Icc P i.succ).2⟩
  have h_ne : (f '' Set.Icc (P.pts i.castSucc) (P.pts i.succ)).Nonempty :=
    ⟨f (P.pts i.castSucc), P.pts i.castSucc, ⟨le_rfl, (P.strictMono i.castSucc_lt_succ).le⟩, rfl⟩
  have h_above : BddAbove (f '' Set.Icc (P.pts i.castSucc) (P.pts i.succ)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (abs_le.mp (h_bdd x (h_sub hx))).2
  constructor
  · have h_mem : f (P.pts i.castSucc) ∈ f '' Set.Icc (P.pts i.castSucc) (P.pts i.succ) :=
      ⟨P.pts i.castSucc, ⟨le_rfl, (P.strictMono i.castSucc_lt_succ).le⟩, rfl⟩
    exact le_trans (abs_le.mp (h_bdd _ (h_sub ⟨le_rfl, (P.strictMono i.castSucc_lt_succ).le⟩))).1
      (le_csSup h_above h_mem)
  · exact csSup_le h_ne fun _ ⟨x, hx, hy⟩ => hy ▸ (abs_le.mp (h_bdd x (h_sub hx))).2

/--
Establishes that the telescoping sum of subinterval lengths of a partition
equals `b - a`.
-/
private lemma sum_subinterval_len {a b : ℝ} (P : IntervalPartition a b) :
    ∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc) = b - a := by
  have h_sum : ∀ (k : ℕ) (g : Fin (k + 1) → ℝ),
      ∑ i : Fin k, (g i.succ - g i.castSucc) = g (Fin.last k) - g 0 := by
    intro k g
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have h' := ih (fun j => g j.castSucc)
      simp only [Fin.succ_castSucc] at h' ⊢
      have h_last : Fin.last (m + 1) = (Fin.last m).succ := rfl
      have h_zero : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
      rw [h_last, h_zero]
      linarith
  rw [h_sum P.n P.pts, P.right_eq, P.left_eq]

/--
Establishes that the set of upper Darboux sums is bounded below by `-M * (b - a)`.
-/
private lemma upperDarbouxSum_bddBelow {a b M : ℝ} (f : ℝ → ℝ)
    (h_bdd : ∀ x ∈ Set.Icc a b, |f x| ≤ M) :
    BddBelow (Set.range (upperDarbouxSum f : IntervalPartition a b → ℝ)) := by
  refine ⟨-M * (b - a), ?_⟩
  rintro _ ⟨P, rfl⟩
  unfold upperDarbouxSum
  have h_tel : ∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc) = b - a :=
    sum_subinterval_len P
  calc
    -M * (b - a) = ∑ i : Fin P.n, (-M) * (P.pts i.succ - P.pts i.castSucc) := by
      rw [← Finset.mul_sum, h_tel]
    _ ≤ ∑ i : Fin P.n, sSup (f '' Set.Icc (P.pts i.castSucc) (P.pts i.succ)) *
          (P.pts i.succ - P.pts i.castSucc) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (sSup_subinterval_bounds f P h_bdd i).1
        (sub_nonneg.mpr (P.strictMono i.castSucc_lt_succ).le)

/--
Establishes that if `P.pts ⊆ Q.pts` (i.e., `Q` refines `P`), then
`upperDarbouxSum f Q ≤ upperDarbouxSum f P`.
-/
private lemma upperDarbouxSum_mono_of_refinement {a b M : ℝ} (f : ℝ → ℝ)
    (h_bdd : ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (P Q : IntervalPartition a b)
    (h_ref : partitionPointSet P ⊆ partitionPointSet Q) :
    upperDarbouxSum f Q ≤ upperDarbouxSum f P := by
  classical
  -- For each subinterval `j` of `Q`, locate the unique subinterval `i` of `P` containing it.
  have h_idx : ∀ j : Fin Q.n, ∃ i : Fin P.n,
      P.pts i.castSucc ≤ Q.pts j.castSucc ∧ Q.pts j.succ ≤ P.pts i.succ := by
    intro j
    have h_left_le : P.pts 0 ≤ Q.pts j.castSucc := by
      rw [P.left_eq]
      exact (partition_pts_mem_Icc Q j.castSucc).1
    have h_right_gt : Q.pts j.castSucc < P.pts (Fin.last P.n) := by
      rw [P.right_eq]
      exact lt_of_lt_of_le (Q.strictMono j.castSucc_lt_succ) (partition_pts_mem_Icc Q j.succ).2
    let A : Finset (Fin (P.n + 1)) := Finset.univ.filter (fun k => P.pts k ≤ Q.pts j.castSucc)
    have hA_ne : A.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_left_le⟩⟩
    let k0 : Fin (P.n + 1) := A.max' hA_ne
    have hk0_le : P.pts k0 ≤ Q.pts j.castSucc := (Finset.mem_filter.mp (Finset.max'_mem A hA_ne)).2
    have hk0_lt : k0.val < P.n := by
      by_contra h_ge
      have h_eq : k0 = Fin.last P.n := Fin.ext (by change k0.val = P.n; omega)
      rw [h_eq] at hk0_le
      linarith
    let i : Fin P.n := ⟨k0.val, hk0_lt⟩
    refine ⟨i, hk0_le, ?_⟩
    by_contra h_gt
    push_neg at h_gt
    have h_mem : P.pts i.succ ∈ partitionPointSet Q :=
      h_ref (Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, rfl⟩)
    rcases Finset.mem_image.mp h_mem with ⟨r, _, hr⟩
    have h_i_lt : Q.pts j.castSucc < P.pts i.succ := by
      by_contra h_le
      push_neg at h_le
      have h_in : i.succ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_le⟩
      have h_max : i.succ ≤ k0 := Finset.le_max' A i.succ h_in
      have : k0.val + 1 ≤ k0.val := h_max
      omega
    have h_jr : j.castSucc < r := Q.strictMono.lt_iff_lt.mp (by rw [hr]; exact h_i_lt)
    have h_rj : r < j.succ := Q.strictMono.lt_iff_lt.mp (by rw [hr]; exact h_gt)
    have : j.val < r.val ∧ r.val < j.val + 1 := ⟨h_jr, h_rj⟩
    omega
  choose idx h_idx_left h_idx_right using h_idx
  -- Rewrite both sums as sums over `i : Fin P.n` of subinterval contributions.
  have h_part : ∀ j : Fin Q.n,
      sSup (f '' Set.Icc (Q.pts j.castSucc) (Q.pts j.succ)) ≤
      sSup (f '' Set.Icc (P.pts (idx j).castSucc) (P.pts (idx j).succ)) := by
    intro j
    apply csSup_le_csSup
    · refine ⟨M, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact (abs_le.mp (h_bdd x ⟨le_trans (partition_pts_mem_Icc P _).1 hx.1,
        le_trans hx.2 (partition_pts_mem_Icc P _).2⟩)).2
    · exact ⟨f (Q.pts j.castSucc), Q.pts j.castSucc,
        ⟨le_rfl, (Q.strictMono j.castSucc_lt_succ).le⟩, rfl⟩
    · apply Set.image_mono
      exact Set.Icc_subset_Icc (h_idx_left j) (h_idx_right j)
  calc
    upperDarbouxSum f Q
        = ∑ j : Fin Q.n, sSup (f '' Set.Icc (Q.pts j.castSucc) (Q.pts j.succ)) *
            (Q.pts j.succ - Q.pts j.castSucc) := rfl
    _ ≤ ∑ j : Fin Q.n, sSup (f '' Set.Icc (P.pts (idx j).castSucc) (P.pts (idx j).succ)) *
            (Q.pts j.succ - Q.pts j.castSucc) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right (h_part j)
        (sub_nonneg.mpr (Q.strictMono j.castSucc_lt_succ).le)
    _ = ∑ i : Fin P.n, sSup (f '' Set.Icc (P.pts i.castSucc) (P.pts i.succ)) *
            ∑ j ∈ Finset.univ.filter (fun j => idx j = i), (Q.pts j.succ - Q.pts j.castSucc) := by
      symm
      calc
        ∑ i : Fin P.n, sSup (f '' Set.Icc (P.pts i.castSucc) (P.pts i.succ)) *
            ∑ j ∈ Finset.univ.filter (fun j => idx j = i), (Q.pts j.succ - Q.pts j.castSucc)
            = ∑ i : Fin P.n, ∑ j ∈ Finset.univ.filter (fun j => idx j = i),
                sSup (f '' Set.Icc (P.pts (idx j).castSucc) (P.pts (idx j).succ)) *
                (Q.pts j.succ - Q.pts j.castSucc) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j hj
              rw [(Finset.mem_filter.mp hj).2]
        _ = ∑ j : Fin Q.n, sSup (f '' Set.Icc (P.pts (idx j).castSucc) (P.pts (idx j).succ)) *
              (Q.pts j.succ - Q.pts j.castSucc) := by
              rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
    _ = upperDarbouxSum f P := by
      unfold upperDarbouxSum
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      -- The filtered lengths telescope to `P.pts i.succ - P.pts i.castSucc`.
      have h_mem_l : P.pts i.castSucc ∈ partitionPointSet Q :=
        h_ref (Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, rfl⟩)
      have h_mem_r : P.pts i.succ ∈ partitionPointSet Q :=
        h_ref (Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, rfl⟩)
      rcases Finset.mem_image.mp h_mem_l with ⟨rl, _, hrl⟩
      rcases Finset.mem_image.mp h_mem_r with ⟨rr, _, hrr⟩
      have h_filt : Finset.univ.filter (fun j : Fin Q.n => idx j = i) =
          Finset.univ.filter (fun j : Fin Q.n => rl.val ≤ j.val ∧ j.val < rr.val) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hj
          subst hj
          have h1 : rl ≤ j.castSucc := Q.strictMono.le_iff_le.mp (by rw [hrl]; exact h_idx_left j)
          have h2 : j.succ ≤ rr := Q.strictMono.le_iff_le.mp (by rw [hrr]; exact h_idx_right j)
          exact ⟨h1, Nat.lt_of_succ_le h2⟩
        · rintro ⟨h1, h2⟩
          have h_l : P.pts i.castSucc ≤ Q.pts j.castSucc := by
            rw [← hrl]
            exact Q.strictMono.monotone h1
          have h_r : Q.pts j.succ ≤ P.pts i.succ := by
            rw [← hrr]
            exact Q.strictMono.monotone (by exact show j.val + 1 ≤ rr.val by omega)
          by_contra h_ne
          rcases lt_or_gt_of_ne h_ne with h_lt | h_gt
          · have : P.pts (idx j).succ ≤ P.pts i.castSucc :=
              P.strictMono.monotone (show (idx j).val + 1 ≤ i.val by omega)
            have : Q.pts j.succ ≤ Q.pts j.castSucc := le_trans (h_idx_right j) (le_trans this h_l)
            exact not_lt_of_ge this (Q.strictMono j.castSucc_lt_succ)
          · have : P.pts i.succ ≤ P.pts (idx j).castSucc :=
              P.strictMono.monotone (show i.val + 1 ≤ (idx j).val by omega)
            have : Q.pts j.succ ≤ Q.pts j.castSucc := le_trans h_r (le_trans this (h_idx_left j))
            exact not_lt_of_ge this (Q.strictMono j.castSucc_lt_succ)
      rw [h_filt, ← hrr, ← hrl]
      have h_lr : rl.val ≤ rr.val := Q.strictMono.le_iff_le.mp (by
        rw [hrl, hrr]
        exact (P.strictMono i.castSucc_lt_succ).le)
      have h_teles : ∀ (m : ℕ) (hm : m ≤ Q.n) (hl : rl.val ≤ m),
          ∑ j ∈ Finset.univ.filter (fun j : Fin Q.n => rl.val ≤ j.val ∧ j.val < m),
            (Q.pts j.succ - Q.pts j.castSucc) =
          Q.pts ⟨m, by omega⟩ - Q.pts rl := by
        intro m hm hl
        induction m with
        | zero =>
          have : rl.val = 0 := by omega
          have hrl0 : rl = 0 := Fin.ext this
          simp [hrl0]
        | succ k ih =>
          by_cases h_eq : rl.val = k + 1
          · have h_empty : Finset.univ.filter (fun j : Fin Q.n => rl.val ≤ j.val ∧ j.val < k + 1) = ∅ := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              omega
            rw [h_empty, Finset.sum_empty]
            have : rl = ⟨k + 1, by omega⟩ := Fin.ext h_eq
            rw [this, sub_self]
          · have hl' : rl.val ≤ k := by omega
            have h_ins : Finset.univ.filter (fun j : Fin Q.n => rl.val ≤ j.val ∧ j.val < k + 1) =
                insert ⟨k, by omega⟩ (Finset.univ.filter (fun j : Fin Q.n => rl.val ≤ j.val ∧ j.val < k)) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
              omega
            have h_not_mem : (⟨k, by omega⟩ : Fin Q.n) ∉
                Finset.univ.filter (fun j : Fin Q.n => rl.val ≤ j.val ∧ j.val < k) := by
              simp
            rw [h_ins, Finset.sum_insert h_not_mem, ih (by omega) hl']
            have h1 : (⟨k, by omega⟩ : Fin Q.n).succ = ⟨k + 1, by omega⟩ := Fin.ext rfl
            have h2 : (⟨k, by omega⟩ : Fin Q.n).castSucc = ⟨k, by omega⟩ := Fin.ext rfl
            rw [h1, h2]
            ring
      exact h_teles rr.val (by omega) h_lr

/--
Establishes the core upper-sum comparison between a partition `P` and its
common refinement `P* = P ∪ P₀`: the difference is bounded by
`2 * M * (P₀.n - 1) * P.mesh`.
-/
private lemma upperDarbouxSum_sub_commonRefinement_le {a b M : ℝ} (h_order : a < b)
    (f : ℝ → ℝ) (h_bdd : ∀ x ∈ Set.Icc a b, |f x| ≤ M) (hM_pos : 0 < M)
    (P P₀ : IntervalPartition a b) :
    upperDarbouxSum f P - upperDarbouxSum f (commonRefinement h_order P P₀) ≤
      2 * M * ((P₀.n - 1 : ℕ) : ℝ) * P.mesh := by
  classical
  let Q : IntervalPartition a b := commonRefinement h_order P P₀
  have h_ref : partitionPointSet P ⊆ partitionPointSet Q := by
    rw [partitionPointSet_commonRefinement]
    exact Finset.subset_union_left
  -- Locate the unique subinterval `i` of `P` containing each subinterval `j` of `Q`.
  have h_idx : ∀ j : Fin Q.n, ∃ i : Fin P.n,
      P.pts i.castSucc ≤ Q.pts j.castSucc ∧ Q.pts j.succ ≤ P.pts i.succ := by
    intro j
    have h_left_le : P.pts 0 ≤ Q.pts j.castSucc := by
      rw [P.left_eq]
      exact (partition_pts_mem_Icc Q j.castSucc).1
    have h_right_gt : Q.pts j.castSucc < P.pts (Fin.last P.n) := by
      rw [P.right_eq]
      exact lt_of_lt_of_le (Q.strictMono j.castSucc_lt_succ) (partition_pts_mem_Icc Q j.succ).2
    let A : Finset (Fin (P.n + 1)) := Finset.univ.filter (fun k => P.pts k ≤ Q.pts j.castSucc)
    have hA_ne : A.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_left_le⟩⟩
    let k0 : Fin (P.n + 1) := A.max' hA_ne
    have hk0_le : P.pts k0 ≤ Q.pts j.castSucc := (Finset.mem_filter.mp (Finset.max'_mem A hA_ne)).2
    have hk0_lt : k0.val < P.n := by
      by_contra h_ge
      have h_eq : k0 = Fin.last P.n := Fin.ext (by change k0.val = P.n; omega)
      rw [h_eq] at hk0_le
      linarith
    let i : Fin P.n := ⟨k0.val, hk0_lt⟩
    refine ⟨i, hk0_le, ?_⟩
    by_contra h_gt
    push_neg at h_gt
    have h_mem : P.pts i.succ ∈ partitionPointSet Q :=
      h_ref (Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, rfl⟩)
    rcases Finset.mem_image.mp h_mem with ⟨r, _, hr⟩
    have h_i_lt : Q.pts j.castSucc < P.pts i.succ := by
      by_contra h_le
      push_neg at h_le
      have h_in : i.succ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_le⟩
      have h_max : i.succ ≤ k0 := Finset.le_max' A i.succ h_in
      have : k0.val + 1 ≤ k0.val := h_max
      omega
    have h_jr : j.castSucc < r := Q.strictMono.lt_iff_lt.mp (by rw [hr]; exact h_i_lt)
    have h_rj : r < j.succ := Q.strictMono.lt_iff_lt.mp (by rw [hr]; exact h_gt)
    have : j.val < r.val ∧ r.val < j.val + 1 := ⟨h_jr, h_rj⟩
    omega
  choose idx h_idx_left h_idx_right using h_idx
  -- Fiber telescoping identity for each subinterval `i` of `P`.
  have h_fiber_len : ∀ i : Fin P.n,
      ∑ j ∈ Finset.univ.filter (fun j : Fin Q.n => idx j = i),
        (Q.pts j.succ - Q.pts j.castSucc) = P.pts i.succ - P.pts i.castSucc := by
    intro i
    have h_mem_l : P.pts i.castSucc ∈ partitionPointSet Q :=
      h_ref (Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, rfl⟩)
    have h_mem_r : P.pts i.succ ∈ partitionPointSet Q :=
      h_ref (Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, rfl⟩)
    rcases Finset.mem_image.mp h_mem_l with ⟨rl, _, hrl⟩
    rcases Finset.mem_image.mp h_mem_r with ⟨rr, _, hrr⟩
    have h_filt : Finset.univ.filter (fun j : Fin Q.n => idx j = i) =
        Finset.univ.filter (fun j : Fin Q.n => rl.val ≤ j.val ∧ j.val < rr.val) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj
        subst hj
        have h1 : rl ≤ j.castSucc := Q.strictMono.le_iff_le.mp (by rw [hrl]; exact h_idx_left j)
        have h2 : j.succ ≤ rr := Q.strictMono.le_iff_le.mp (by rw [hrr]; exact h_idx_right j)
        exact ⟨h1, Nat.lt_of_succ_le h2⟩
      · rintro ⟨h1, h2⟩
        have h_l : P.pts i.castSucc ≤ Q.pts j.castSucc := by
          rw [← hrl]; exact Q.strictMono.monotone h1
        have h_r : Q.pts j.succ ≤ P.pts i.succ := by
          rw [← hrr]; exact Q.strictMono.monotone (show j.val + 1 ≤ rr.val by omega)
        by_contra h_ne
        rcases lt_or_gt_of_ne h_ne with h_lt | h_gt
        · have : P.pts (idx j).succ ≤ P.pts i.castSucc :=
            P.strictMono.monotone (show (idx j).val + 1 ≤ i.val by omega)
          have : Q.pts j.succ ≤ Q.pts j.castSucc := le_trans (h_idx_right j) (le_trans this h_l)
          exact not_lt_of_ge this (Q.strictMono j.castSucc_lt_succ)
        · have : P.pts i.succ ≤ P.pts (idx j).castSucc :=
            P.strictMono.monotone (show i.val + 1 ≤ (idx j).val by omega)
          have : Q.pts j.succ ≤ Q.pts j.castSucc := le_trans h_r (le_trans this (h_idx_left j))
          exact not_lt_of_ge this (Q.strictMono j.castSucc_lt_succ)
    rw [h_filt, ← hrr, ← hrl]
    have h_lr : rl.val ≤ rr.val := Q.strictMono.le_iff_le.mp (by
      rw [hrl, hrr]; exact (P.strictMono i.castSucc_lt_succ).le)
    have h_teles : ∀ (m : ℕ) (hm : m ≤ Q.n) (hl : rl.val ≤ m),
        ∑ j ∈ Finset.univ.filter (fun j : Fin Q.n => rl.val ≤ j.val ∧ j.val < m),
          (Q.pts j.succ - Q.pts j.castSucc) = Q.pts ⟨m, by omega⟩ - Q.pts rl := by
      intro m hm hl
      induction m with
      | zero =>
        have hrl0 : rl = 0 := Fin.ext (by change rl.val = 0; omega)
        simp [hrl0]
      | succ k ih =>
        by_cases h_eq : rl.val = k + 1
        · have h_empty : Finset.univ.filter (fun j : Fin Q.n => rl.val ≤ j.val ∧ j.val < k + 1) = ∅ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            omega
          rw [h_empty, Finset.sum_empty]
          have : rl = ⟨k + 1, by omega⟩ := Fin.ext h_eq
          rw [this, sub_self]
        · have hl' : rl.val ≤ k := by omega
          have h_ins : Finset.univ.filter (fun j : Fin Q.n => rl.val ≤ j.val ∧ j.val < k + 1) =
              insert ⟨k, by omega⟩ (Finset.univ.filter (fun j : Fin Q.n => rl.val ≤ j.val ∧ j.val < k)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
            omega
          have h_not_mem : (⟨k, by omega⟩ : Fin Q.n) ∉
              Finset.univ.filter (fun j : Fin Q.n => rl.val ≤ j.val ∧ j.val < k) := by simp
          rw [h_ins, Finset.sum_insert h_not_mem, ih (by omega) hl']
          have h1 : (⟨k, by omega⟩ : Fin Q.n).succ = ⟨k + 1, by omega⟩ := Fin.ext rfl
          have h2 : (⟨k, by omega⟩ : Fin Q.n).castSucc = ⟨k, by omega⟩ := Fin.ext rfl
          rw [h1, h2]
          ring
    exact h_teles rr.val (by omega) h_lr
  -- Express `upperDarbouxSum f P - upperDarbouxSum f Q` as a sum over `i : Fin P.n`.
  let diff_i : Fin P.n → ℝ := fun i =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin Q.n => idx j = i),
      (sSup (f '' Set.Icc (P.pts i.castSucc) (P.pts i.succ)) -
       sSup (f '' Set.Icc (Q.pts j.castSucc) (Q.pts j.succ))) *
      (Q.pts j.succ - Q.pts j.castSucc)
  have h_diff_eq : upperDarbouxSum f P - upperDarbouxSum f Q = ∑ i : Fin P.n, diff_i i := by
    have hQ : upperDarbouxSum f Q = ∑ i : Fin P.n,
        ∑ j ∈ Finset.univ.filter (fun j : Fin Q.n => idx j = i),
          sSup (f '' Set.Icc (Q.pts j.castSucc) (Q.pts j.succ)) *
          (Q.pts j.succ - Q.pts j.castSucc) := by
      unfold upperDarbouxSum
      rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
    have hP : upperDarbouxSum f P = ∑ i : Fin P.n,
        ∑ j ∈ Finset.univ.filter (fun j : Fin Q.n => idx j = i),
          sSup (f '' Set.Icc (P.pts i.castSucc) (P.pts i.succ)) *
          (Q.pts j.succ - Q.pts j.castSucc) := by
      unfold upperDarbouxSum
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum, h_fiber_len i]
    rw [hP, hQ, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  -- Partition `Fin P.n` into `J₁` (no interior point of `P₀`) and `J₂` (contains an interior point of `P₀`).
  let J2 : Finset (Fin P.n) := Finset.univ.filter (fun i =>
    ∃ x ∈ partitionPointSet P₀, P.pts i.castSucc < x ∧ x < P.pts i.succ)
  -- For `i ∉ J2`, the fiber of `i` has only one subinterval `[P.pts i.castSucc, P.pts i.succ]`, so `diff_i i = 0`.
  have h_J1 : ∀ i : Fin P.n, i ∉ J2 → diff_i i = 0 := by
    intro i hi
    simp only [J2, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and] at hi
    dsimp only [diff_i]
    apply Finset.sum_eq_zero
    intro j hj
    have hj_eq : idx j = i := (Finset.mem_filter.mp hj).2
    have h_l : P.pts i.castSucc ≤ Q.pts j.castSucc := hj_eq ▸ h_idx_left j
    have h_r : Q.pts j.succ ≤ P.pts i.succ := hj_eq ▸ h_idx_right j
    have h_eq_l : Q.pts j.castSucc = P.pts i.castSucc := by
      by_contra h_ne
      have h_lt : P.pts i.castSucc < Q.pts j.castSucc := lt_of_le_of_ne h_l (Ne.symm h_ne)
      have h_lt2 : Q.pts j.castSucc < P.pts i.succ := lt_of_lt_of_le (Q.strictMono j.castSucc_lt_succ) h_r
      have h_memQ : Q.pts j.castSucc ∈ partitionPointSet P ∪ partitionPointSet P₀ := by
        rw [← partitionPointSet_commonRefinement h_order P P₀]
        exact Finset.mem_image.mpr ⟨j.castSucc, Finset.mem_univ _, rfl⟩
      rcases Finset.mem_union.mp h_memQ with hP | hP0
      · rcases Finset.mem_image.mp hP with ⟨k, _, hk⟩
        have h1 : i.castSucc < k := P.strictMono.lt_iff_lt.mp (by rw [hk]; exact h_lt)
        have h2 : k < i.succ := P.strictMono.lt_iff_lt.mp (by rw [hk]; exact h_lt2)
        have : i.val < k.val := h1
        have : k.val < i.val + 1 := h2
        omega
      · exact hi _ hP0 h_lt h_lt2
    have h_eq_r : Q.pts j.succ = P.pts i.succ := by
      by_contra h_ne
      have h_lt2 : Q.pts j.succ < P.pts i.succ := lt_of_le_of_ne h_r h_ne
      have h_lt : P.pts i.castSucc < Q.pts j.succ := lt_of_le_of_lt h_l (Q.strictMono j.castSucc_lt_succ)
      have h_memQ : Q.pts j.succ ∈ partitionPointSet P ∪ partitionPointSet P₀ := by
        rw [← partitionPointSet_commonRefinement h_order P P₀]
        exact Finset.mem_image.mpr ⟨j.succ, Finset.mem_univ _, rfl⟩
      rcases Finset.mem_union.mp h_memQ with hP | hP0
      · rcases Finset.mem_image.mp hP with ⟨k, _, hk⟩
        have h1 : i.castSucc < k := P.strictMono.lt_iff_lt.mp (by rw [hk]; exact h_lt)
        have h2 : k < i.succ := P.strictMono.lt_iff_lt.mp (by rw [hk]; exact h_lt2)
        have : i.val < k.val := h1
        have : k.val < i.val + 1 := h2
        omega
      · exact hi _ hP0 h_lt h_lt2
    rw [h_eq_l, h_eq_r, sub_self, zero_mul]
  -- For `i ∈ J2`, `diff_i i ≤ 2 * M * (P.pts i.succ - P.pts i.castSucc)`.
  have h_J2_bound : ∀ i : Fin P.n, diff_i i ≤ 2 * M * (P.pts i.succ - P.pts i.castSucc) := by
    intro i
    dsimp only [diff_i]
    calc
      ∑ j ∈ Finset.univ.filter (fun j : Fin Q.n => idx j = i),
          (sSup (f '' Set.Icc (P.pts i.castSucc) (P.pts i.succ)) -
           sSup (f '' Set.Icc (Q.pts j.castSucc) (Q.pts j.succ))) *
          (Q.pts j.succ - Q.pts j.castSucc)
          ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin Q.n => idx j = i),
              (2 * M) * (Q.pts j.succ - Q.pts j.castSucc) := by
            apply Finset.sum_le_sum
            intro j _
            apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (Q.strictMono j.castSucc_lt_succ).le)
            have h1 := (sSup_subinterval_bounds f P h_bdd i).2
            have h2 := (sSup_subinterval_bounds f Q h_bdd j).1
            linarith
      _ = 2 * M * ∑ j ∈ Finset.univ.filter (fun j : Fin Q.n => idx j = i),
            (Q.pts j.succ - Q.pts j.castSucc) := (Finset.mul_sum _ _ _).symm
      _ = 2 * M * (P.pts i.succ - P.pts i.castSucc) := by rw [h_fiber_len i]
  -- Bound `|J2| ≤ P₀.n - 1` by mapping each `i ∈ J2` to an interior point of `P₀`.
  let interiorP0 : Finset ℝ := (partitionPointSet P₀).erase a |>.erase b
  have h_card_int : interiorP0.card = P₀.n - 1 := by
    have hb_in : b ∈ (partitionPointSet P₀).erase a :=
      Finset.mem_erase.mpr ⟨ne_of_gt h_order, (endpoints_mem_partitionPointSet P₀).2⟩
    have ha_in : a ∈ partitionPointSet P₀ := (endpoints_mem_partitionPointSet P₀).1
    rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem ha_in, card_partitionPointSet]
    omega
  have h_card_J2 : J2.card ≤ P₀.n - 1 := by
    rw [← h_card_int]
    have h_choose : ∀ i ∈ J2, ∃ x ∈ interiorP0, P.pts i.castSucc < x ∧ x < P.pts i.succ := by
      intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨x, hx, hxl, hxr⟩
      refine ⟨x, ?_, hxl, hxr⟩
      have hxa : x ≠ a := ne_of_gt (lt_of_le_of_lt (partition_pts_mem_Icc P i.castSucc).1 hxl)
      have hxb : x ≠ b := ne_of_lt (lt_of_lt_of_le hxr (partition_pts_mem_Icc P i.succ).2)
      exact Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
    let φ : Fin P.n → ℝ := fun i =>
      if hi : i ∈ J2 then (h_choose i hi).choose else a
    apply Finset.card_le_card_of_injOn φ
    · intro i hi
      simp only [φ, dif_pos (Finset.mem_coe.mp hi)]
      exact (h_choose i hi).choose_spec.1
    · intro i₁ hi₁ i₂ hi₂ h_eq
      simp only [φ, dif_pos (Finset.mem_coe.mp hi₁), dif_pos (Finset.mem_coe.mp hi₂)] at h_eq
      have h1 := (h_choose i₁ hi₁).choose_spec.2
      have h2 := (h_choose i₂ hi₂).choose_spec.2
      rw [h_eq] at h1
      by_contra h_ne
      rcases lt_or_gt_of_ne h_ne with h_lt | h_gt
      · have : P.pts i₁.succ ≤ P.pts i₂.castSucc :=
          P.strictMono.monotone (show i₁.val + 1 ≤ i₂.val by omega)
        linarith
      · have : P.pts i₂.succ ≤ P.pts i₁.castSucc :=
          P.strictMono.monotone (show i₂.val + 1 ≤ i₁.val by omega)
        linarith
  -- Assemble the final bound.
  calc
    upperDarbouxSum f P - upperDarbouxSum f Q
        = ∑ i : Fin P.n, diff_i i := h_diff_eq
    _ = ∑ i ∈ J2, diff_i i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ J2)
      intro i _ hi
      exact h_J1 i hi
    _ ≤ ∑ i ∈ J2, 2 * M * (P.pts i.succ - P.pts i.castSucc) :=
      Finset.sum_le_sum fun i _ => h_J2_bound i
    _ ≤ ∑ _i ∈ J2, 2 * M * P.mesh := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (subinterval_len_le_mesh P i) (by linarith)
    _ = (J2.card : ℝ) * (2 * M * P.mesh) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((P₀.n - 1 : ℕ) : ℝ) * (2 * M * P.mesh) := by
      apply mul_le_mul_of_nonneg_right
      · exact Nat.cast_le.mpr h_card_J2
      · have h_mesh_nn : 0 ≤ P.mesh := by
          unfold IntervalPartition.mesh
          have h_pos_n : 0 < P.n := by
            by_contra h0
            have hn0 : P.n = 0 := by omega
            have : P.pts 0 = P.pts (Fin.last P.n) := congrArg P.pts (Fin.ext (by simp [hn0]))
            rw [P.left_eq, P.right_eq] at this
            linarith
          exact le_trans (sub_nonneg.mpr (P.strictMono (show (⟨0, h_pos_n⟩ : Fin P.n).castSucc <
            (⟨0, h_pos_n⟩ : Fin P.n).succ from Fin.castSucc_lt_succ)).le)
            (subinterval_len_le_mesh P ⟨0, h_pos_n⟩)
        positivity
    _ = 2 * M * ((P₀.n - 1 : ℕ) : ℝ) * P.mesh := by ring

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes Darboux's Theorem on limits of upper and lower sums: for any
bounded real-valued function `f` on a non-degenerate compact interval `[a, b]`,
the upper Darboux sums converge to the upper Darboux integral and the lower
Darboux sums converge to the lower Darboux integral as the partition mesh
tends to `0`.
-/
theorem darboux_theorem
    (a b M : ℝ)
    (f : ℝ → ℝ)
    (h_order : a < b)
    (h_M_nn : 0 ≤ M)
    (h_bdd : ∀ x ∈ Set.Icc a b, |f x| ≤ M) :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ P : IntervalPartition a b, P.mesh < δ →
        |upperDarbouxSum f P - upperDarbouxIntegral a b f| < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ P : IntervalPartition a b, P.mesh < δ →
        |lowerDarbouxSum f P - lowerDarbouxIntegral a b f| < ε) := by
  -- Helper proving Part 1 for any bounded function `g`.
  have h_part1 : ∀ (g : ℝ → ℝ), (∀ x ∈ Set.Icc a b, |g x| ≤ M) →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ P : IntervalPartition a b, P.mesh < δ →
          |upperDarbouxSum g P - upperDarbouxIntegral a b g| < ε := by
    intro g hg ε hε
    by_cases hM0 : M = 0
    · -- Degenerate zero case: `g = 0` on `[a, b]`.
      have h_zero_sum : ∀ P : IntervalPartition a b, upperDarbouxSum g P = 0 := by
        intro P
        unfold upperDarbouxSum
        apply Finset.sum_eq_zero
        intro i _
        have h_img : g '' Set.Icc (P.pts i.castSucc) (P.pts i.succ) = {0} := by
          ext y
          simp only [Set.mem_image, Set.mem_singleton_iff]
          constructor
          · rintro ⟨x, hx, rfl⟩
            have h_mem : x ∈ Set.Icc a b :=
              ⟨le_trans (partition_pts_mem_Icc P i.castSucc).1 hx.1,
               le_trans hx.2 (partition_pts_mem_Icc P i.succ).2⟩
            have := hg x h_mem
            rw [hM0] at this
            exact abs_nonpos_iff.mp this
          · rintro rfl
            refine ⟨P.pts i.castSucc, ⟨le_rfl, (P.strictMono i.castSucc_lt_succ).le⟩, ?_⟩
            have := hg _ (partition_pts_mem_Icc P i.castSucc)
            rw [hM0] at this
            exact abs_nonpos_iff.mp this
        rw [h_img, csSup_singleton, zero_mul]
      have h_zero_int : upperDarbouxIntegral a b g = 0 := by
        unfold upperDarbouxIntegral
        have h_range : Set.range (upperDarbouxSum g : IntervalPartition a b → ℝ) = {0} := by
          ext y
          simp only [Set.mem_range, Set.mem_singleton_iff]
          constructor
          · rintro ⟨P, rfl⟩; exact h_zero_sum P
          · rintro rfl
            refine ⟨{
              n := 1
              pts := ![a, b]
              strictMono := fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all
              left_eq := rfl
              right_eq := rfl
            }, h_zero_sum _⟩
        rw [h_range, csInf_singleton]
      refine ⟨1, one_pos, fun P _ => ?_⟩
      rw [h_zero_sum P, h_zero_int, sub_self, abs_zero]
      exact hε
    · -- Non-degenerate case: `M > 0`.
      have hM_pos : 0 < M := lt_of_le_of_ne h_M_nn (Ne.symm hM0)
      have h_bddBelow : BddBelow (Set.range (upperDarbouxSum g : IntervalPartition a b → ℝ)) :=
        upperDarbouxSum_bddBelow g hg
      have h_ne_range : (Set.range (upperDarbouxSum g : IntervalPartition a b → ℝ)).Nonempty :=
        ⟨upperDarbouxSum g {
          n := 1
          pts := ![a, b]
          strictMono := fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all
          left_eq := rfl
          right_eq := rfl
        }, _, rfl⟩
      have h_lt_inf : upperDarbouxIntegral a b g < upperDarbouxIntegral a b g + ε / 2 := by linarith
      obtain ⟨_, ⟨P₀, rfl⟩, hP₀⟩ := exists_lt_of_csInf_lt h_ne_range h_lt_inf
      by_cases h_p_small : P₀.n ≤ 1
      · -- `P₀` has no interior points, so every partition `P` refines `P₀`.
        refine ⟨1, one_pos, fun P _ => ?_⟩
        have h_ref : partitionPointSet P₀ ⊆ partitionPointSet P := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
          have hj : j = 0 ∨ j = Fin.last P₀.n := by
            by_cases h0 : j.val = 0
            · left; exact Fin.ext h0
            · right; exact Fin.ext (by change j.val = P₀.n; omega)
          rcases hj with rfl | rfl
          · rw [P₀.left_eq]; exact (endpoints_mem_partitionPointSet P).1
          · rw [P₀.right_eq]; exact (endpoints_mem_partitionPointSet P).2
        have h_le : upperDarbouxSum g P ≤ upperDarbouxSum g P₀ :=
          upperDarbouxSum_mono_of_refinement g hg P₀ P h_ref
        have h_ge : upperDarbouxIntegral a b g ≤ upperDarbouxSum g P :=
          csInf_le h_bddBelow ⟨P, rfl⟩
        rw [abs_lt]
        constructor <;> linarith
      · -- Main case: `P₀.n ≥ 2`, so `p_int := P₀.n - 1 ≥ 1`.
        have hp_pos : (0 : ℝ) < ((P₀.n - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < P₀.n - 1 by omega)
        let δ : ℝ := ε / (4 * ((P₀.n - 1 : ℕ) : ℝ) * M)
        have hδ_pos : 0 < δ := by positivity
        refine ⟨δ, hδ_pos, fun P hP_mesh => ?_⟩
        let Q : IntervalPartition a b := commonRefinement h_order P P₀
        have h_ref0 : partitionPointSet P₀ ⊆ partitionPointSet Q := by
          rw [partitionPointSet_commonRefinement]
          exact Finset.subset_union_right
        have h_mono : upperDarbouxSum g Q ≤ upperDarbouxSum g P₀ :=
          upperDarbouxSum_mono_of_refinement g hg P₀ Q h_ref0
        have h_diff : upperDarbouxSum g P - upperDarbouxSum g Q ≤
            2 * M * ((P₀.n - 1 : ℕ) : ℝ) * P.mesh :=
          upperDarbouxSum_sub_commonRefinement_le h_order g hg hM_pos P P₀
        have h_diff_lt : 2 * M * ((P₀.n - 1 : ℕ) : ℝ) * P.mesh < ε / 2 := by
          calc
            2 * M * ((P₀.n - 1 : ℕ) : ℝ) * P.mesh
                < 2 * M * ((P₀.n - 1 : ℕ) : ℝ) * δ := by
                  apply mul_lt_mul_of_pos_left hP_mesh
                  positivity
            _ = ε / 2 := by
                  dsimp only [δ]
                  field_simp
                  ring
        have h_ge : upperDarbouxIntegral a b g ≤ upperDarbouxSum g P :=
          csInf_le h_bddBelow ⟨P, rfl⟩
        rw [abs_lt]
        constructor <;> linarith
  constructor
  · exact h_part1 f h_bdd
  · -- Part 2 follows by applying Part 1 to `-f`.
    intro ε hε
    have h_neg_bdd : ∀ x ∈ Set.Icc a b, |-f x| ≤ M := by
      intro x hx
      rw [abs_neg]
      exact h_bdd x hx
    obtain ⟨δ, hδ_pos, hδ⟩ := h_part1 (fun x => -f x) h_neg_bdd ε hε
    refine ⟨δ, hδ_pos, fun P hP => ?_⟩
    rw [lower_darboux_sum_eq_neg_upper, lower_darboux_integral_eq_neg_upper]
    have h_abs : |-upperDarbouxSum (fun x => -f x) P - -upperDarbouxIntegral a b (fun x => -f x)| =
        |upperDarbouxSum (fun x => -f x) P - upperDarbouxIntegral a b (fun x => -f x)| := by
      rw [show -upperDarbouxSum (fun x => -f x) P - -upperDarbouxIntegral a b (fun x => -f x) =
        -(upperDarbouxSum (fun x => -f x) P - upperDarbouxIntegral a b (fun x => -f x)) by ring,
        abs_neg]
    rw [h_abs]
    exact hδ P hP

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `darboux_theorem` are jointly satisfiable by
the non-constant function `f x = x` on the non-empty closed interval `[0, 1]`.
-/
lemma darboux_theorem_witness :
    ∃ (a b M : ℝ) (f : ℝ → ℝ),
      a < b ∧
      0 ≤ M ∧
      (∀ x ∈ Set.Icc a b, |f x| ≤ M) ∧
      (Set.Icc a b).Nonempty ∧
      (∃ x₁ ∈ Set.Icc a b, ∃ x₂ ∈ Set.Icc a b, f x₁ ≠ f x₂) := by
  refine ⟨0, 1, 1, id, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro x hx
    rw [abs_le]
    dsimp only [id_eq]
    exact ⟨by linarith [hx.1], hx.2⟩
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, by norm_num⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.interval_partition_trivial_mesh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms interval_partition_trivial_mesh

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.lower_darboux_sum_eq_neg_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lower_darboux_sum_eq_neg_upper

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.lower_darboux_integral_eq_neg_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lower_darboux_integral_eq_neg_upper

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.darboux_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms darboux_theorem

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.darboux_theorem_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms darboux_theorem_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1
