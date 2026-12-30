-- Zone 1: Targeted Imports
import Mathlib.Data.Finset.Sort
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 1
# Target: Theorem: Arbitrary Partition Darboux Inequality
# Markdown Proof: [[Proof of the Arbitrary Partition Darboux Inequality]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
  Theorem 6.4 (ISBN: 978-0-07-054235-8)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Partitions are represented as finite sets `Finset ℝ` containing the endpoints `a` and `b`
  and contained in `Set.Icc a b`. Boundedness of `f` on `Set.Icc a b` is expressed atomically
  via `BddBelow (f '' Set.Icc a b)` and `BddAbove (f '' Set.Icc a b)`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
Computes the lower Darboux sum of a real-valued function along a list of partition nodes
ordered in ascending sequence.

**Reference:** Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
Definition 6.2, ISBN: `978-0-07-054235-8`.
-/
noncomputable def lowerDarbouxListSum (f : ℝ → ℝ) : List ℝ → ℝ
  | x :: y :: rest => sInf (f '' Set.Icc x y) * (y - x) + lowerDarbouxListSum f (y :: rest)
  | _ => 0

/--
Computes the upper Darboux sum of a real-valued function along a list of partition nodes
ordered in ascending sequence.

**Reference:** Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
Definition 6.2, ISBN: `978-0-07-054235-8`.
-/
noncomputable def upperDarbouxListSum (f : ℝ → ℝ) : List ℝ → ℝ
  | x :: y :: rest => sSup (f '' Set.Icc x y) * (y - x) + upperDarbouxListSum f (y :: rest)
  | _ => 0

/--
Computes the lower Darboux sum of `f` over a finite partition `P : Finset ℝ` by sorting `P`
in ascending order.

**Reference:** Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
Definition 6.2, ISBN: `978-0-07-054235-8`.
-/
noncomputable def lowerDarbouxSum (f : ℝ → ℝ) (P : Finset ℝ) : ℝ :=
  lowerDarbouxListSum f (P.sort (· ≤ ·))

/--
Computes the upper Darboux sum of `f` over a finite partition `P : Finset ℝ` by sorting `P`
in ascending order.

**Reference:** Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
Definition 6.2, ISBN: `978-0-07-054235-8`.
-/
noncomputable def upperDarbouxSum (f : ℝ → ℝ) (P : Finset ℝ) : ℝ :=
  upperDarbouxListSum f (P.sort (· ≤ ·))

/--
Verifies that `lowerDarbouxSum` reduces to the canonical single-subinterval product
`sInf (f '' Set.Icc a b) * (b - a)` on the trivial two-point partition `{a, b}`.
-/
lemma lower_darboux_sum_pair_bridge (f : ℝ → ℝ) (a b : ℝ) (h_order : a < b) :
    lowerDarbouxSum f {a, b} = sInf (f '' Set.Icc a b) * (b - a) := by
  have h_sort : ({a, b} : Finset ℝ).sort (· ≤ ·) = [a, b] := by
    apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (Finset.pairwise_sort _ _) (by simp [le_of_lt h_order])
    have h_nd : ([a, b] : List ℝ).Nodup := by
      simp [ne_of_lt h_order]
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) h_nd).mpr ?_
    intro x
    simp [Finset.mem_sort]
  simp [lowerDarbouxSum, h_sort, lowerDarbouxListSum]

/--
Verifies that `upperDarbouxSum` reduces to the canonical single-subinterval product
`sSup (f '' Set.Icc a b) * (b - a)` on the trivial two-point partition `{a, b}`.
-/
lemma upper_darboux_sum_pair_bridge (f : ℝ → ℝ) (a b : ℝ) (h_order : a < b) :
    upperDarbouxSum f {a, b} = sSup (f '' Set.Icc a b) * (b - a) := by
  have h_sort : ({a, b} : Finset ℝ).sort (· ≤ ·) = [a, b] := by
    apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (Finset.pairwise_sort _ _) (by simp [le_of_lt h_order])
    have h_nd : ([a, b] : List ℝ).Nodup := by
      simp [ne_of_lt h_order]
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) h_nd).mpr ?_
    intro x
    simp [Finset.mem_sort]
  simp [upperDarbouxSum, h_sort, upperDarbouxListSum]

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes that the lower Darboux list sum never exceeds the upper Darboux list sum
along any sorted list of points contained in `[a, b]` when `f` is bounded on `[a, b]`.
-/
private lemma lower_le_upper_list_sum
    (f : ℝ → ℝ)
    (a b : ℝ)
    (h_bdd_below : BddBelow (f '' Set.Icc a b))
    (h_bdd_above : BddAbove (f '' Set.Icc a b)) :
    ∀ l : List ℝ,
      l.Pairwise (· ≤ ·) →
      (∀ x ∈ l, x ∈ Set.Icc a b) →
      lowerDarbouxListSum f l ≤ upperDarbouxListSum f l
  | [], _, _ => by simp [lowerDarbouxListSum, upperDarbouxListSum]
  | [_], _, _ => by simp [lowerDarbouxListSum, upperDarbouxListSum]
  | x :: y :: rest, h_sorted, h_mem => by
    rw [List.pairwise_cons] at h_sorted
    have h_xy : x ≤ y := h_sorted.1 y List.mem_cons_self
    have h_x_mem : x ∈ Set.Icc a b := h_mem x List.mem_cons_self
    have h_y_mem : y ∈ Set.Icc a b := h_mem y (List.mem_cons_of_mem x List.mem_cons_self)
    have h_sub : f '' Set.Icc x y ⊆ f '' Set.Icc a b :=
      Set.image_mono (Set.Icc_subset_Icc h_x_mem.1 h_y_mem.2)
    have h_fx_mem : f x ∈ f '' Set.Icc x y := ⟨x, ⟨le_rfl, h_xy⟩, rfl⟩
    have h_inf_le_sup : sInf (f '' Set.Icc x y) ≤ sSup (f '' Set.Icc x y) :=
      le_trans (csInf_le (h_bdd_below.mono h_sub) h_fx_mem)
        (le_csSup (h_bdd_above.mono h_sub) h_fx_mem)
    have h_len : 0 ≤ y - x := sub_nonneg.mpr h_xy
    have h_term : sInf (f '' Set.Icc x y) * (y - x) ≤ sSup (f '' Set.Icc x y) * (y - x) :=
      mul_le_mul_of_nonneg_right h_inf_le_sup h_len
    have h_tail : lowerDarbouxListSum f (y :: rest) ≤ upperDarbouxListSum f (y :: rest) :=
      lower_le_upper_list_sum f a b h_bdd_below h_bdd_above (y :: rest) h_sorted.2
        (fun z hz => h_mem z (List.mem_cons_of_mem x hz))
    simp only [lowerDarbouxListSum, upperDarbouxListSum]
    linarith

/--
Shows that inserting a single strictly interior point into a sorted list of partition nodes
does not decrease the lower Darboux list sum.
-/
private lemma lower_list_sum_insert_le
    (f : ℝ → ℝ)
    (a b : ℝ)
    (h_bdd_below : BddBelow (f '' Set.Icc a b)) :
    ∀ (l : List ℝ) (z : ℝ),
      l.Pairwise (· ≤ ·) →
      (∀ x ∈ l, x ∈ Set.Icc a b) →
      (match l with
       | x :: _ => x < z
       | [] => True) →
      (∀ h_ne : l ≠ [], z < l.getLast h_ne) →
      lowerDarbouxListSum f l ≤ lowerDarbouxListSum f (l.orderedInsert (· ≤ ·) z)
  | [], _, _, _, _, _ => by simp [lowerDarbouxListSum]
  | [x], z, _, _, h_xz, h_zl => by
    have h_zx : z < x := h_zl (List.cons_ne_nil x [])
    linarith
  | x :: y :: rest, z, h_sorted, h_mem, h_xz, h_zl => by
    rw [List.pairwise_cons] at h_sorted
    have h_xz_le : x ≤ z := le_of_lt h_xz
    have h_not_zx : ¬ z ≤ x := not_le.mpr h_xz
    by_cases h_zy : z ≤ y
    · -- z lies in (x, y]; split the subinterval [x, y] into [x, z] and [z, y].
      have h_x_mem : x ∈ Set.Icc a b := h_mem x List.mem_cons_self
      have h_y_mem : y ∈ Set.Icc a b := h_mem y (List.mem_cons_of_mem x List.mem_cons_self)
      have h_sub_xz : f '' Set.Icc x z ⊆ f '' Set.Icc x y :=
        Set.image_mono (Set.Icc_subset_Icc le_rfl h_zy)
      have h_sub_zy : f '' Set.Icc z y ⊆ f '' Set.Icc x y :=
        Set.image_mono (Set.Icc_subset_Icc h_xz_le le_rfl)
      have h_bdd_xy : BddBelow (f '' Set.Icc x y) :=
        h_bdd_below.mono (Set.image_mono (Set.Icc_subset_Icc h_x_mem.1 h_y_mem.2))
      have h_inf_xz : sInf (f '' Set.Icc x y) ≤ sInf (f '' Set.Icc x z) :=
        csInf_le_csInf h_bdd_xy ⟨f x, ⟨x, ⟨le_rfl, h_xz_le⟩, rfl⟩⟩ h_sub_xz
      have h_inf_zy : sInf (f '' Set.Icc x y) ≤ sInf (f '' Set.Icc z y) :=
        csInf_le_csInf h_bdd_xy ⟨f y, ⟨y, ⟨h_zy, le_rfl⟩, rfl⟩⟩ h_sub_zy
      have h_t1 : sInf (f '' Set.Icc x y) * (z - x) ≤ sInf (f '' Set.Icc x z) * (z - x) :=
        mul_le_mul_of_nonneg_right h_inf_xz (sub_nonneg.mpr h_xz_le)
      have h_t2 : sInf (f '' Set.Icc x y) * (y - z) ≤ sInf (f '' Set.Icc z y) * (y - z) :=
        mul_le_mul_of_nonneg_right h_inf_zy (sub_nonneg.mpr h_zy)
      have h_ord_eq : (x :: y :: rest).orderedInsert (· ≤ ·) z = x :: z :: y :: rest := by
        simp [List.orderedInsert, h_not_zx, h_zy]
      rw [h_ord_eq]
      simp only [lowerDarbouxListSum]
      linarith
    · -- z > y; recurse on the tail (y :: rest).
      have h_yz : y < z := lt_of_not_ge h_zy
      have h_ord_eq :
          (x :: y :: rest).orderedInsert (· ≤ ·) z =
            x :: (y :: rest).orderedInsert (· ≤ ·) z := by
        simp [List.orderedInsert, h_not_zx, h_zy]
      have h_tail := lower_list_sum_insert_le f a b h_bdd_below (y :: rest) z
        h_sorted.2 (fun w hw => h_mem w (List.mem_cons_of_mem x hw)) h_yz
        (fun _ => h_zl (List.cons_ne_nil x (y :: rest)))
      rw [h_ord_eq]
      have h_head_eq :
          lowerDarbouxListSum f (x :: (y :: rest).orderedInsert (· ≤ ·) z) =
            sInf (f '' Set.Icc x y) * (y - x) +
              lowerDarbouxListSum f ((y :: rest).orderedInsert (· ≤ ·) z) := by
        have h_ins_eq :
            (y :: rest).orderedInsert (· ≤ ·) z = y :: rest.orderedInsert (· ≤ ·) z := by
          simp [List.orderedInsert, h_zy]
        rw [h_ins_eq]
        rfl
      rw [h_head_eq]
      simp only [lowerDarbouxListSum]
      linarith

/--
Shows that inserting a single strictly interior point into a sorted list of partition nodes
does not increase the upper Darboux list sum.
-/
private lemma upper_list_sum_insert_le
    (f : ℝ → ℝ)
    (a b : ℝ)
    (h_bdd_above : BddAbove (f '' Set.Icc a b)) :
    ∀ (l : List ℝ) (z : ℝ),
      l.Pairwise (· ≤ ·) →
      (∀ x ∈ l, x ∈ Set.Icc a b) →
      (match l with
       | x :: _ => x < z
       | [] => True) →
      (∀ h_ne : l ≠ [], z < l.getLast h_ne) →
      upperDarbouxListSum f (l.orderedInsert (· ≤ ·) z) ≤ upperDarbouxListSum f l
  | [], _, _, _, _, _ => by simp [upperDarbouxListSum]
  | [x], z, _, _, h_xz, h_zl => by
    have h_zx : z < x := h_zl (List.cons_ne_nil x [])
    linarith
  | x :: y :: rest, z, h_sorted, h_mem, h_xz, h_zl => by
    rw [List.pairwise_cons] at h_sorted
    have h_xz_le : x ≤ z := le_of_lt h_xz
    have h_not_zx : ¬ z ≤ x := not_le.mpr h_xz
    by_cases h_zy : z ≤ y
    · have h_x_mem : x ∈ Set.Icc a b := h_mem x List.mem_cons_self
      have h_y_mem : y ∈ Set.Icc a b := h_mem y (List.mem_cons_of_mem x List.mem_cons_self)
      have h_sub_xz : f '' Set.Icc x z ⊆ f '' Set.Icc x y :=
        Set.image_mono (Set.Icc_subset_Icc le_rfl h_zy)
      have h_sub_zy : f '' Set.Icc z y ⊆ f '' Set.Icc x y :=
        Set.image_mono (Set.Icc_subset_Icc h_xz_le le_rfl)
      have h_bdd_xy : BddAbove (f '' Set.Icc x y) :=
        h_bdd_above.mono (Set.image_mono (Set.Icc_subset_Icc h_x_mem.1 h_y_mem.2))
      have h_sup_xz : sSup (f '' Set.Icc x z) ≤ sSup (f '' Set.Icc x y) :=
        csSup_le_csSup h_bdd_xy ⟨f x, ⟨x, ⟨le_rfl, h_xz_le⟩, rfl⟩⟩ h_sub_xz
      have h_sup_zy : sSup (f '' Set.Icc z y) ≤ sSup (f '' Set.Icc x y) :=
        csSup_le_csSup h_bdd_xy ⟨f y, ⟨y, ⟨h_zy, le_rfl⟩, rfl⟩⟩ h_sub_zy
      have h_t1 : sSup (f '' Set.Icc x z) * (z - x) ≤ sSup (f '' Set.Icc x y) * (z - x) :=
        mul_le_mul_of_nonneg_right h_sup_xz (sub_nonneg.mpr h_xz_le)
      have h_t2 : sSup (f '' Set.Icc z y) * (y - z) ≤ sSup (f '' Set.Icc x y) * (y - z) :=
        mul_le_mul_of_nonneg_right h_sup_zy (sub_nonneg.mpr h_zy)
      have h_ord_eq : (x :: y :: rest).orderedInsert (· ≤ ·) z = x :: z :: y :: rest := by
        simp [List.orderedInsert, h_not_zx, h_zy]
      rw [h_ord_eq]
      simp only [upperDarbouxListSum]
      linarith
    · have h_yz : y < z := lt_of_not_ge h_zy
      have h_ord_eq :
          (x :: y :: rest).orderedInsert (· ≤ ·) z =
            x :: (y :: rest).orderedInsert (· ≤ ·) z := by
        simp [List.orderedInsert, h_not_zx, h_zy]
      have h_tail := upper_list_sum_insert_le f a b h_bdd_above (y :: rest) z
        h_sorted.2 (fun w hw => h_mem w (List.mem_cons_of_mem x hw)) h_yz
        (fun _ => h_zl (List.cons_ne_nil x (y :: rest)))
      rw [h_ord_eq]
      have h_head_eq :
          upperDarbouxListSum f (x :: (y :: rest).orderedInsert (· ≤ ·) z) =
            sSup (f '' Set.Icc x y) * (y - x) +
              upperDarbouxListSum f ((y :: rest).orderedInsert (· ≤ ·) z) := by
        have h_ins_eq :
            (y :: rest).orderedInsert (· ≤ ·) z = y :: rest.orderedInsert (· ≤ ·) z := by
          simp [List.orderedInsert, h_zy]
        rw [h_ins_eq]
        rfl
      rw [h_head_eq]
      simp only [upperDarbouxListSum]
      linarith

/--
Relates inserting a new element `z` into a finite set `P` to `orderedInsert` on its sorted list.
-/
private lemma sort_insert_eq_orderedInsert
    (P : Finset ℝ) (z : ℝ) (h_not_mem : z ∉ P) :
    (insert z P).sort (· ≤ ·) = (P.sort (· ≤ ·)).orderedInsert (· ≤ ·) z := by
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Finset.pairwise_sort _ _)
    ((Finset.pairwise_sort P (· ≤ ·)).orderedInsert (r := (· ≤ ·)) z)
  have h_nd_ins : ((P.sort (· ≤ ·)).orderedInsert (· ≤ ·) z).Nodup := by
    have h_perm : ∀ (l : List ℝ) (w : ℝ), (l.orderedInsert (· ≤ ·) w).Perm (w :: l) := by
      intro l w
      induction l with
      | nil => simp [List.orderedInsert]
      | cons u us ih =>
        by_cases h_wu : w ≤ u
        · simp [List.orderedInsert, h_wu]
        · simp only [List.orderedInsert, h_wu, ↓reduceIte]
          exact ((ih.cons u).trans (List.Perm.swap w u us))
    rw [(h_perm (P.sort (· ≤ ·)) z).nodup_iff]
    exact List.nodup_cons.mpr ⟨by simpa [Finset.mem_sort] using h_not_mem, Finset.sort_nodup _ _⟩
  refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) h_nd_ins).mpr ?_
  intro x
  simp [Finset.mem_sort, List.mem_orderedInsert]

/--
Shows that adding a single element `z ∈ [a, b]` to a partition `P` of `[a, b]` does not
decrease the lower Darboux sum.
-/
private lemma lower_darboux_sum_insert_le
    (f : ℝ → ℝ) (a b : ℝ) (P : Finset ℝ) (z : ℝ)
    (h_bdd_below : BddBelow (f '' Set.Icc a b))
    (h_P_sub : ∀ x ∈ P, x ∈ Set.Icc a b)
    (h_P_a : a ∈ P)
    (h_P_b : b ∈ P)
    (h_z_mem : z ∈ Set.Icc a b) :
    lowerDarbouxSum f P ≤ lowerDarbouxSum f (insert z P) := by
  classical
  by_cases h_in : z ∈ P
  · simp [Finset.insert_eq_of_mem h_in]
  · have h_az : a < z := lt_of_le_of_ne h_z_mem.1 (fun h => h_in (h ▸ h_P_a))
    have h_zb : z < b := lt_of_le_of_ne h_z_mem.2 (fun h => h_in (h ▸ h_P_b))
    unfold lowerDarbouxSum
    rw [sort_insert_eq_orderedInsert P z h_in]
    apply lower_list_sum_insert_le f a b h_bdd_below
    · exact Finset.pairwise_sort _ _
    · intro x hx
      exact h_P_sub x ((Finset.mem_sort (· ≤ ·)).mp hx)
    · cases h_s : P.sort (· ≤ ·) with
      | nil => trivial
      | cons x xs =>
        have h_sorted : (x :: xs).Pairwise (· ≤ ·) := h_s ▸ Finset.pairwise_sort _ _
        have h_a_in : a ∈ x :: xs := h_s ▸ (Finset.mem_sort (· ≤ ·)).mpr h_P_a
        have h_x_le_a : x ≤ a := by
          cases List.mem_cons.mp h_a_in with
          | inl h_eq => exact le_of_eq h_eq.symm
          | inr h_tl => exact (List.pairwise_cons.mp h_sorted).1 a h_tl
        exact lt_of_le_of_lt h_x_le_a h_az
    · intro h_ne
      have h_b_in : b ∈ P.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr h_P_b
      have h_b_le_last : b ≤ (P.sort (· ≤ ·)).getLast h_ne := by
        have h_pw : (P.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
        clear h_P_a h_P_sub h_z_mem h_az h_zb h_in h_P_b
        generalize P.sort (· ≤ ·) = l at h_b_in h_ne h_pw ⊢
        induction l with
        | nil => contradiction
        | cons u us ih =>
          cases us with
          | nil =>
            simp only [List.mem_singleton] at h_b_in
            simp [h_b_in]
          | cons v vs =>
            rw [List.pairwise_cons] at h_pw
            cases List.mem_cons.mp h_b_in with
            | inl h_eq =>
              rw [h_eq]
              have h_last_mem : (v :: vs).getLast (List.cons_ne_nil v vs) ∈ v :: vs :=
                List.getLast_mem (List.cons_ne_nil v vs)
              exact h_pw.1 _ h_last_mem
            | inr h_tl =>
              exact ih h_tl (List.cons_ne_nil v vs) h_pw.2
      exact lt_of_lt_of_le h_zb h_b_le_last

/--
Shows that adding a single element `z ∈ [a, b]` to a partition `P` of `[a, b]` does not
increase the upper Darboux sum.
-/
private lemma upper_darboux_sum_insert_le
    (f : ℝ → ℝ) (a b : ℝ) (P : Finset ℝ) (z : ℝ)
    (h_bdd_above : BddAbove (f '' Set.Icc a b))
    (h_P_sub : ∀ x ∈ P, x ∈ Set.Icc a b)
    (h_P_a : a ∈ P)
    (h_P_b : b ∈ P)
    (h_z_mem : z ∈ Set.Icc a b) :
    upperDarbouxSum f (insert z P) ≤ upperDarbouxSum f P := by
  classical
  by_cases h_in : z ∈ P
  · simp [Finset.insert_eq_of_mem h_in]
  · have h_az : a < z := lt_of_le_of_ne h_z_mem.1 (fun h => h_in (h ▸ h_P_a))
    have h_zb : z < b := lt_of_le_of_ne h_z_mem.2 (fun h => h_in (h ▸ h_P_b))
    unfold upperDarbouxSum
    rw [sort_insert_eq_orderedInsert P z h_in]
    apply upper_list_sum_insert_le f a b h_bdd_above
    · exact Finset.pairwise_sort _ _
    · intro x hx
      exact h_P_sub x ((Finset.mem_sort (· ≤ ·)).mp hx)
    · cases h_s : P.sort (· ≤ ·) with
      | nil => trivial
      | cons x xs =>
        have h_sorted : (x :: xs).Pairwise (· ≤ ·) := h_s ▸ Finset.pairwise_sort _ _
        have h_a_in : a ∈ x :: xs := h_s ▸ (Finset.mem_sort (· ≤ ·)).mpr h_P_a
        have h_x_le_a : x ≤ a := by
          cases List.mem_cons.mp h_a_in with
          | inl h_eq => exact le_of_eq h_eq.symm
          | inr h_tl => exact (List.pairwise_cons.mp h_sorted).1 a h_tl
        exact lt_of_le_of_lt h_x_le_a h_az
    · intro h_ne
      have h_b_in : b ∈ P.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr h_P_b
      have h_b_le_last : b ≤ (P.sort (· ≤ ·)).getLast h_ne := by
        have h_pw : (P.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
        clear h_P_a h_P_sub h_z_mem h_az h_zb h_in h_P_b
        generalize P.sort (· ≤ ·) = l at h_b_in h_ne h_pw ⊢
        induction l with
        | nil => contradiction
        | cons u us ih =>
          cases us with
          | nil =>
            simp only [List.mem_singleton] at h_b_in
            simp [h_b_in]
          | cons v vs =>
            rw [List.pairwise_cons] at h_pw
            cases List.mem_cons.mp h_b_in with
            | inl h_eq =>
              rw [h_eq]
              have h_last_mem : (v :: vs).getLast (List.cons_ne_nil v vs) ∈ v :: vs :=
                List.getLast_mem (List.cons_ne_nil v vs)
              exact h_pw.1 _ h_last_mem
            | inr h_tl =>
              exact ih h_tl (List.cons_ne_nil v vs) h_pw.2
      exact lt_of_lt_of_le h_zb h_b_le_last

/--
Establishes lower Darboux sum monotonicity under refinement `P ⊆ Q`.
-/
private lemma lower_darboux_sum_mono
    (f : ℝ → ℝ) (a b : ℝ) (P Q : Finset ℝ)
    (h_bdd_below : BddBelow (f '' Set.Icc a b))
    (h_P_a : a ∈ P)
    (h_P_b : b ∈ P)
    (h_Q_sub : ∀ x ∈ Q, x ∈ Set.Icc a b)
    (h_sub : P ⊆ Q) :
    lowerDarbouxSum f P ≤ lowerDarbouxSum f Q := by
  classical
  have h_aux : ∀ S : Finset ℝ, (∀ x ∈ S, x ∈ Set.Icc a b) →
      lowerDarbouxSum f P ≤ lowerDarbouxSum f (P ∪ S) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert z S h_not_mem ih =>
      intro h_S_sub
      have h_union : P ∪ insert z S = insert z (P ∪ S) := by
        ext x; simp
      rw [h_union]
      have h_step1 : lowerDarbouxSum f P ≤ lowerDarbouxSum f (P ∪ S) :=
        ih (fun x hx => h_S_sub x (Finset.mem_insert_of_mem hx))
      have h_step2 : lowerDarbouxSum f (P ∪ S) ≤ lowerDarbouxSum f (insert z (P ∪ S)) :=
        lower_darboux_sum_insert_le f a b (P ∪ S) z h_bdd_below
          (fun x hx => by
            rcases Finset.mem_union.mp hx with hxP | hxS
            · exact h_Q_sub x (h_sub hxP)
            · exact h_S_sub x (Finset.mem_insert_of_mem hxS))
          (Finset.mem_union_left S h_P_a)
          (Finset.mem_union_left S h_P_b)
          (h_S_sub z (Finset.mem_insert_self z S))
      exact le_trans h_step1 h_step2
  have h_eq : P ∪ Q = Q := Finset.union_eq_right.mpr h_sub
  rw [← h_eq]
  exact h_aux Q h_Q_sub

/--
Establishes upper Darboux sum antitonicity under refinement `P ⊆ Q`.
-/
private lemma upper_darboux_sum_anti
    (f : ℝ → ℝ) (a b : ℝ) (P Q : Finset ℝ)
    (h_bdd_above : BddAbove (f '' Set.Icc a b))
    (h_P_a : a ∈ P)
    (h_P_b : b ∈ P)
    (h_Q_sub : ∀ x ∈ Q, x ∈ Set.Icc a b)
    (h_sub : P ⊆ Q) :
    upperDarbouxSum f Q ≤ upperDarbouxSum f P := by
  classical
  have h_aux : ∀ S : Finset ℝ, (∀ x ∈ S, x ∈ Set.Icc a b) →
      upperDarbouxSum f (P ∪ S) ≤ upperDarbouxSum f P := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert z S h_not_mem ih =>
      intro h_S_sub
      have h_union : P ∪ insert z S = insert z (P ∪ S) := by
        ext x; simp
      rw [h_union]
      have h_step1 : upperDarbouxSum f (insert z (P ∪ S)) ≤ upperDarbouxSum f (P ∪ S) :=
        upper_darboux_sum_insert_le f a b (P ∪ S) z h_bdd_above
          (fun x hx => by
            rcases Finset.mem_union.mp hx with hxP | hxS
            · exact h_Q_sub x (h_sub hxP)
            · exact h_S_sub x (Finset.mem_insert_of_mem hxS))
          (Finset.mem_union_left S h_P_a)
          (Finset.mem_union_left S h_P_b)
          (h_S_sub z (Finset.mem_insert_self z S))
      have h_step2 : upperDarbouxSum f (P ∪ S) ≤ upperDarbouxSum f P :=
        ih (fun x hx => h_S_sub x (Finset.mem_insert_of_mem hx))
      exact le_trans h_step1 h_step2
  have h_eq : P ∪ Q = Q := Finset.union_eq_right.mpr h_sub
  rw [← h_eq]
  exact h_aux Q h_Q_sub

-- Zone 5: Primary Target Theorem
/--
Establishes the arbitrary partition Darboux inequality: for any bounded function `f` on a
non-degenerate compact interval `[a, b]` and any two partitions `P₁` and `P₂` of `[a, b]`,
the lower Darboux sum on `P₁` is less than or equal to the upper Darboux sum on `P₂`.
-/
theorem arbitrary_partition_darboux_inequality
    (f : ℝ → ℝ)
    (a b : ℝ)
    (P₁ P₂ : Finset ℝ)
    (h_order : a < b)
    (h_bdd_below : BddBelow (f '' Set.Icc a b))
    (h_bdd_above : BddAbove (f '' Set.Icc a b))
    (h_P₁_sub : ∀ x ∈ P₁, x ∈ Set.Icc a b)
    (h_P₁_a : a ∈ P₁)
    (h_P₁_b : b ∈ P₁)
    (h_P₂_sub : ∀ x ∈ P₂, x ∈ Set.Icc a b)
    (h_P₂_a : a ∈ P₂)
    (h_P₂_b : b ∈ P₂) :
    lowerDarbouxSum f P₁ ≤ upperDarbouxSum f P₂ := by
  classical
  have _ : a < b := h_order
  -- Milestone 1: Form the common refinement `P* = P₁ ∪ P₂`.
  let P_star : Finset ℝ := P₁ ∪ P₂
  have h_star_sub : ∀ x ∈ P_star, x ∈ Set.Icc a b := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx₁ | hx₂
    · exact h_P₁_sub x hx₁
    · exact h_P₂_sub x hx₂
  have h_sub₁ : P₁ ⊆ P_star := Finset.subset_union_left
  have h_sub₂ : P₂ ⊆ P_star := Finset.subset_union_right
  -- Milestone 2: Apply monotonicity of Darboux sums under refinement.
  have h_lower_mono : lowerDarbouxSum f P₁ ≤ lowerDarbouxSum f P_star :=
    lower_darboux_sum_mono f a b P₁ P_star h_bdd_below h_P₁_a h_P₁_b h_star_sub h_sub₁
  have h_upper_anti : upperDarbouxSum f P_star ≤ upperDarbouxSum f P₂ :=
    upper_darboux_sum_anti f a b P₂ P_star h_bdd_above h_P₂_a h_P₂_b h_star_sub h_sub₂
  -- Milestone 3: Compare lower and upper Darboux sums on the common refinement `P*`.
  have h_common : lowerDarbouxSum f P_star ≤ upperDarbouxSum f P_star :=
    lower_le_upper_list_sum f a b h_bdd_below h_bdd_above (P_star.sort (· ≤ ·))
      (Finset.pairwise_sort _ _)
      (fun x hx => h_star_sub x ((Finset.mem_sort (· ≤ ·)).mp hx))
  -- Milestone 4: Chain the inequalities by transitivity on `ℝ`.
  calc
    lowerDarbouxSum f P₁ ≤ lowerDarbouxSum f P_star := h_lower_mono
    _ ≤ upperDarbouxSum f P_star := h_common
    _ ≤ upperDarbouxSum f P₂ := h_upper_anti

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `arbitrary_partition_darboux_inequality` are jointly
satisfiable by a non-constant bounded function and two distinct partitions on `[0, 1]`.
-/
lemma arbitrary_partition_darboux_inequality_witness :
    ∃ (f : ℝ → ℝ) (a b : ℝ) (P₁ P₂ : Finset ℝ),
      a < b ∧
      BddBelow (f '' Set.Icc a b) ∧
      BddAbove (f '' Set.Icc a b) ∧
      (∀ x ∈ P₁, x ∈ Set.Icc a b) ∧ a ∈ P₁ ∧ b ∈ P₁ ∧
      (∀ x ∈ P₂, x ∈ Set.Icc a b) ∧ a ∈ P₂ ∧ b ∈ P₂ ∧
      (Set.Icc a b).Nonempty ∧
      P₁ ≠ P₂ ∧
      (∃ t₁ ∈ Set.Icc a b, ∃ t₂ ∈ Set.Icc a b, f t₁ ≠ f t₂) := by
  refine ⟨id, 0, 1, {0, 1}, {0, 1 / 2, 1}, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨0, fun _ ⟨x, hx, hfx⟩ => hfx ▸ hx.1⟩
  · exact ⟨1, fun _ ⟨x, hx, hfx⟩ => hfx ▸ hx.2⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> constructor <;> norm_num
  · simp
  · simp
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> constructor <;> norm_num
  · simp
  · simp
  · exact ⟨0, by norm_num, by norm_num⟩
  · intro h_eq
    have h_half : (1 / 2 : ℝ) ∈ ({0, 1 / 2, 1} : Finset ℝ) := by simp
    rw [← h_eq] at h_half
    norm_num at h_half
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.lower_darboux_sum_pair_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lower_darboux_sum_pair_bridge

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.upper_darboux_sum_pair_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms upper_darboux_sum_pair_bridge

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.arbitrary_partition_darboux_inequality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms arbitrary_partition_darboux_inequality

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.arbitrary_partition_darboux_inequality_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms arbitrary_partition_darboux_inequality_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1
