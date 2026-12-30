-- Zone 1: Targeted Imports
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration (Chapter 1)
# Target: Theorem: Darboux Sum Monotonicity Under Refinement
# Markdown Proof: [[Proof of the Darboux Sum Monotonicity Under Refinement]]
# Primary Source: Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Theorem 6.4
  (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Partitions are represented as finite sets of real nodes `P : Finset ℝ` containing the
  endpoints `a` and `b` with all nodes in `Set.Icc a b`, so refinement is literally `P ⊆ P'`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1

-- Zone 3: Novel Domain Definitions and Bridge Lemmas

/--
Computes the upper Darboux sum of a real-valued function `f` along a list of consecutive
partition nodes by summing `sup_{x ∈ [x_{i-1}, x_i]} f(x) * (x_i - x_{i-1})` over adjacent pairs.

**Reference:** Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Definition 6.1,
ISBN: `978-0070542358`.
-/
noncomputable def upperSumList (f : ℝ → ℝ) : List ℝ → ℝ
  | x :: y :: rest => sSup (f '' Set.Icc x y) * (y - x) + upperSumList f (y :: rest)
  | _ => 0

/--
Computes the lower Darboux sum of a real-valued function `f` along a list of consecutive
partition nodes by summing `inf_{x ∈ [x_{i-1}, x_i]} f(x) * (x_i - x_{i-1})` over adjacent pairs.

**Reference:** Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Definition 6.1,
ISBN: `978-0070542358`.
-/
noncomputable def lowerSumList (f : ℝ → ℝ) : List ℝ → ℝ
  | x :: y :: rest => sInf (f '' Set.Icc x y) * (y - x) + lowerSumList f (y :: rest)
  | _ => 0

/--
Defines the upper Darboux sum `S(f; P)` of `f` with respect to a finite partition `P : Finset ℝ`
by sorting the nodes of `P` in ascending order.

**Reference:** Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Definition 6.1,
ISBN: `978-0070542358`.
-/
noncomputable def upperDarbouxSum (f : ℝ → ℝ) (P : Finset ℝ) : ℝ :=
  upperSumList f (P.sort (· ≤ ·))

/--
Defines the lower Darboux sum `s(f; P)` of `f` with respect to a finite partition `P : Finset ℝ`
by sorting the nodes of `P` in ascending order.

**Reference:** Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Definition 6.1,
ISBN: `978-0070542358`.
-/
noncomputable def lowerDarbouxSum (f : ℝ → ℝ) (P : Finset ℝ) : ℝ :=
  lowerSumList f (P.sort (· ≤ ·))

/--
Verifies that `upperDarbouxSum` reduces to `sSup (f '' Set.Icc a b) * (b - a)` for the
trivial two-point partition `{a, b}` with `a < b`.
-/
lemma upper_darboux_sum_pair_bridge (f : ℝ → ℝ) (a b : ℝ) (h_order : a < b) :
    upperDarbouxSum f {a, b} = sSup (f '' Set.Icc a b) * (b - a) := by
  have h_sort : ({a, b} : Finset ℝ).sort (· ≤ ·) = [a, b] := by
    have h_perm : List.Perm (({a, b} : Finset ℝ).sort (· ≤ ·)) [a, b] := by
      have h1 := Finset.sort_perm_toList ({a, b} : Finset ℝ) (· ≤ ·)
      have h_ne : a ∉ ({b} : Finset ℝ) := by simp [ne_of_lt h_order]
      have h2 := Finset.toList_insert h_ne
      exact h1.trans (by simpa [Finset.toList_singleton] using h2)
    have h_pw_ab : ([a, b] : List ℝ).Pairwise (· ≤ ·) := by simp [le_of_lt h_order]
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (Finset.pairwise_sort ({a, b} : Finset ℝ) (· ≤ ·)) h_pw_ab h_perm
  simp [upperDarbouxSum, h_sort, upperSumList]

/--
Verifies that `lowerDarbouxSum` reduces to `sInf (f '' Set.Icc a b) * (b - a)` for the
trivial two-point partition `{a, b}` with `a < b`.
-/
lemma lower_darboux_sum_pair_bridge (f : ℝ → ℝ) (a b : ℝ) (h_order : a < b) :
    lowerDarbouxSum f {a, b} = sInf (f '' Set.Icc a b) * (b - a) := by
  have h_sort : ({a, b} : Finset ℝ).sort (· ≤ ·) = [a, b] := by
    have h_perm : List.Perm (({a, b} : Finset ℝ).sort (· ≤ ·)) [a, b] := by
      have h1 := Finset.sort_perm_toList ({a, b} : Finset ℝ) (· ≤ ·)
      have h_ne : a ∉ ({b} : Finset ℝ) := by simp [ne_of_lt h_order]
      have h2 := Finset.toList_insert h_ne
      exact h1.trans (by simpa [Finset.toList_singleton] using h2)
    have h_pw_ab : ([a, b] : List ℝ).Pairwise (· ≤ ·) := by simp [le_of_lt h_order]
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (Finset.pairwise_sort ({a, b} : Finset ℝ) (· ≤ ·)) h_pw_ab h_perm
  simp [lowerDarbouxSum, h_sort, lowerSumList]

-- Zone 4: Private Algebraic Helper Lemmas

/--
Inserts a real number `z` into a list of real numbers while preserving ascending order.
-/
private noncomputable def insertSorted (z : ℝ) : List ℝ → List ℝ
  | [] => [z]
  | x :: rest => if z ≤ x then z :: x :: rest else x :: insertSorted z rest

/--
Establishes that splitting an interval `[x, y]` at an interior point `z` cannot increase
the single-interval upper Darboux contribution when `f` is bounded above on `[x, y]`.
-/
private lemma upper_split_le
    (f : ℝ → ℝ) (x z y : ℝ)
    (h_xz : x < z) (h_zy : z < y)
    (h_bdd : BddAbove (f '' Set.Icc x y)) :
    sSup (f '' Set.Icc x z) * (z - x) + sSup (f '' Set.Icc z y) * (y - z) ≤
      sSup (f '' Set.Icc x y) * (y - x) := by
  have h_sub_left : f '' Set.Icc x z ⊆ f '' Set.Icc x y :=
    Set.image_mono (Set.Icc_subset_Icc_right (le_of_lt h_zy))
  have h_sub_right : f '' Set.Icc z y ⊆ f '' Set.Icc x y :=
    Set.image_mono (Set.Icc_subset_Icc_left (le_of_lt h_xz))
  have h_ne_left : (f '' Set.Icc x z).Nonempty := ⟨f x, x, ⟨le_rfl, le_of_lt h_xz⟩, rfl⟩
  have h_ne_right : (f '' Set.Icc z y).Nonempty := ⟨f z, z, ⟨le_rfl, le_of_lt h_zy⟩, rfl⟩
  have h_sup_left : sSup (f '' Set.Icc x z) ≤ sSup (f '' Set.Icc x y) :=
    csSup_le_csSup h_bdd h_ne_left h_sub_left
  have h_sup_right : sSup (f '' Set.Icc z y) ≤ sSup (f '' Set.Icc x y) :=
    csSup_le_csSup h_bdd h_ne_right h_sub_right
  have h_dx_left : 0 ≤ z - x := by linarith
  have h_dx_right : 0 ≤ y - z := by linarith
  have h_diff :
      sSup (f '' Set.Icc x y) * (y - x) -
        (sSup (f '' Set.Icc x z) * (z - x) + sSup (f '' Set.Icc z y) * (y - z)) =
      (sSup (f '' Set.Icc x y) - sSup (f '' Set.Icc x z)) * (z - x) +
        (sSup (f '' Set.Icc x y) - sSup (f '' Set.Icc z y)) * (y - z) := by
    ring
  nlinarith

/--
Establishes that splitting an interval `[x, y]` at an interior point `z` cannot decrease
the single-interval lower Darboux contribution when `f` is bounded below on `[x, y]`.
-/
private lemma lower_split_ge
    (f : ℝ → ℝ) (x z y : ℝ)
    (h_xz : x < z) (h_zy : z < y)
    (h_bdd : BddBelow (f '' Set.Icc x y)) :
    sInf (f '' Set.Icc x y) * (y - x) ≤
      sInf (f '' Set.Icc x z) * (z - x) + sInf (f '' Set.Icc z y) * (y - z) := by
  have h_sub_left : f '' Set.Icc x z ⊆ f '' Set.Icc x y :=
    Set.image_mono (Set.Icc_subset_Icc_right (le_of_lt h_zy))
  have h_sub_right : f '' Set.Icc z y ⊆ f '' Set.Icc x y :=
    Set.image_mono (Set.Icc_subset_Icc_left (le_of_lt h_xz))
  have h_ne_left : (f '' Set.Icc x z).Nonempty := ⟨f x, x, ⟨le_rfl, le_of_lt h_xz⟩, rfl⟩
  have h_ne_right : (f '' Set.Icc z y).Nonempty := ⟨f z, z, ⟨le_rfl, le_of_lt h_zy⟩, rfl⟩
  have h_inf_left : sInf (f '' Set.Icc x y) ≤ sInf (f '' Set.Icc x z) :=
    csInf_le_csInf h_bdd h_ne_left h_sub_left
  have h_inf_right : sInf (f '' Set.Icc x y) ≤ sInf (f '' Set.Icc z y) :=
    csInf_le_csInf h_bdd h_ne_right h_sub_right
  have h_dx_left : 0 ≤ z - x := by linarith
  have h_dx_right : 0 ≤ y - z := by linarith
  have h_diff :
      (sInf (f '' Set.Icc x z) * (z - x) + sInf (f '' Set.Icc z y) * (y - z)) -
        sInf (f '' Set.Icc x y) * (y - x) =
      (sInf (f '' Set.Icc x z) - sInf (f '' Set.Icc x y)) * (z - x) +
        (sInf (f '' Set.Icc z y) - sInf (f '' Set.Icc x y)) * (y - z) := by
    ring
  nlinarith

/--
Proves single-point refinement monotonicity for `upperSumList` along a strictly sorted list
whenever `z` lies strictly between the endpoints and is not already present.
-/
private lemma upper_sum_list_insert_le
    (f : ℝ → ℝ) (a b z : ℝ)
    (h_bdd : BddAbove (f '' Set.Icc a b)) :
    ∀ (l : List ℝ),
      l.Pairwise (· < ·) →
      (∀ x ∈ l, x ∈ Set.Icc a b) →
      z ∉ l →
      (∃ x ∈ l, x < z) →
      (∃ y ∈ l, z < y) →
      upperSumList f (insertSorted z l) ≤ upperSumList f l
  | [], _, _, _, ⟨_, hx, _⟩, _ => by simp at hx
  | [x], _, _, _, ⟨u, hu, hux⟩, ⟨v, hv, hzv⟩ => by
      simp only [List.mem_singleton] at hu hv
      subst hu; subst hv
      linarith
  | x :: y :: rest, h_pw, h_mem, h_not_mem, ⟨u, hu, huz⟩, ⟨v, hv, hzv⟩ => by
      rw [List.pairwise_cons] at h_pw
      have h_xy : x < y := h_pw.1 y (by simp)
      have h_x_in : x ∈ Set.Icc a b := h_mem x (by simp)
      have h_y_in : y ∈ Set.Icc a b := h_mem y (by simp)
      have h_xz_ne : z ≠ x := fun h => h_not_mem (by simp [h])
      have h_yz_ne : z ≠ y := fun h => h_not_mem (by simp [h])
      have h_x_lt_z : x < z := by
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact huz
        · exact lt_trans (h_pw.1 u hu') huz
      have h_not_zx : ¬ z ≤ x := not_le_of_gt h_x_lt_z
      by_cases h_zy : z ≤ y
      · have h_z_lt_y : z < y := lt_of_le_of_ne h_zy h_yz_ne
        have h_sub_bdd : BddAbove (f '' Set.Icc x y) :=
          h_bdd.mono (Set.image_mono (Set.Icc_subset_Icc h_x_in.1 h_y_in.2))
        have h_split := upper_split_le f x z y h_x_lt_z h_z_lt_y h_sub_bdd
        simp only [insertSorted, h_not_zx, h_zy, ↓reduceIte, upperSumList]
        linarith
      · have h_y_lt_z : y < z := lt_of_not_ge h_zy
        have h_not_mem' : z ∉ y :: rest := fun h => h_not_mem (List.mem_cons_of_mem x h)
        have h_mem' : ∀ w ∈ y :: rest, w ∈ Set.Icc a b :=
          fun w hw => h_mem w (List.mem_cons_of_mem x hw)
        have h_v_in' : ∃ w ∈ y :: rest, z < w := by
          rcases List.mem_cons.mp hv with rfl | hv'
          · linarith
          · exact ⟨v, hv', hzv⟩
        have h_ih := upper_sum_list_insert_le f a b z h_bdd (y :: rest) h_pw.2 h_mem'
          h_not_mem' ⟨y, by simp, h_y_lt_z⟩ h_v_in'
        simp only [insertSorted, h_not_zx, h_zy, ↓reduceIte, upperSumList]
        simp only [insertSorted, h_zy, ↓reduceIte] at h_ih
        linarith

/--
Proves single-point refinement monotonicity for `lowerSumList` along a strictly sorted list
whenever `z` lies strictly between the endpoints and is not already present.
-/
private lemma lower_sum_list_insert_ge
    (f : ℝ → ℝ) (a b z : ℝ)
    (h_bdd : BddBelow (f '' Set.Icc a b)) :
    ∀ (l : List ℝ),
      l.Pairwise (· < ·) →
      (∀ x ∈ l, x ∈ Set.Icc a b) →
      z ∉ l →
      (∃ x ∈ l, x < z) →
      (∃ y ∈ l, z < y) →
      lowerSumList f l ≤ lowerSumList f (insertSorted z l)
  | [], _, _, _, ⟨_, hx, _⟩, _ => by simp at hx
  | [x], _, _, _, ⟨u, hu, hux⟩, ⟨v, hv, hzv⟩ => by
      simp only [List.mem_singleton] at hu hv
      subst hu; subst hv
      linarith
  | x :: y :: rest, h_pw, h_mem, h_not_mem, ⟨u, hu, huz⟩, ⟨v, hv, hzv⟩ => by
      rw [List.pairwise_cons] at h_pw
      have h_xy : x < y := h_pw.1 y (by simp)
      have h_x_in : x ∈ Set.Icc a b := h_mem x (by simp)
      have h_y_in : y ∈ Set.Icc a b := h_mem y (by simp)
      have h_yz_ne : z ≠ y := fun h => h_not_mem (by simp [h])
      have h_x_lt_z : x < z := by
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact huz
        · exact lt_trans (h_pw.1 u hu') huz
      have h_not_zx : ¬ z ≤ x := not_le_of_gt h_x_lt_z
      by_cases h_zy : z ≤ y
      · have h_z_lt_y : z < y := lt_of_le_of_ne h_zy h_yz_ne
        have h_sub_bdd : BddBelow (f '' Set.Icc x y) :=
          h_bdd.mono (Set.image_mono (Set.Icc_subset_Icc h_x_in.1 h_y_in.2))
        have h_split := lower_split_ge f x z y h_x_lt_z h_z_lt_y h_sub_bdd
        simp only [insertSorted, h_not_zx, h_zy, ↓reduceIte, lowerSumList]
        linarith
      · have h_y_lt_z : y < z := lt_of_not_ge h_zy
        have h_not_mem' : z ∉ y :: rest := fun h => h_not_mem (List.mem_cons_of_mem x h)
        have h_mem' : ∀ w ∈ y :: rest, w ∈ Set.Icc a b :=
          fun w hw => h_mem w (List.mem_cons_of_mem x hw)
        have h_v_in' : ∃ w ∈ y :: rest, z < w := by
          rcases List.mem_cons.mp hv with rfl | hv'
          · linarith
          · exact ⟨v, hv', hzv⟩
        have h_ih := lower_sum_list_insert_ge f a b z h_bdd (y :: rest) h_pw.2 h_mem'
          h_not_mem' ⟨y, by simp, h_y_lt_z⟩ h_v_in'
        simp only [insertSorted, h_not_zx, h_zy, ↓reduceIte, lowerSumList]
        simp only [insertSorted, h_zy, ↓reduceIte] at h_ih
        linarith

/--
Verifies that `insertSorted z l` is sorted by `(· ≤ ·)` whenever `l` is sorted by `(· ≤ ·)`.
-/
private lemma insertSorted_pairwise_le (z : ℝ) :
    ∀ (l : List ℝ), l.Pairwise (· ≤ ·) → (insertSorted z l).Pairwise (· ≤ ·)
  | [], _ => by simp [insertSorted]
  | x :: rest, h_pw => by
      rw [List.pairwise_cons] at h_pw
      by_cases h_zx : z ≤ x
      · simp only [insertSorted, h_zx, ↓reduceIte]
        rw [List.pairwise_cons]
        refine ⟨?_, List.pairwise_cons.mpr h_pw⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact h_zx
        · exact le_trans h_zx (h_pw.1 w hw')
      · have h_xz : x ≤ z := le_of_not_ge h_zx
        simp only [insertSorted, h_zx, ↓reduceIte]
        rw [List.pairwise_cons]
        refine ⟨?_, insertSorted_pairwise_le z rest h_pw.2⟩
        intro w hw
        have : w = z ∨ w ∈ rest := by
          clear h_pw h_xz h_zx
          induction rest generalizing w with
          | nil =>
              simp only [insertSorted, List.mem_singleton] at hw
              exact Or.inl hw
          | cons y ys ih =>
              simp only [insertSorted] at hw
              by_cases h_zy : z ≤ y
              · simp only [h_zy, ↓reduceIte, List.mem_cons] at hw
                rcases hw with rfl | rfl | hw'
                · exact Or.inl rfl
                · exact Or.inr (by simp)
                · exact Or.inr (List.mem_cons_of_mem y hw')
              · simp only [h_zy, ↓reduceIte, List.mem_cons] at hw
                rcases hw with rfl | hw'
                · exact Or.inr (by simp)
                · rcases ih w hw' with rfl | h'
                  · exact Or.inl rfl
                  · exact Or.inr (List.mem_cons_of_mem y h')
        rcases this with rfl | hw'
        · exact h_xz
        · exact h_pw.1 w hw'

/--
Verifies that `insertSorted z l` is a permutation of `z :: l`.
-/
private lemma insertSorted_perm (z : ℝ) :
    ∀ (l : List ℝ), List.Perm (insertSorted z l) (z :: l)
  | [] => by simp [insertSorted]
  | x :: rest => by
      by_cases h_zx : z ≤ x
      · simp [insertSorted, h_zx]
      · simp only [insertSorted, h_zx, ↓reduceIte]
        exact (List.Perm.cons x (insertSorted_perm z rest)).trans (List.Perm.swap z x rest)

/--
Identifies `(insert z P).sort (· ≤ ·)` with `insertSorted z (P.sort (· ≤ ·))` when `z ∉ P`.
-/
private lemma sort_insert_eq (P : Finset ℝ) (z : ℝ) (h_not_mem : z ∉ P) :
    (insert z P).sort (· ≤ ·) = insertSorted z (P.sort (· ≤ ·)) := by
  have h_perm :
      List.Perm ((insert z P).sort (· ≤ ·)) (insertSorted z (P.sort (· ≤ ·))) := by
    have h1 : List.Perm ((insert z P).sort (· ≤ ·)) (z :: P.sort (· ≤ ·)) := by
      have h_a := Finset.sort_perm_toList (insert z P) (· ≤ ·)
      have h_b := Finset.toList_insert h_not_mem
      have h_c := (Finset.sort_perm_toList P (· ≤ ·)).symm
      exact h_a.trans (h_b.trans (List.Perm.cons z h_c))
    exact h1.trans (insertSorted_perm z (P.sort (· ≤ ·))).symm
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Finset.pairwise_sort (insert z P) (· ≤ ·))
    (insertSorted_pairwise_le z (P.sort (· ≤ ·)) (Finset.pairwise_sort P (· ≤ ·)))
    h_perm

/--
Establishes Case 1 (single-point refinement) for both upper and lower Darboux sums.
-/
private lemma darboux_single_insert
    (f : ℝ → ℝ) (a b z : ℝ) (P : Finset ℝ)
    (h_bdd_above : BddAbove (f '' Set.Icc a b))
    (h_bdd_below : BddBelow (f '' Set.Icc a b))
    (h_a_mem : a ∈ P) (h_b_mem : b ∈ P)
    (h_sub : ∀ x ∈ P, x ∈ Set.Icc a b)
    (h_z_in : z ∈ Set.Icc a b)
    (h_z_not_mem : z ∉ P) :
    lowerDarbouxSum f P ≤ lowerDarbouxSum f (insert z P) ∧
      upperDarbouxSum f (insert z P) ≤ upperDarbouxSum f P := by
  have h_sort_eq := sort_insert_eq P z h_z_not_mem
  have h_pw_lt : (P.sort (· ≤ ·)).Pairwise (· < ·) :=
    (Finset.pairwise_sort P (· ≤ ·)).and (Finset.sort_nodup P (· ≤ ·)) |>.imp
      fun {x y} ⟨h_le, h_ne⟩ => lt_of_le_of_ne h_le h_ne
  have h_mem_list : ∀ x ∈ P.sort (· ≤ ·), x ∈ Set.Icc a b :=
    fun x hx => h_sub x ((Finset.mem_sort (· ≤ ·)).mp hx)
  have h_z_not_list : z ∉ P.sort (· ≤ ·) :=
    fun h => h_z_not_mem ((Finset.mem_sort (· ≤ ·)).mp h)
  have h_az : a < z := lt_of_le_of_ne h_z_in.1 (fun h => h_z_not_mem (h ▸ h_a_mem))
  have h_zb : z < b := lt_of_le_of_ne h_z_in.2 (fun h => h_z_not_mem (h ▸ h_b_mem))
  have h_ex_lt : ∃ x ∈ P.sort (· ≤ ·), x < z :=
    ⟨a, (Finset.mem_sort (· ≤ ·)).mpr h_a_mem, h_az⟩
  have h_ex_gt : ∃ y ∈ P.sort (· ≤ ·), z < y :=
    ⟨b, (Finset.mem_sort (· ≤ ·)).mpr h_b_mem, h_zb⟩
  constructor
  · unfold lowerDarbouxSum
    rw [h_sort_eq]
    exact lower_sum_list_insert_ge f a b z h_bdd_below (P.sort (· ≤ ·))
      h_pw_lt h_mem_list h_z_not_list h_ex_lt h_ex_gt
  · unfold upperDarbouxSum
    rw [h_sort_eq]
    exact upper_sum_list_insert_le f a b z h_bdd_above (P.sort (· ≤ ·))
      h_pw_lt h_mem_list h_z_not_list h_ex_lt h_ex_gt

-- Zone 5: Primary Target Theorem

/--
Establishes monotonicity of the lower and upper Darboux sums under arbitrary finite refinement
of a partition of a non-degenerate compact interval `[a, b]`: if `f` is bounded on `[a, b]` and
`P ⊆ P'` are partitions of `[a, b]`, then `s(f; P) ≤ s(f; P')` and `S(f; P') ≤ S(f; P)`.
-/
theorem darboux_sum_monotonicity_under_refinement
    (f : ℝ → ℝ)
    (a b : ℝ)
    (h_order : a < b)
    (h_bdd_above : BddAbove (f '' Set.Icc a b))
    (h_bdd_below : BddBelow (f '' Set.Icc a b))
    (P P' : Finset ℝ)
    (h_a_mem : a ∈ P)
    (h_b_mem : b ∈ P)
    (h_P_sub : ∀ x ∈ P, x ∈ Set.Icc a b)
    (h_P'_sub : ∀ x ∈ P', x ∈ Set.Icc a b)
    (h_refine : P ⊆ P') :
    lowerDarbouxSum f P ≤ lowerDarbouxSum f P' ∧
      upperDarbouxSum f P' ≤ upperDarbouxSum f P := by
  -- Reference `h_order` to confirm the interval is non-degenerate.
  have _ : a ≤ b := le_of_lt h_order
  -- Milestone: Induct on the number of added nodes `p = (P' \ P).card`.
  have h_ind : ∀ n : ℕ, ∀ Q : Finset ℝ,
      a ∈ Q → b ∈ Q → (∀ x ∈ Q, x ∈ Set.Icc a b) → Q ⊆ P' → (P' \ Q).card = n →
      lowerDarbouxSum f Q ≤ lowerDarbouxSum f P' ∧
        upperDarbouxSum f P' ≤ upperDarbouxSum f Q := by
    intro n
    induction n with
    | zero =>
        intro Q _ _ _ h_Q_sub h_card
        have h_sdiff_empty : P' \ Q = ∅ := Finset.card_eq_zero.mp h_card
        have h_eq : P' = Q :=
          Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h_sdiff_empty) h_Q_sub
        rw [h_eq]
        exact ⟨le_rfl, le_rfl⟩
    | succ k ih =>
        intro Q h_Qa h_Qb h_Q_in h_Q_sub h_card
        have h_sdiff_ne : (P' \ Q).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨z, hz⟩ := h_sdiff_ne
        have h_z_P' : z ∈ P' := (Finset.mem_sdiff.mp hz).1
        have h_z_not_Q : z ∉ Q := (Finset.mem_sdiff.mp hz).2
        have h_step := darboux_single_insert f a b z Q h_bdd_above h_bdd_below
          h_Qa h_Qb h_Q_in (h_P'_sub z h_z_P') h_z_not_Q
        have h_ins_sub : insert z Q ⊆ P' := Finset.insert_subset h_z_P' h_Q_sub
        have h_ins_in : ∀ x ∈ insert z Q, x ∈ Set.Icc a b := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact h_P'_sub _ h_z_P'
          · exact h_Q_in x hx'
        have h_sdiff_eq : P' \ insert z Q = (P' \ Q).erase z := by
          ext w
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
          tauto
        have h_card_step : (P' \ insert z Q).card = k := by
          rw [h_sdiff_eq, Finset.card_erase_of_mem hz, h_card]
          omega
        have h_rest := ih (insert z Q) (Finset.mem_insert_of_mem h_Qa)
          (Finset.mem_insert_of_mem h_Qb) h_ins_in h_ins_sub h_card_step
        exact ⟨le_trans h_step.1 h_rest.1, le_trans h_rest.2 h_step.2⟩
  exact h_ind (P' \ P).card P h_a_mem h_b_mem h_P_sub h_refine rfl

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that all premises of `darboux_sum_monotonicity_under_refinement` are jointly
satisfiable by the non-constant identity function on `[0, 1]` with a strict refinement
`{0, 1} ⊂ {0, 1/2, 1}`.
-/
lemma darboux_sum_monotonicity_under_refinement_witness :
    ∃ (f : ℝ → ℝ) (a b : ℝ) (P P' : Finset ℝ),
      a < b ∧
      BddAbove (f '' Set.Icc a b) ∧
      BddBelow (f '' Set.Icc a b) ∧
      a ∈ P ∧
      b ∈ P ∧
      (∀ x ∈ P, x ∈ Set.Icc a b) ∧
      (∀ x ∈ P', x ∈ Set.Icc a b) ∧
      P ⊆ P' ∧
      P ≠ P' ∧
      (Set.Icc a b).Nonempty ∧
      (∃ t₁ ∈ Set.Icc a b, ∃ t₂ ∈ Set.Icc a b, f t₁ ≠ f t₂) := by
  refine ⟨id, 0, 1, {0, 1}, {0, 1 / 2, 1}, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  · refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hx.1
  · simp
  · simp
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> constructor <;> norm_num
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> constructor <;> norm_num
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp
  · intro h
    have : (1 / 2 : ℝ) ∈ ({0, 1} : Finset ℝ) := h ▸ by simp
    norm_num at this
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.upper_darboux_sum_pair_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms upper_darboux_sum_pair_bridge

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.lower_darboux_sum_pair_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lower_darboux_sum_pair_bridge

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.darboux_sum_monotonicity_under_refinement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms darboux_sum_monotonicity_under_refinement

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.darboux_sum_monotonicity_under_refinement_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms darboux_sum_monotonicity_under_refinement_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1
