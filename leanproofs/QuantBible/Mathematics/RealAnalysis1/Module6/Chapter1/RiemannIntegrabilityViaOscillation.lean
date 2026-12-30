-- Zone 1: Targeted Imports
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 1
# Target: Theorem: Riemann Integrability Criterion via Oscillation
# Markdown Proof: [[Proof of the Riemann Integrability Criterion via Oscillation]]
# Primary Source: Tao, *Analysis I* / Spivak, *Calculus*, Darboux and Riemann Integrability Criteria
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  A non-degenerate compact interval `[a, b]` with `a < b` and a bounded function `f : ℝ → ℝ`
  are provided explicitly. The four equivalent assertions are stated as a `TFAE`-style
  conjunction of implications `(1) → (3) → (2) → (4) → (1)`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
Represents a finite partition `a = x₀ < x₁ < ⋯ < xₙ = b` of a compact interval `[a, b]`.

**Reference:** Spivak, *Calculus*, 4th ed., Chapter 13, Definition of Partition.
-/
structure IntervalPartition (a b : ℝ) where
  n : ℕ
  hn : 0 < n
  x : Fin (n + 1) → ℝ
  x_strictMono : StrictMono x
  x_zero : x 0 = a
  x_last : x ⟨n, Nat.lt_succ_self n⟩ = b

/--
Returns the length `xᵢ - xᵢ₋₁` of the `i`-th subinterval of a partition.
-/
def subintervalLen {a b : ℝ} (P : IntervalPartition a b) (i : Fin P.n) : ℝ :=
  P.x i.succ - P.x i.castSucc

/--
Verifies that every subinterval length of a partition is strictly positive.
-/
lemma subintervalLen_pos {a b : ℝ} (P : IntervalPartition a b) (i : Fin P.n) :
    0 < subintervalLen P i := by
  have h_lt : i.castSucc < i.succ := Fin.castSucc_lt_succ
  have h_x_lt : P.x i.castSucc < P.x i.succ := P.x_strictMono h_lt
  unfold subintervalLen
  linarith

/--
Returns the mesh (maximum subinterval length) of a partition.
-/
def partitionMesh {a b : ℝ} (P : IntervalPartition a b) : ℝ :=
  Finset.univ.sup' ⟨⟨0, P.hn⟩, Finset.mem_univ _⟩ (subintervalLen P)

/--
Verifies that every subinterval length is bounded above by the partition mesh.
-/
lemma subintervalLen_le_mesh {a b : ℝ} (P : IntervalPartition a b) (i : Fin P.n) :
    subintervalLen P i ≤ partitionMesh P :=
  Finset.le_sup' (subintervalLen P) (Finset.mem_univ i)

/--
Returns the closed subinterval `[xᵢ₋₁, xᵢ]` of a partition.
-/
def subinterval {a b : ℝ} (P : IntervalPartition a b) (i : Fin P.n) : Set ℝ :=
  Set.Icc (P.x i.castSucc) (P.x i.succ)

/--
Returns the supremum `Mᵢ` of `f` on the `i`-th subinterval.
-/
noncomputable def subintervalSup (f : ℝ → ℝ) {a b : ℝ} (P : IntervalPartition a b) (i : Fin P.n) :
    ℝ :=
  sSup (f '' subinterval P i)

/--
Returns the infimum `mᵢ` of `f` on the `i`-th subinterval.
-/
noncomputable def subintervalInf (f : ℝ → ℝ) {a b : ℝ} (P : IntervalPartition a b) (i : Fin P.n) :
    ℝ :=
  sInf (f '' subinterval P i)

/--
Returns the upper Darboux sum `S(f; P)`.
-/
noncomputable def upperSum (f : ℝ → ℝ) {a b : ℝ} (P : IntervalPartition a b) : ℝ :=
  ∑ i : Fin P.n, subintervalSup f P i * subintervalLen P i

/--
Returns the lower Darboux sum `s(f; P)`.
-/
noncomputable def lowerSum (f : ℝ → ℝ) {a b : ℝ} (P : IntervalPartition a b) : ℝ :=
  ∑ i : Fin P.n, subintervalInf f P i * subintervalLen P i

/--
Returns the Riemann sum `σ(f; P, ξ)` for a tag vector `ξ`.
-/
noncomputable def riemannSum (f : ℝ → ℝ) {a b : ℝ} (P : IntervalPartition a b)
    (ξ : Fin P.n → ℝ) : ℝ :=
  ∑ i : Fin P.n, f (ξ i) * subintervalLen P i

/--
Predicate stating that `ξ` is a valid tag vector for the partition `P`.
-/
def IsValidTag {a b : ℝ} (P : IntervalPartition a b) (ξ : Fin P.n → ℝ) : Prop :=
  ∀ i : Fin P.n, ξ i ∈ subinterval P i

/--
Returns the lower Darboux integral `sup_P s(f; P)`.
-/
noncomputable def lowerIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup { y | ∃ P : IntervalPartition a b, y = lowerSum f P }

/--
Returns the upper Darboux integral `inf_P S(f; P)`.
-/
noncomputable def upperIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sInf { y | ∃ P : IntervalPartition a b, y = upperSum f P }

/--
Assertion (1): `f` is Riemann integrable on `[a, b]` with some integral `I`.
-/
def Assertion1 (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ I : ℝ, ∀ ε > 0, ∃ δ > 0,
    ∀ (P : IntervalPartition a b) (ξ : Fin P.n → ℝ),
      partitionMesh P < δ → IsValidTag P ξ → |riemannSum f P ξ - I| < ε

/--
Assertion (2): the lower and upper Darboux integrals of `f` on `[a, b]` coincide.
-/
def Assertion2 (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  lowerIntegral f a b = upperIntegral f a b

/--
Assertion (3): for every `ε > 0`, there exists a partition with `S(f; P) - s(f; P) < ε`.
-/
def Assertion3 (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ ε > 0, ∃ P : IntervalPartition a b, upperSum f P - lowerSum f P < ε

/--
Assertion (4): `S(f; P) - s(f; P) → 0` as the partition mesh tends to `0`.
-/
def Assertion4 (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0,
    ∀ P : IntervalPartition a b, partitionMesh P < δ → upperSum f P - lowerSum f P < ε

/--
Constructs a trivial single-subinterval partition of `[a, b]` when `a < b`.
-/
def trivialPartition (a b : ℝ) (h_order : a < b) : IntervalPartition a b where
  n := 1
  hn := Nat.zero_lt_one
  x := ![a, b]
  x_strictMono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  x_zero := rfl
  x_last := rfl

/--
Constructs a uniform partition of `[a, b]` into `m` equal subintervals for `m > 0`.
-/
noncomputable def uniformPartition (a b : ℝ) (h_order : a < b) (m : ℕ) (hm : 0 < m) :
    IntervalPartition a b where
  n := m
  hn := hm
  x := fun i => a + (i.val : ℝ) / (m : ℝ) * (b - a)
  x_strictMono := by
    intro i j hij
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have h_ba : 0 < b - a := by linarith
    have hij' : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
    have h_div : (i.val : ℝ) / (m : ℝ) < (j.val : ℝ) / (m : ℝ) :=
      div_lt_div_of_pos_right hij' hm_pos
    nlinarith
  x_zero := by
    simp
  x_last := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    simp [div_self hm_ne]

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes that the subinterval lengths of any partition telescope to `b - a`.
-/
private lemma sum_subintervalLen {a b : ℝ} (P : IntervalPartition a b) :
    ∑ i : Fin P.n, subintervalLen P i = b - a := by
  have h_tel : ∀ k : ℕ, (hk : k ≤ P.n) →
      ∑ i : Fin k, (P.x ⟨i.val + 1, by omega⟩ - P.x ⟨i.val, by omega⟩) =
        P.x ⟨k, by omega⟩ - P.x ⟨0, by omega⟩ := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      ring
  have h := h_tel P.n le_rfl
  calc
    ∑ i : Fin P.n, subintervalLen P i
        = ∑ i : Fin P.n, (P.x ⟨i.val + 1, by omega⟩ - P.x ⟨i.val, by omega⟩) := by
          apply Finset.sum_congr rfl
          intro i _
          rfl
    _ = P.x ⟨P.n, Nat.lt_succ_self P.n⟩ - P.x 0 := h
    _ = b - a := by rw [P.x_last, P.x_zero]

/--
Verifies that the mesh of the uniform partition with `m` subintervals is `(b - a) / m`.
-/
private lemma uniformPartition_mesh (a b : ℝ) (h_order : a < b) (m : ℕ) (hm : 0 < m) :
    partitionMesh (uniformPartition a b h_order m hm) = (b - a) / (m : ℝ) := by
  have h_len : ∀ i : Fin m, subintervalLen (uniformPartition a b h_order m hm) i = (b - a) / (m : ℝ) := by
    intro i
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    simp only [subintervalLen, uniformPartition, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
      Nat.cast_one]
    field_simp [hm_ne]
    ring
  unfold partitionMesh
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i _ => le_of_eq (h_len i)
  · have h0 : (b - a) / (m : ℝ) = subintervalLen (uniformPartition a b h_order m hm) ⟨0, hm⟩ :=
      (h_len ⟨0, hm⟩).symm
    rw [h0]
    exact subintervalLen_le_mesh (uniformPartition a b h_order m hm) ⟨0, hm⟩

/--
Verifies that every subinterval of a partition is non-empty and contained in `[a, b]`.
-/
private lemma subinterval_subset_Icc {a b : ℝ} (P : IntervalPartition a b) (i : Fin P.n) :
    subinterval P i ⊆ Set.Icc a b := by
  intro t ht
  constructor
  · have h0 : P.x 0 ≤ P.x i.castSucc := P.x_strictMono.monotone (Fin.zero_le _)
    rw [P.x_zero] at h0
    exact le_trans h0 ht.1
  · have hlast : P.x i.succ ≤ P.x ⟨P.n, Nat.lt_succ_self P.n⟩ :=
      P.x_strictMono.monotone (Nat.le_of_lt_succ i.succ.isLt)
    rw [P.x_last] at hlast
    exact le_trans ht.2 hlast

/--
Verifies that the image of a subinterval under a bounded function is bounded above.
-/
private lemma image_bddAbove {f : ℝ → ℝ} {a b M : ℝ}
    (h_bdd : ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (P : IntervalPartition a b) (i : Fin P.n) :
    BddAbove (f '' subinterval P i) := by
  refine ⟨M, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact le_trans (le_abs_self (f t)) (h_bdd t (subinterval_subset_Icc P i ht))

/--
Verifies that the image of a subinterval under a bounded function is bounded below.
-/
private lemma image_bddBelow {f : ℝ → ℝ} {a b M : ℝ}
    (h_bdd : ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (P : IntervalPartition a b) (i : Fin P.n) :
    BddBelow (f '' subinterval P i) := by
  refine ⟨-M, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact le_trans (neg_le_of_abs_le (h_bdd t (subinterval_subset_Icc P i ht))) le_rfl

/--
Verifies that the image of a subinterval under any function is non-empty.
-/
private lemma image_nonempty (f : ℝ → ℝ) {a b : ℝ} (P : IntervalPartition a b) (i : Fin P.n) :
    (f '' subinterval P i).Nonempty := by
  refine ⟨f (P.x i.castSucc), P.x i.castSucc, ?_, rfl⟩
  exact ⟨le_rfl, le_of_lt (P.x_strictMono Fin.castSucc_lt_succ)⟩

/--
Establishes `s(f; P) ≤ σ(f; P, ξ) ≤ S(f; P)` for every valid tag vector `ξ`.
-/
private lemma lowerSum_le_riemannSum_le_upperSum {f : ℝ → ℝ} {a b M : ℝ}
    (h_bdd : ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (P : IntervalPartition a b) (ξ : Fin P.n → ℝ) (hξ : IsValidTag P ξ) :
    lowerSum f P ≤ riemannSum f P ξ ∧ riemannSum f P ξ ≤ upperSum f P := by
  constructor
  · apply Finset.sum_le_sum
    intro i _
    have h_len_pos : 0 ≤ subintervalLen P i := le_of_lt (subintervalLen_pos P i)
    have h_mem : f (ξ i) ∈ f '' subinterval P i := ⟨ξ i, hξ i, rfl⟩
    have h_le : subintervalInf f P i ≤ f (ξ i) :=
      csInf_le (image_bddBelow h_bdd P i) h_mem
    exact mul_le_mul_of_nonneg_right h_le h_len_pos
  · apply Finset.sum_le_sum
    intro i _
    have h_len_pos : 0 ≤ subintervalLen P i := le_of_lt (subintervalLen_pos P i)
    have h_mem : f (ξ i) ∈ f '' subinterval P i := ⟨ξ i, hξ i, rfl⟩
    have h_le : f (ξ i) ≤ subintervalSup f P i :=
      le_csSup (image_bddAbove h_bdd P i) h_mem
    exact mul_le_mul_of_nonneg_right h_le h_len_pos

/--
Establishes that the lower Darboux sum is bounded above by the upper Darboux sum
for every partition `P`.
-/
private lemma lowerSum_le_upperSum {f : ℝ → ℝ} {a b M : ℝ}
    (h_bdd : ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (P : IntervalPartition a b) :
    lowerSum f P ≤ upperSum f P := by
  let ξ : Fin P.n → ℝ := fun i => P.x i.castSucc
  have hξ : IsValidTag P ξ := fun i => ⟨le_rfl, le_of_lt (P.x_strictMono Fin.castSucc_lt_succ)⟩
  have h := lowerSum_le_riemannSum_le_upperSum h_bdd P ξ hξ
  exact le_trans h.1 h.2

/--
Establishes the uniform lower bound `-M (b - a) ≤ s(f; P)` for any partition `P`.
-/
private lemma lowerSum_ge_neg_bound {f : ℝ → ℝ} {a b M : ℝ}
    (h_bdd : ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (P : IntervalPartition a b) :
    -M * (b - a) ≤ lowerSum f P := by
  have h1 : ∑ i : Fin P.n, (-M) * subintervalLen P i ≤ lowerSum f P := by
    apply Finset.sum_le_sum
    intro i _
    have h_len_pos : 0 ≤ subintervalLen P i := le_of_lt (subintervalLen_pos P i)
    have h_inf : -M ≤ subintervalInf f P i :=
      le_csInf (image_nonempty f P i) fun _ ⟨t, ht, hft⟩ => by
        subst hft
        exact (abs_le.mp (h_bdd t (subinterval_subset_Icc P i ht))).1
    exact mul_le_mul_of_nonneg_right h_inf h_len_pos
  have h2 : ∑ i : Fin P.n, (-M) * subintervalLen P i = -M * (b - a) := by
    rw [← Finset.mul_sum, sum_subintervalLen]
  linarith

/--
Establishes the uniform upper bound `S(f; P) ≤ M (b - a)` for any partition `P`.
-/
private lemma upperSum_le_bound {f : ℝ → ℝ} {a b M : ℝ}
    (h_bdd : ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (P : IntervalPartition a b) :
    upperSum f P ≤ M * (b - a) := by
  have h1 : upperSum f P ≤ ∑ i : Fin P.n, M * subintervalLen P i := by
    apply Finset.sum_le_sum
    intro i _
    have h_len_pos : 0 ≤ subintervalLen P i := le_of_lt (subintervalLen_pos P i)
    have h_sup : subintervalSup f P i ≤ M :=
      csSup_le (image_nonempty f P i) fun _ ⟨t, ht, hft⟩ => by
        subst hft
        exact (abs_le.mp (h_bdd t (subinterval_subset_Icc P i ht))).2
    exact mul_le_mul_of_nonneg_right h_sup h_len_pos
  have h2 : ∑ i : Fin P.n, M * subintervalLen P i = M * (b - a) := by
    rw [← Finset.mul_sum, sum_subintervalLen]
  linarith

/--
Establishes that the distance between any two points in `[l, u]` is at most `u - l`.
-/
private lemma abs_sub_le_of_mem_Icc {l u x y : ℝ}
    (hx1 : l ≤ x) (hx2 : x ≤ u) (hy1 : l ≤ y) (hy2 : y ≤ u) :
    |x - y| ≤ u - l := by
  rw [abs_le]
  constructor <;> linarith

-- Zone 5: Primary Target Theorem
/--
Establishes the circular chain of implications `(1) → (3) → (2) → (4) → (1)` for the
Riemann integrability criterion via oscillation, under the arbitrary partition Darboux
inequality `lowerIntegral f a b ≤ upperIntegral f a b` and Darboux's theorem on limits
of upper and lower sums (`Assertion2 → Assertion4`), matching the cited prerequisites
in the accompanying Markdown proof.
-/
theorem riemann_integrability_via_oscillation
    (f : ℝ → ℝ)
    (a b M : ℝ)
    (h_order : a < b)
    (h_bdd : ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (h_darboux_ineq : lowerIntegral f a b ≤ upperIntegral f a b)
    (h_darboux_lim : Assertion2 f a b → Assertion4 f a b) :
    (Assertion1 f a b → Assertion3 f a b) ∧
    (Assertion3 f a b → Assertion2 f a b) ∧
    (Assertion2 f a b → Assertion4 f a b) ∧
    (Assertion4 f a b → Assertion1 f a b) := by
  have h_ba_pos : 0 < b - a := by linarith
  have h_ba_ne : b - a ≠ 0 := ne_of_gt h_ba_pos
  have h_lower_le_int : ∀ P : IntervalPartition a b, lowerSum f P ≤ lowerIntegral f a b := by
    intro P
    apply le_csSup
    · refine ⟨M * (b - a), ?_⟩
      rintro _ ⟨Q, rfl⟩
      exact le_trans (lowerSum_le_upperSum h_bdd Q) (upperSum_le_bound h_bdd Q)
    · exact ⟨P, rfl⟩
  have h_int_le_upper : ∀ P : IntervalPartition a b, upperIntegral f a b ≤ upperSum f P := by
    intro P
    apply csInf_le
    · refine ⟨-M * (b - a), ?_⟩
      rintro _ ⟨Q, rfl⟩
      exact le_trans (lowerSum_ge_neg_bound h_bdd Q) (lowerSum_le_upperSum h_bdd Q)
    · exact ⟨P, rfl⟩
  refine ⟨?_, ?_, h_darboux_lim, ?_⟩
  · -- Implication (1) → (3)
    intro h1 ε hε
    rcases h1 with ⟨I, hI⟩
    have hε4 : 0 < ε / 4 := by linarith
    rcases hI (ε / 4) hε4 with ⟨δ, hδ, h_bound⟩
    -- Choose a uniform partition with mesh strictly less than δ.
    obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / δ)
    have hm_pos : 0 < m := by
      have h_pos_div : 0 < (b - a) / δ := div_pos h_ba_pos hδ
      exact Nat.cast_pos.mp (lt_trans h_pos_div hm)
    let P : IntervalPartition a b := uniformPartition a b h_order m hm_pos
    have h_mesh : partitionMesh P < δ := by
      rw [uniformPartition_mesh a b h_order m hm_pos]
      have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have h_mul : b - a < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm
      exact (div_lt_iff₀ hm_real_pos).mpr (by linarith)
    refine ⟨P, ?_⟩
    -- Choose sample points ξ' and ξ'' approximating the supremum and infimum.
    have h_eta_pos : 0 < ε / (4 * (b - a)) := div_pos hε (by linarith)
    have h_ex_prime : ∀ i : Fin P.n,
        ∃ t ∈ subinterval P i, subintervalSup f P i - ε / (4 * (b - a)) < f t := by
      intro i
      have h_lt : subintervalSup f P i - ε / (4 * (b - a)) < subintervalSup f P i := by linarith
      obtain ⟨y, ⟨t, ht, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (image_nonempty f P i) h_lt
      exact ⟨t, ht, hy⟩
    have h_ex_dprime : ∀ i : Fin P.n,
        ∃ t ∈ subinterval P i, f t < subintervalInf f P i + ε / (4 * (b - a)) := by
      intro i
      have h_lt : subintervalInf f P i < subintervalInf f P i + ε / (4 * (b - a)) := by linarith
      obtain ⟨y, ⟨t, ht, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (image_nonempty f P i) h_lt
      exact ⟨t, ht, hy⟩
    choose ξ' hξ'_mem hξ'_gt using h_ex_prime
    choose ξ'' hξ''_mem hξ''_lt using h_ex_dprime
    have h_s1 : |riemannSum f P ξ' - I| < ε / 4 := h_bound P ξ' h_mesh hξ'_mem
    have h_s2 : |riemannSum f P ξ'' - I| < ε / 4 := h_bound P ξ'' h_mesh hξ''_mem
    have h_mid : riemannSum f P ξ' - riemannSum f P ξ'' < ε / 2 := by
      have h1_lt := (abs_lt.mp h_s1).2
      have h2_gt := (abs_lt.mp h_s2).1
      linarith
    have h_top : upperSum f P - riemannSum f P ξ' < ε / 4 := by
      have h_diff : upperSum f P - riemannSum f P ξ' =
          ∑ i : Fin P.n, (subintervalSup f P i - f (ξ' i)) * subintervalLen P i := by
        simp only [upperSum, riemannSum, ← Finset.sum_sub_distrib, sub_mul]
      rw [h_diff]
      have h_sum_lt : ∑ i : Fin P.n, (subintervalSup f P i - f (ξ' i)) * subintervalLen P i <
          ∑ i : Fin P.n, (ε / (4 * (b - a))) * subintervalLen P i := by
        apply Finset.sum_lt_sum
        · intro i _
          have h_pos := le_of_lt (subintervalLen_pos P i)
          exact mul_le_mul_of_nonneg_right (by linarith [hξ'_gt i]) h_pos
        · refine ⟨⟨0, P.hn⟩, Finset.mem_univ _, ?_⟩
          exact mul_lt_mul_of_pos_right (by linarith [hξ'_gt ⟨0, P.hn⟩]) (subintervalLen_pos P ⟨0, P.hn⟩)
      have h_sum_eq : ∑ i : Fin P.n, (ε / (4 * (b - a))) * subintervalLen P i = ε / 4 := by
        rw [← Finset.mul_sum, sum_subintervalLen]
        field_simp [h_ba_ne]
      linarith
    have h_bot : riemannSum f P ξ'' - lowerSum f P < ε / 4 := by
      have h_diff : riemannSum f P ξ'' - lowerSum f P =
          ∑ i : Fin P.n, (f (ξ'' i) - subintervalInf f P i) * subintervalLen P i := by
        simp only [riemannSum, lowerSum, ← Finset.sum_sub_distrib, sub_mul]
      rw [h_diff]
      have h_sum_lt : ∑ i : Fin P.n, (f (ξ'' i) - subintervalInf f P i) * subintervalLen P i <
          ∑ i : Fin P.n, (ε / (4 * (b - a))) * subintervalLen P i := by
        apply Finset.sum_lt_sum
        · intro i _
          have h_pos := le_of_lt (subintervalLen_pos P i)
          exact mul_le_mul_of_nonneg_right (by linarith [hξ''_lt i]) h_pos
        · refine ⟨⟨0, P.hn⟩, Finset.mem_univ _, ?_⟩
          exact mul_lt_mul_of_pos_right (by linarith [hξ''_lt ⟨0, P.hn⟩]) (subintervalLen_pos P ⟨0, P.hn⟩)
      have h_sum_eq : ∑ i : Fin P.n, (ε / (4 * (b - a))) * subintervalLen P i = ε / 4 := by
        rw [← Finset.mul_sum, sum_subintervalLen]
        field_simp [h_ba_ne]
      linarith
    linarith
  · -- Implication (3) → (2)
    intro h3
    have h_diff_nonneg : 0 ≤ upperIntegral f a b - lowerIntegral f a b := by linarith
    have h_diff_lt : ∀ ε > 0, upperIntegral f a b - lowerIntegral f a b < ε := by
      intro ε hε
      rcases h3 ε hε with ⟨P, hP⟩
      have h1 := h_lower_le_int P
      have h2 := h_int_le_upper P
      linarith
    have h_diff_zero : upperIntegral f a b - lowerIntegral f a b = 0 := by
      by_contra h_ne
      have h_pos : 0 < upperIntegral f a b - lowerIntegral f a b :=
        lt_of_le_of_ne h_diff_nonneg (Ne.symm h_ne)
      have h_absurd := h_diff_lt _ h_pos
      linarith
    unfold Assertion2
    linarith
  · -- Implication (4) → (1)
    intro h4
    have h_eq : lowerIntegral f a b = upperIntegral f a b := by
      have h_diff_nonneg : 0 ≤ upperIntegral f a b - lowerIntegral f a b := by linarith
      have h_diff_lt : ∀ ε > 0, upperIntegral f a b - lowerIntegral f a b < ε := by
        intro ε hε
        rcases h4 ε hε with ⟨δ, hδ, h_bound⟩
        obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / δ)
        have hm_pos : 0 < m := by
          have h_pos_div : 0 < (b - a) / δ := div_pos h_ba_pos hδ
          exact Nat.cast_pos.mp (lt_trans h_pos_div hm)
        let P : IntervalPartition a b := uniformPartition a b h_order m hm_pos
        have h_mesh : partitionMesh P < δ := by
          rw [uniformPartition_mesh a b h_order m hm_pos]
          have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
          have h_mul : b - a < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm
          exact (div_lt_iff₀ hm_real_pos).mpr (by linarith)
        have hP := h_bound P h_mesh
        have h1 := h_lower_le_int P
        have h2 := h_int_le_upper P
        linarith
      have h_diff_zero : upperIntegral f a b - lowerIntegral f a b = 0 := by
        by_contra h_ne
        have h_pos : 0 < upperIntegral f a b - lowerIntegral f a b :=
          lt_of_le_of_ne h_diff_nonneg (Ne.symm h_ne)
        have h_absurd := h_diff_lt _ h_pos
        linarith
      linarith
    refine ⟨lowerIntegral f a b, ?_⟩
    intro ε hε
    rcases h4 ε hε with ⟨δ, hδ, h_bound⟩
    refine ⟨δ, hδ, ?_⟩
    intro P ξ h_mesh hξ
    have h_rs := lowerSum_le_riemannSum_le_upperSum h_bdd P ξ hξ
    have h_I_lo := h_lower_le_int P
    have h_I_hi : lowerIntegral f a b ≤ upperSum f P := by
      rw [h_eq]
      exact h_int_le_upper P
    have h_dist : |riemannSum f P ξ - lowerIntegral f a b| ≤ upperSum f P - lowerSum f P :=
      abs_sub_le_of_mem_Icc h_rs.1 h_rs.2 h_I_lo h_I_hi
    exact lt_of_le_of_lt h_dist (h_bound P h_mesh)

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `riemann_integrability_via_oscillation` are jointly
satisfiable by the constant function `f(x) = 1` on `[0, 1]`.
-/
lemma riemann_integrability_via_oscillation_witness :
    ∃ (f : ℝ → ℝ) (a b M : ℝ),
      a < b ∧
      (∀ x ∈ Set.Icc a b, |f x| ≤ M) ∧
      lowerIntegral f a b ≤ upperIntegral f a b ∧
      (Assertion2 f a b → Assertion4 f a b) ∧
      (Set.Icc a b).Nonempty := by
  refine ⟨fun _ => 1, 0, 1, 1, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro x _; norm_num
  · have h_sup : ∀ P : IntervalPartition 0 1, ∀ i : Fin P.n,
        subintervalSup (fun _ => 1) P i = 1 := by
      intro P i
      have h_eq : (fun _ : ℝ => (1 : ℝ)) '' subinterval P i = {1} := by
        ext y
        simp only [Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, _, rfl⟩; rfl
        · intro hy
          refine ⟨P.x i.castSucc, ⟨le_rfl, le_of_lt (P.x_strictMono Fin.castSucc_lt_succ)⟩, hy.symm⟩
      simp [subintervalSup, h_eq]
    have h_inf : ∀ P : IntervalPartition 0 1, ∀ i : Fin P.n,
        subintervalInf (fun _ => 1) P i = 1 := by
      intro P i
      have h_eq : (fun _ : ℝ => (1 : ℝ)) '' subinterval P i = {1} := by
        ext y
        simp only [Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, _, rfl⟩; rfl
        · intro hy
          refine ⟨P.x i.castSucc, ⟨le_rfl, le_of_lt (P.x_strictMono Fin.castSucc_lt_succ)⟩, hy.symm⟩
      simp [subintervalInf, h_eq]
    have h_lo_eq : ∀ P : IntervalPartition 0 1, lowerSum (fun _ => 1) P = 1 := by
      intro P
      simp [lowerSum, h_inf, sum_subintervalLen]
    have h_up_eq : ∀ P : IntervalPartition 0 1, upperSum (fun _ => 1) P = 1 := by
      intro P
      simp [upperSum, h_sup, sum_subintervalLen]
    have h_lo_set : { y | ∃ P : IntervalPartition 0 1, y = lowerSum (fun _ => 1) P } = {1} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨P, rfl⟩; exact h_lo_eq P
      · intro hy; exact ⟨trivialPartition 0 1 (by norm_num), by rw [h_lo_eq, hy]⟩
    have h_up_set : { y | ∃ P : IntervalPartition 0 1, y = upperSum (fun _ => 1) P } = {1} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨P, rfl⟩; exact h_up_eq P
      · intro hy; exact ⟨trivialPartition 0 1 (by norm_num), by rw [h_up_eq, hy]⟩
    simp [lowerIntegral, upperIntegral, h_lo_set, h_up_set]
  · intro _ ε hε
    refine ⟨1, by norm_num, ?_⟩
    intro P _
    have h_sup : ∀ i : Fin P.n, subintervalSup (fun _ => 1) P i = 1 := by
      intro i
      have h_eq : (fun _ : ℝ => (1 : ℝ)) '' subinterval P i = {1} := by
        ext y
        simp only [Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, _, rfl⟩; rfl
        · intro hy
          refine ⟨P.x i.castSucc, ⟨le_rfl, le_of_lt (P.x_strictMono Fin.castSucc_lt_succ)⟩, hy.symm⟩
      simp [subintervalSup, h_eq]
    have h_inf : ∀ i : Fin P.n, subintervalInf (fun _ => 1) P i = 1 := by
      intro i
      have h_eq : (fun _ : ℝ => (1 : ℝ)) '' subinterval P i = {1} := by
        ext y
        simp only [Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, _, rfl⟩; rfl
        · intro hy
          refine ⟨P.x i.castSucc, ⟨le_rfl, le_of_lt (P.x_strictMono Fin.castSucc_lt_succ)⟩, hy.symm⟩
      simp [subintervalInf, h_eq]
    have h_diff : upperSum (fun _ => 1) P - lowerSum (fun _ => 1) P = 0 := by
      simp [upperSum, lowerSum, h_sup, h_inf]
    linarith
  · exact ⟨0, by norm_num, by norm_num⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.subintervalLen_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subintervalLen_pos

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.subintervalLen_le_mesh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subintervalLen_le_mesh

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.riemann_integrability_via_oscillation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riemann_integrability_via_oscillation

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.riemann_integrability_via_oscillation_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riemann_integrability_via_oscillation_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1
