-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.GeneralizedMultiPointRolle

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation, Chapter 3 - Mean Value Theorems
# Target: Theorem: Hermite-Lagrange Interpolation Error Formula
# Markdown Proof: [[Proof of the Hermite-Lagrange Interpolation Error Formula]]
# Primary Source: Standard Real Analysis (Module 5, Ch. 3, Hermite-Lagrange Interpolation Error)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3

-- Zone 3: Nodal Polynomial Definition
/-- The nodal polynomial `ω(s) = ∏ i, (s - x i)` associated with nodes `x : Fin m → ℝ`. -/
def nodalPoly {m : ℕ} (x : Fin m → ℝ) (s : ℝ) : ℝ :=
  ∏ i : Fin m, (s - x i)

-- Zone 4: Internal Helper Lemmas
/-- Inserting a point `t` distinct from a strictly increasing tuple `x : Fin m → ℝ` yields a
strictly increasing tuple `y : Fin (m + 1) → ℝ` containing every `x i` and `t`. -/
private lemma exists_strictMono_insert {m : ℕ} (a b t : ℝ) (x : Fin m → ℝ)
    (hx_mono : StrictMono x) (hx_mem : ∀ i, x i ∈ Set.Icc a b)
    (ht_mem : t ∈ Set.Icc a b) (ht_ne : ∀ i, t ≠ x i) :
    ∃ y : Fin (m + 1) → ℝ,
      StrictMono y ∧
      (∀ i, y i ∈ Set.Icc a b) ∧
      (∀ i, y i = t ∨ ∃ j, y i = x j) := by
  induction m with
  | zero =>
    refine ⟨fun _ => t, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i; fin_cases j; simp at hij
    · intro _; exact ht_mem
    · intro _; left; rfl
  | succ m ih =>
    let x' : Fin m → ℝ := fun i => x i.castSucc
    have hx'_mono : StrictMono x' := fun i j hij => hx_mono (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hx'_mem : ∀ i, x' i ∈ Set.Icc a b := fun i => hx_mem i.castSucc
    have ht_ne' : ∀ i, t ≠ x' i := fun i => ht_ne i.castSucc
    by_cases hlt : x (Fin.last m) < t
    · let y : Fin (m + 2) → ℝ := Fin.snoc x t
      refine ⟨y, ?_, ?_, ?_⟩
      · intro i j hij
        refine Fin.lastCases ?_ (fun i' => ?_) i hij
        · intro hij
          exact absurd hij (not_lt.mpr (Fin.le_last j))
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · intro _
            simp only [y, Fin.snoc_castSucc, Fin.snoc_last]
            exact lt_of_le_of_lt (hx_mono.monotone (Fin.le_last i')) hlt
          · intro hij
            simp only [y, Fin.snoc_castSucc]
            exact hx_mono (Fin.castSucc_lt_castSucc_iff.mp hij)
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simpa only [y, Fin.snoc_last] using ht_mem
        · simpa only [y, Fin.snoc_castSucc] using hx_mem i'
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · left; simp [y]
        · right; exact ⟨i', by simp [y]⟩
    · have hlt' : t < x (Fin.last m) := lt_of_le_of_ne (le_of_not_gt hlt) (ht_ne (Fin.last m))
      obtain ⟨y', hy'_mono, hy'_mem, hy'_src⟩ := ih x' hx'_mono hx'_mem ht_ne'
      let y : Fin (m + 2) → ℝ := Fin.snoc y' (x (Fin.last m))
      have hy'_lt : ∀ i : Fin (m + 1), y' i < x (Fin.last m) := by
        intro i
        rcases hy'_src i with h | ⟨j, h⟩
        · rw [h]; exact hlt'
        · rw [h]; exact hx_mono (Fin.castSucc_lt_last j)
      refine ⟨y, ?_, ?_, ?_⟩
      · intro i j hij
        refine Fin.lastCases ?_ (fun i' => ?_) i hij
        · intro hij
          exact absurd hij (not_lt.mpr (Fin.le_last j))
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · intro _
            simp only [y, Fin.snoc_castSucc, Fin.snoc_last]
            exact hy'_lt i'
          · intro hij
            simp only [y, Fin.snoc_castSucc]
            exact hy'_mono (Fin.castSucc_lt_castSucc_iff.mp hij)
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simpa only [y, Fin.snoc_last] using hx_mem (Fin.last m)
        · simpa only [y, Fin.snoc_castSucc] using hy'_mem i'
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · right; exact ⟨Fin.last m, by simp [y]⟩
        · rcases hy'_src i' with h | ⟨j, h⟩
          · left; simpa [y] using h
          · right; exact ⟨j.castSucc, by simpa [y] using h⟩

/-- The nodal polynomial is smooth (`C^∞`) on `ℝ`. -/
private lemma contDiff_nodalPoly {m : ℕ} (x : Fin m → ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (nodalPoly x) := by
  induction m with
  | zero =>
    have h_const : nodalPoly x = fun _ => (1 : ℝ) := by
      ext t; simp [nodalPoly]
    rw [h_const]
    exact contDiff_const
  | succ m ih =>
    have h_split : nodalPoly x =
        fun t => (t - x (Fin.last m)) * nodalPoly (fun i : Fin m => x i.castSucc) t := by
      ext t
      unfold nodalPoly
      rw [Fin.prod_univ_castSucc, mul_comm]
    rw [h_split]
    exact (contDiff_id.sub contDiff_const).mul (ih (fun i => x i.castSucc))

/-- Helper: iterated derivative of `(s - c) * h s`. -/
private lemma iteratedDeriv_linear_mul (c : ℝ) (h : ℝ → ℝ) (k : ℕ)
    (hh : ContDiff ℝ k h) (s : ℝ) :
    iteratedDeriv k (fun t => (t - c) * h t) s =
      (s - c) * iteratedDeriv k h s + (k : ℝ) * iteratedDeriv (k - 1) h s := by
  induction k generalizing s with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have h_eq : iteratedDeriv k (fun t => (t - c) * h t) =
        fun t => (t - c) * iteratedDeriv k h t + (k : ℝ) * iteratedDeriv (k - 1) h t := by
      ext t
      exact ih (hh.of_le (by exact_mod_cast Nat.le_succ k)) t
    rw [h_eq]
    have hdk : DifferentiableAt ℝ (iteratedDeriv k h) s := by
      have hk_lt : (k : WithTop ℕ∞) < ((k + 1 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast Nat.lt_succ_self k
      exact (hh.differentiable_iteratedDeriv k hk_lt) s
    have hdk_prev : DifferentiableAt ℝ (iteratedDeriv (k - 1) h) s := by
      have hk_lt : ((k - 1 : ℕ) : WithTop ℕ∞) < ((k + 1 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast (by omega : k - 1 < k + 1)
      exact (hh.differentiable_iteratedDeriv (k - 1) hk_lt) s
    have hd_lin : HasDerivAt (fun t => t - c) 1 s := (hasDerivAt_id s).sub_const c
    have hd1 : HasDerivAt (fun t => (t - c) * iteratedDeriv k h t)
        (1 * iteratedDeriv k h s + (s - c) * deriv (iteratedDeriv k h) s) s :=
      hd_lin.mul hdk.hasDerivAt
    have hd2 : HasDerivAt (fun t => (k : ℝ) * iteratedDeriv (k - 1) h t)
        ((k : ℝ) * deriv (iteratedDeriv (k - 1) h) s) s :=
      hdk_prev.hasDerivAt.const_mul (k : ℝ)
    have hsum : HasDerivAt
        (fun t => (t - c) * iteratedDeriv k h t + (k : ℝ) * iteratedDeriv (k - 1) h t)
        (1 * iteratedDeriv k h s + (s - c) * deriv (iteratedDeriv k h) s +
          (k : ℝ) * deriv (iteratedDeriv (k - 1) h) s) s :=
      hd1.add hd2
    rw [hsum.deriv]
    rw [← iteratedDeriv_succ]
    cases k with
    | zero =>
      simp [iteratedDeriv_zero]
      ring
    | succ k' =>
      have : deriv (iteratedDeriv k' h) s = iteratedDeriv (k' + 1) h s := by
        rw [iteratedDeriv_succ]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [this]
      ring

/-- For `k > m`, the `k`-th iterated derivative of the degree-`m` nodal polynomial vanishes. -/
private lemma iteratedDeriv_nodalPoly_gt {m : ℕ} (x : Fin m → ℝ) (k : ℕ) (hk : m < k) (s : ℝ) :
    iteratedDeriv k (nodalPoly x) s = 0 := by
  induction m generalizing k s with
  | zero =>
    have h_const : nodalPoly x = fun _ => (1 : ℝ) := by
      ext t; simp [nodalPoly]
    rw [h_const]
    cases k with
    | zero => exact absurd hk (by decide)
    | succ k' => simp [iteratedDeriv_const]
  | succ m ih =>
    have h_split : nodalPoly x = fun t => (t - x (Fin.last m)) * nodalPoly (fun i : Fin m => x i.castSucc) t := by
      ext t
      unfold nodalPoly
      rw [Fin.prod_univ_castSucc, mul_comm]
    rw [h_split]
    rw [iteratedDeriv_linear_mul (x (Fin.last m)) (nodalPoly (fun i : Fin m => x i.castSucc)) k
        (contDiff_nodalPoly _ _) s]
    have h1 : iteratedDeriv k (nodalPoly (fun i : Fin m => x i.castSucc)) s = 0 :=
      ih (fun i => x i.castSucc) k (lt_trans (Nat.lt_succ_self m) hk) s
    have h2 : iteratedDeriv (k - 1) (nodalPoly (fun i : Fin m => x i.castSucc)) s = 0 :=
      ih (fun i => x i.castSucc) (k - 1) (by omega) s
    rw [h1, h2]
    ring

/-- The `m`-th iterated derivative of the degree-`m` nodal polynomial equals `m!`. -/
private lemma iteratedDeriv_nodalPoly_eq {m : ℕ} (x : Fin m → ℝ) (s : ℝ) :
    iteratedDeriv m (nodalPoly x) s = (Nat.factorial m : ℝ) := by
  induction m generalizing s with
  | zero =>
    simp [nodalPoly, iteratedDeriv_zero]
  | succ m ih =>
    have h_split : nodalPoly x = fun t => (t - x (Fin.last m)) * nodalPoly (fun i : Fin m => x i.castSucc) t := by
      ext t
      unfold nodalPoly
      rw [Fin.prod_univ_castSucc, mul_comm]
    rw [h_split]
    rw [iteratedDeriv_linear_mul (x (Fin.last m)) (nodalPoly (fun i : Fin m => x i.castSucc)) (m + 1)
        (contDiff_nodalPoly _ _) s]
    have h1 : iteratedDeriv (m + 1) (nodalPoly (fun i : Fin m => x i.castSucc)) s = 0 :=
      iteratedDeriv_nodalPoly_gt (fun i => x i.castSucc) (m + 1) (Nat.lt_succ_self m) s
    have h2 : iteratedDeriv m (nodalPoly (fun i : Fin m => x i.castSucc)) s = (Nat.factorial m : ℝ) :=
      ih (fun i => x i.castSucc) s
    simp only [Nat.add_sub_cancel, h1, h2, mul_zero, zero_add]
    rw [Nat.factorial_succ]
    push_cast
    ring

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
**Hermite-Lagrange Interpolation Error Formula**: Given strictly increasing nodes
`x 0 < x 1 < ... < x n` in `[a, b]`, an evaluation point `t ∈ [a, b]` distinct from all nodes,
and `C^{n+1}` functions `f, p : ℝ → ℝ` such that `p` agrees with `f` at every node and has
vanishing `(n + 1)`-st derivative (e.g., an interpolating polynomial of degree at most `n`), there
exists `ξ ∈ (a, b)` such that
`f t - p t = (iteratedDeriv (n + 1) f ξ / (n + 1)!) * ∏ i, (t - x i)`.
-/
theorem hermite_lagrange_interpolation_error
    (a b t : ℝ)
    (n : ℕ)
    (x : Fin (n + 1) → ℝ)
    (f p : ℝ → ℝ)
    (hx_mono : StrictMono x)
    (hx_mem : ∀ i : Fin (n + 1), x i ∈ Set.Icc a b)
    (ht_mem : t ∈ Set.Icc a b)
    (ht_ne : ∀ i : Fin (n + 1), t ≠ x i)
    (hf_smooth : ContDiff ℝ (n + 1) f)
    (hp_smooth : ContDiff ℝ (n + 1) p)
    (hp_deg : ∀ s : ℝ, iteratedDeriv (n + 1) p s = 0)
    (h_interp : ∀ i : Fin (n + 1), f (x i) = p (x i)) :
    ∃ ξ ∈ Set.Ioo a b,
      f t - p t =
        (iteratedDeriv (n + 1) f ξ / (Nat.factorial (n + 1) : ℝ)) *
          ∏ i : Fin (n + 1), (t - x i) := by
  have hω_ne : nodalPoly x t ≠ 0 := by
    unfold nodalPoly
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro i _
    exact sub_ne_zero.mpr (ht_ne i)
  let K : ℝ := (f t - p t) / nodalPoly x t
  let g : ℝ → ℝ := fun s => (f s - p s) - K * nodalPoly x s
  have hg_smooth : ContDiff ℝ (n + 1) g :=
    (hf_smooth.sub hp_smooth).sub (contDiff_const.mul (contDiff_nodalPoly x (n + 1)))
  have hg_cont : ∀ k : ℕ, k ≤ n → ContinuousOn (iteratedDeriv k g) (Set.Icc a b) := by
    intro k hk
    have hk_le : (k : WithTop ℕ∞) ≤ (n + 1 : ℕ) := by exact_mod_cast (Nat.le_succ_of_le hk)
    exact (hg_smooth.continuous_iteratedDeriv k hk_le).continuousOn
  have hg_diff : ∀ k : ℕ, k ≤ n → DifferentiableOn ℝ (iteratedDeriv k g) (Set.Ioo a b) := by
    intro k hk
    have hk_lt : (k : WithTop ℕ∞) < (n + 1 : ℕ) := by exact_mod_cast (Nat.lt_succ_of_le hk)
    exact (hg_smooth.differentiable_iteratedDeriv k hk_lt).differentiableOn
  obtain ⟨y, hy_mono, hy_mem, hy_src⟩ :=
    exists_strictMono_insert a b t x hx_mono hx_mem ht_mem ht_ne
  have hg_zero : ∀ i : Fin (n + 2), g (y i) = 0 := by
    intro i
    rcases hy_src i with ht_eq | ⟨j, hj_eq⟩
    · rw [ht_eq]
      simp only [g, K]
      field_simp [hω_ne]
      ring
    · rw [hj_eq]
      have hωj : nodalPoly x (x j) = 0 := by
        unfold nodalPoly
        exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self (x j))
      simp only [g, h_interp j, hωj, sub_self, mul_zero]
  obtain ⟨ξ, hξ_y, hξ_zero⟩ :=
    generalized_multi_point_rolle a b (n + 1) (Nat.succ_pos n) y g hy_mono hy_mem hg_cont hg_diff hg_zero
  have hξ_ab : ξ ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_lt (hy_mem 0).1 hξ_y.1,
     lt_of_lt_of_le hξ_y.2 (hy_mem ⟨n + 1, Nat.lt_succ_self (n + 1)⟩).2⟩
  refine ⟨ξ, hξ_ab, ?_⟩
  have h_sub_deriv : iteratedDeriv (n + 1) (fun s => f s - p s) ξ =
      iteratedDeriv (n + 1) f ξ - iteratedDeriv (n + 1) p ξ :=
    iteratedDeriv_sub (hf_smooth.contDiffAt) (hp_smooth.contDiffAt)
  have h_mul_deriv : iteratedDeriv (n + 1) (fun s => K * nodalPoly x s) ξ =
      K * iteratedDeriv (n + 1) (nodalPoly x) ξ :=
    iteratedDeriv_const_mul K (contDiff_nodalPoly x ((n + 1 : ℕ) : WithTop ℕ∞)).contDiffAt
  have h_g_deriv : iteratedDeriv (n + 1) g ξ =
      iteratedDeriv (n + 1) (fun s => f s - p s) ξ -
        iteratedDeriv (n + 1) (fun s => K * nodalPoly x s) ξ :=
    iteratedDeriv_sub (hf_smooth.sub hp_smooth).contDiffAt
      (contDiff_const.mul (contDiff_nodalPoly x ((n + 1 : ℕ) : WithTop ℕ∞))).contDiffAt
  rw [h_g_deriv, h_sub_deriv, hp_deg ξ, sub_zero, h_mul_deriv,
      iteratedDeriv_nodalPoly_eq x ξ] at hξ_zero
  have hfac_ne : (Nat.factorial (n + 1) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (n + 1)
  have hK_eq : K = iteratedDeriv (n + 1) f ξ / (Nat.factorial (n + 1) : ℝ) := by
    field_simp [hfac_ne]
    linarith
  have hft : f t - p t = K * nodalPoly x t := by
    simp only [K]
    field_simp [hω_ne]
  rw [hft, hK_eq]
  rfl

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `hermite_lagrange_interpolation_error` are jointly satisfiable on
`[0, 1]` with `n = 0`, single node `x = ![0]`, evaluation point `t = 1`, `f(s) = s`, and `p(s) = 0`.
-/
lemma hermite_lagrange_interpolation_error_witness :
    ∃ (a b t : ℝ) (n : ℕ) (x : Fin (n + 1) → ℝ) (f p : ℝ → ℝ),
      StrictMono x ∧
      (∀ i : Fin (n + 1), x i ∈ Set.Icc a b) ∧
      t ∈ Set.Icc a b ∧
      (∀ i : Fin (n + 1), t ≠ x i) ∧
      ContDiff ℝ (n + 1) f ∧
      ContDiff ℝ (n + 1) p ∧
      (∀ s : ℝ, iteratedDeriv (n + 1) p s = 0) ∧
      (∀ i : Fin (n + 1), f (x i) = p (x i)) := by
  refine ⟨0, 1, 1, 0, ![0], id, fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i; fin_cases j; simp at hij
  · intro i; fin_cases i; norm_num
  · norm_num
  · intro i; fin_cases i; norm_num
  · exact contDiff_id
  · exact contDiff_const
  · intro s; simp
  · intro i; fin_cases i; norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.hermite_lagrange_interpolation_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hermite_lagrange_interpolation_error

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.hermite_lagrange_interpolation_error_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hermite_lagrange_interpolation_error_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3
