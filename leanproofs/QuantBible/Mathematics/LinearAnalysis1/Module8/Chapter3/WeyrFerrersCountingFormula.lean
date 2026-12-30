import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 8 - Operators on Complex Vector Spaces / Chapter 3
# Target: Theorem: Weyr-Ferrers Counting Formula for Jordan Block Sizes
# Markdown Proof: [[Proof of Weyr-Ferrers Counting Formula for Jordan Block Sizes]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 8 (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  A Jordan basis `B` partitioned into consecutive blocks `C_1, ..., C_p` with
  `U_i = span(C_i)` and `V = ⨁_i U_i` is represented directly as a finite family
  of subspaces `U : Fin p → Submodule ℂ V` satisfying `DirectSum.IsInternal U`,
  together with bases `C i : Module.Basis (Fin (s i)) ℂ (U i)` on which `T` acts
  as the Jordan block `J_{s i}(α i)`. Integer casts (`ℤ`) are used in the difference
  formulas to avoid truncated natural-number subtraction.
  Additional Lean-only technical typeclasses: `[DecidableEq ℂ]` (for filtering
  blocks with eigenvalue `α i = λ`), `[AddCommGroup V]`, `[Module ℂ V]`,
  `[FiniteDimensional ℂ V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
Counts the number of Jordan blocks with eigenvalue `λ` and size at least `k`
in a Jordan block decomposition indexed by `Fin p` with eigenvalues `α` and
block sizes `s`.

**Reference:** Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 8,
ISBN `978-3-031-41025-3`.
-/
noncomputable def cumulativeBlockCount {p : ℕ}
    (α : Fin p → ℂ) (s : Fin p → ℕ) (lam : ℂ) (k : ℕ) : ℕ :=
  letI := Classical.propDecidable
  (Finset.univ.filter (fun i : Fin p => α i = lam ∧ k ≤ s i)).card

/--
Counts the number of Jordan blocks with eigenvalue `λ` and exact size `k`
in a Jordan block decomposition indexed by `Fin p` with eigenvalues `α` and
block sizes `s`.

**Reference:** Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 8,
ISBN `978-3-031-41025-3`.
-/
noncomputable def exactBlockCount {p : ℕ}
    (α : Fin p → ℂ) (s : Fin p → ℕ) (lam : ℂ) (k : ℕ) : ℕ :=
  letI := Classical.propDecidable
  (Finset.univ.filter (fun i : Fin p => α i = lam ∧ s i = k)).card

/--
Verifies that `cumulativeBlockCount` vanishes when there are zero Jordan blocks.
-/
lemma cumulativeBlockCount_zero_blocks (α : Fin 0 → ℂ) (s : Fin 0 → ℕ) (lam : ℂ) (k : ℕ) :
    cumulativeBlockCount α s lam k = 0 := by
  simp [cumulativeBlockCount]

/--
Verifies that `exactBlockCount` vanishes when there are zero Jordan blocks.
-/
lemma exactBlockCount_zero_blocks (α : Fin 0 → ℂ) (s : Fin 0 → ℕ) (lam : ℂ) (k : ℕ) :
    exactBlockCount α s lam k = 0 := by
  simp [exactBlockCount]

-- Zone 4: Private Algebraic Helper Lemmas
/--
For any `k ≥ 1` and `s ≥ 0`, the first forward difference `min k s - min (k - 1) s`
equals `1` if `k ≤ s` and `0` otherwise.
-/
private lemma min_first_diff (k s : ℕ) (_hk : 1 ≤ k) :
    (min k s : ℤ) - (min (k - 1) s : ℤ) = if k ≤ s then 1 else 0 := by
  split_ifs with h <;> omega

/--
For any Jordan block `(α, s)` where `U` is a subspace with basis `b : Fin s → U`,
if `A : U →ₗ[ℂ] U` acts as `J_s(α - lam)` with `α ≠ lam`, then `A` is injective.
-/
private lemma jordan_block_ne_injective
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    (s : ℕ) (b : Module.Basis (Fin s) ℂ U)
    (δ : ℂ) (hδ : δ ≠ 0)
    (A : U →ₗ[ℂ] U)
    (hA0 : ∀ r : Fin s, r.val = 0 → A (b r) = δ • b r)
    (hAs : ∀ r : Fin s, ∀ hr : 0 < r.val,
      A (b r) = b ⟨r.val - 1, by omega⟩ + δ • b r) :
    Function.Injective A := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  suffices hcoeff : ∀ r : Fin s, b.repr u r = 0 by
    apply b.repr.injective
    ext r
    simp [hcoeff r]
  have hcoord : ∀ j : ℕ, (hj : j < s) → b.repr u ⟨s - 1 - j, by omega⟩ = 0 := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h_top_eq : (b.repr (A u)) ⟨s - 1, by omega⟩ = δ * b.repr u ⟨s - 1, by omega⟩ := by
        have h_sum : u = ∑ r : Fin s, b.repr u r • b r := (b.sum_repr u).symm
        conv_lhs => rw [h_sum, map_sum, map_sum]
        rw [show ∀ (g : Fin s → (Fin s →₀ ℂ)) (a : Fin s),
            (∑ r : Fin s, g r) a = ∑ r : Fin s, g r a from
          fun g a => map_sum (Finsupp.applyAddHom a) g Finset.univ]
        have hterm : ∀ r : Fin s,
            (b.repr (A (b.repr u r • b r))) ⟨s - 1, by omega⟩ =
              if r.val = s - 1 then δ * b.repr u r else 0 := by
          intro r
          rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
          by_cases hr0 : r.val = 0
          · rw [hA0 r hr0, map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_apply]
            by_cases h1 : r = ⟨s - 1, by omega⟩
            · have hv : r.val = s - 1 := congrArg Fin.val h1
              rw [if_pos h1, if_pos hv]; simp [smul_eq_mul, mul_comm]
            · have hv : r.val ≠ s - 1 := fun h => h1 (Fin.ext h)
              rw [if_neg h1, if_neg hv]; simp
          · have hrpos : 0 < r.val := Nat.pos_of_ne_zero hr0
            rw [hAs r hrpos, map_add, Finsupp.add_apply, map_smul, Finsupp.smul_apply,
              b.repr_self, b.repr_self, Finsupp.single_apply, Finsupp.single_apply]
            have hne_prev : (⟨r.val - 1, by omega⟩ : Fin s) ≠ ⟨s - 1, by omega⟩ := by
              intro heq
              have := congrArg Fin.val heq
              dsimp at this
              omega
            rw [if_neg hne_prev]
            by_cases h1 : r = ⟨s - 1, by omega⟩
            · have hv : r.val = s - 1 := congrArg Fin.val h1
              rw [if_pos h1, if_pos hv]; simp [smul_eq_mul, mul_comm]
            · have hv : r.val ≠ s - 1 := fun h => h1 (Fin.ext h)
              rw [if_neg h1, if_neg hv]; simp
        simp_rw [hterm]
        rw [Finset.sum_eq_single (⟨s - 1, by omega⟩ : Fin s)]
        · simp
        · intro r _ hr
          have : r.val ≠ s - 1 := fun h => hr (Fin.ext h)
          simp [this]
        · simp
      rw [hu, map_zero, Finsupp.zero_apply] at h_top_eq
      have : δ * b.repr u ⟨s - 1, by omega⟩ = 0 := h_top_eq.symm
      exact (mul_eq_zero.mp this).resolve_left hδ
    | succ j ih =>
      intro hj
      have hj' : j < s := by omega
      have h_prev_zero : b.repr u ⟨s - 1 - j, by omega⟩ = 0 := ih hj'
      let idx : Fin s := ⟨s - 1 - (j + 1), by omega⟩
      have h_idx_eq : (b.repr (A u)) idx =
          b.repr u ⟨s - 1 - j, by omega⟩ + δ * b.repr u idx := by
        have h_sum : u = ∑ r : Fin s, b.repr u r • b r := (b.sum_repr u).symm
        conv_lhs => rw [h_sum, map_sum, map_sum]
        rw [show ∀ (g : Fin s → (Fin s →₀ ℂ)) (a : Fin s),
            (∑ r : Fin s, g r) a = ∑ r : Fin s, g r a from
          fun g a => map_sum (Finsupp.applyAddHom a) g Finset.univ]
        have hterm : ∀ r : Fin s,
            (b.repr (A (b.repr u r • b r))) idx =
              (if r.val = idx.val + 1 then b.repr u r else 0) +
              (if r.val = idx.val then δ * b.repr u r else 0) := by
          intro r
          rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
          by_cases hr0 : r.val = 0
          · rw [hA0 r hr0, map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_apply]
            have h1 : ¬ (r.val = idx.val + 1) := by omega
            rw [if_neg h1, zero_add]
            by_cases h2 : r = idx
            · subst h2; simp [mul_comm]
            · rw [if_neg h2, if_neg (fun h => h2 (Fin.ext h))]
              simp
          · have hrpos : 0 < r.val := Nat.pos_of_ne_zero hr0
            rw [hAs r hrpos, map_add, Finsupp.add_apply, map_smul, Finsupp.smul_apply,
              b.repr_self, b.repr_self, Finsupp.single_apply, Finsupp.single_apply]
            have h_eq1 : ((⟨r.val - 1, by omega⟩ : Fin s) = idx) ↔ (r.val = idx.val + 1) := by
              constructor
              · intro h; have := congrArg Fin.val h; dsimp at this; omega
              · intro h; apply Fin.ext; dsimp; omega
            have h_eq2 : (r = idx) ↔ (r.val = idx.val) := Fin.ext_iff
            rw [mul_add]
            congr 1
            · by_cases h1 : (⟨r.val - 1, by omega⟩ : Fin s) = idx
              · rw [if_pos h1, if_pos (h_eq1.mp h1), mul_one]
              · rw [if_neg h1, if_neg (fun h => h1 (h_eq1.mpr h)), mul_zero]
            · by_cases h1 : r = idx
              · rw [if_pos h1, if_pos (h_eq2.mp h1)]; simp [smul_eq_mul, mul_comm]
              · rw [if_neg h1, if_neg (fun h => h1 (h_eq2.mpr h))]; simp
        simp_rw [hterm]
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single (⟨s - 1 - j, by omega⟩ : Fin s)]
          · have : (s - 1 - j : ℕ) = idx.val + 1 := by simp [idx]; omega
            simp [this]
          · intro r _ hr
            have : r.val ≠ idx.val + 1 := by
              intro h; apply hr; ext; simp [idx] at h ⊢; omega
            simp [this]
          · simp
        · rw [Finset.sum_eq_single idx]
          · simp
          · intro r _ hr
            have : r.val ≠ idx.val := fun h => hr (Fin.ext h)
            simp [this]
          · simp
      rw [hu, map_zero, Finsupp.zero_apply, h_prev_zero, zero_add] at h_idx_eq
      exact (mul_eq_zero.mp h_idx_eq.symm).resolve_left hδ
  intro r
  have h := hcoord (s - 1 - r.val) (by omega)
  have heq : (⟨s - 1 - (s - 1 - r.val), by omega⟩ : Fin s) = r := by
    apply Fin.ext; dsimp; omega
  rwa [heq] at h

/--
For a nilpotent Jordan block `N : U →ₗ[ℂ] U` with basis `b : Fin s → U`,
`N^j (b r) = b (r - j)` when `j ≤ r.val`, and `0` when `r.val < j`.
-/
private lemma nilpotent_block_pow_basis
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    (s : ℕ) (b : Module.Basis (Fin s) ℂ U)
    (N : U →ₗ[ℂ] U)
    (hN0 : ∀ r : Fin s, r.val = 0 → N (b r) = 0)
    (hNs : ∀ r : Fin s, ∀ hr : 0 < r.val,
      N (b r) = b ⟨r.val - 1, by omega⟩) :
    ∀ (j : ℕ) (r : Fin s),
      (N ^ j) (b r) = if h : j ≤ r.val then b ⟨r.val - j, by omega⟩ else 0 := by
  intro j
  induction j with
  | zero =>
    intro r
    simp
  | succ j ih =>
    intro r
    rw [pow_succ', mul_apply_eq_comp, ih r]
    by_cases hj : j ≤ r.val
    · simp only [hj, dif_pos]
      by_cases hlt : j + 1 ≤ r.val
      · simp only [hlt, dite_eq_left]
        have hpos : 0 < r.val - j := by omega
        rw [hNs ⟨r.val - j, by omega⟩ hpos]
        rfl
      · simp only [hlt, dite_eq_right]
        have hzero : r.val - j = 0 := by omega
        exact hN0 ⟨r.val - j, by omega⟩ hzero
    · simp only [hj, dite_eq_right, map_zero]
      have hnot : ¬ (j + 1 ≤ r.val) := by omega
      simp [hnot]

/--
For a nilpotent Jordan block `N : U →ₗ[ℂ] U` of size `s`,
`finrank ℂ (ker (N^k)) = min k s`.
-/
private lemma finrank_ker_nilpotent_block_pow
    {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (s : ℕ) (b : Module.Basis (Fin s) ℂ U)
    (N : U →ₗ[ℂ] U)
    (hN0 : ∀ r : Fin s, r.val = 0 → N (b r) = 0)
    (hNs : ∀ r : Fin s, ∀ hr : 0 < r.val,
      N (b r) = b ⟨r.val - 1, by omega⟩)
    (k : ℕ) :
    Module.finrank ℂ (LinearMap.ker (N ^ k)) = min k s := by
  have hpow := nilpotent_block_pow_basis s b N hN0 hNs k
  -- Characterize membership in `ker (N^k)` via basis coordinates:
  -- `u ∈ ker (N^k) ↔ ∀ r : Fin s, k ≤ r.val → b.repr u r = 0`.
  have hmem : ∀ u : U, u ∈ LinearMap.ker (N ^ k) ↔
      ∀ r : Fin s, k ≤ r.val → b.repr u r = 0 := by
    intro u
    rw [LinearMap.mem_ker]
    constructor
    · intro hu r hr
      have hcoord : (b.repr ((N ^ k) u)) ⟨r.val - k, by omega⟩ = b.repr u r := by
        have h_sum : u = ∑ t : Fin s, b.repr u t • b t := (b.sum_repr u).symm
        conv_lhs => rw [h_sum, map_sum, map_sum]
        rw [show ∀ (g : Fin s → (Fin s →₀ ℂ)) (a : Fin s),
            (∑ r : Fin s, g r) a = ∑ r : Fin s, g r a from
          fun g a => map_sum (Finsupp.applyAddHom a) g Finset.univ]
        rw [Finset.sum_eq_single r]
        · rw [map_smul, hpow r, dif_pos hr, map_smul, Finsupp.smul_apply,
            b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
        · intro t _ htr
          rw [map_smul, hpow t]
          split_ifs with ht
          · rw [map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_apply]
            have hne : (⟨t.val - k, by omega⟩ : Fin s) ≠ ⟨r.val - k, by omega⟩ := by
              intro heq; apply htr; ext
              have := congrArg Fin.val heq; dsimp at this; omega
            simp [hne]
          · simp
        · simp
      rw [hu, map_zero, Finsupp.zero_apply] at hcoord
      exact hcoord.symm
    · intro hcoeff
      have h_sum : u = ∑ t : Fin s, b.repr u t • b t := (b.sum_repr u).symm
      rw [h_sum, map_sum]
      apply Finset.sum_eq_zero
      intro t _
      rw [map_smul, hpow t]
      split_ifs with ht
      · rw [hcoeff t ht, zero_smul]
      · simp
  -- Identify `ker (N^k)` with the span of `{b r | r.val < k}`.
  have hker_eq : LinearMap.ker (N ^ k) =
      Submodule.span ℂ (Set.range (fun i : Fin (min k s) => b ⟨i.val, by omega⟩)) := by
    ext u
    rw [hmem]
    constructor
    · intro hcoeff
      have h_sum : u = ∑ t : Fin s, b.repr u t • b t := (b.sum_repr u).symm
      rw [h_sum]
      apply Submodule.sum_mem
      intro t _
      by_cases ht : t.val < k
      · apply Submodule.smul_mem
        apply Submodule.subset_span
        refine ⟨⟨t.val, by omega⟩, ?_⟩
        simp
      · rw [hcoeff t (by omega), zero_smul]
        exact Submodule.zero_mem _
    · intro hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨i, rfl⟩ r hr
        rw [b.repr_self, Finsupp.single_apply]
        have hne : (⟨i.val, by omega⟩ : Fin s) ≠ r := by
          intro heq
          have := congrArg Fin.val heq
          dsimp at this
          omega
        simp [hne]
      · intro r _; simp
      · intro x y _ _ hx hy r hr
        simp [hx r hr, hy r hr]
      · intro c x _ hx r hr
        simp [hx r hr]
  rw [hker_eq]
  have hli : LinearIndependent ℂ (fun i : Fin (min k s) => b ⟨i.val, by omega⟩) := by
    apply b.linearIndependent.comp
    intro i j hij
    ext
    have := congrArg Fin.val hij
    simpa using this
  rw [finrank_span_eq_card hli, Fintype.card_fin]

/--
If `U` is a `T`-invariant subspace and `S = T - lam • id`, then `U` is `S^k`-invariant
and `S^k u = (S|_U)^k u` for every `u : U` and `k : ℕ`.
-/
private lemma restrict_pow_apply
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (U : Submodule ℂ V) (S : V →ₗ[ℂ] V)
    (hS : ∀ u ∈ U, S u ∈ U)
    (k : ℕ) (u : U) :
    ((S ^ k) (u : V)) = ((S.restrict hS ^ k) u : V) := by
  induction k with
  | zero =>
    rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
    rfl

-- Zone 5: Primary Target Theorem
/--
Establishes the Weyr-Ferrers counting formula for Jordan block sizes:
1. The nullity of `(T - lam • I)^k` equals `∑_{α_i = lam} min(k, s_i)`.
2. For every `k ≥ 1`, the cumulative block count `c_k(lam, T)` equals both
   `dim ker (T - lam • I)^k - dim ker (T - lam • I)^(k - 1)` and
   `rank (T - lam • I)^(k - 1) - rank (T - lam • I)^k`.
3. For every `k ≥ 1`, the exact block count `b_k(lam, T)` equals both
   `2 dim ker (T - lam • I)^k - dim ker (T - lam • I)^(k - 1) - dim ker (T - lam • I)^(k + 1)`
   and
   `rank (T - lam • I)^(k - 1) - 2 rank (T - lam • I)^k + rank (T - lam • I)^(k + 1)`.
4. Both `c_k(lam, T)` and `b_k(lam, T)` are independent of the choice of Jordan basis.
-/
theorem weyr_ferrers_counting_formula
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V)
    (p : ℕ)
    (U : Fin p → Submodule ℂ V)
    (h_internal : DirectSum.IsInternal U)
    (α : Fin p → ℂ)
    (s : Fin p → ℕ)
    (C : ∀ i : Fin p, Module.Basis (Fin (s i)) ℂ (U i))
    (h_jordan_0 : ∀ (i : Fin p) (r : Fin (s i)), r.val = 0 →
      T (C i r : V) = α i • (C i r : V))
    (h_jordan_s : ∀ (i : Fin p) (r : Fin (s i)) (hr : 0 < r.val),
      T (C i r : V) = (C i ⟨r.val - 1, by omega⟩ : V) + α i • (C i r : V))
    (lam : ℂ) :
    let S : V →ₗ[ℂ] V := T - lam • LinearMap.id
    letI := Classical.propDecidable
    (∀ k : ℕ,
      Module.finrank ℂ (LinearMap.ker (S ^ k)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin p => α i = lam), min k (s i)) ∧
    (∀ k : ℕ, 1 ≤ k →
      (cumulativeBlockCount α s lam k : ℤ) =
        (Module.finrank ℂ (LinearMap.ker (S ^ k)) : ℤ) -
          (Module.finrank ℂ (LinearMap.ker (S ^ (k - 1))) : ℤ) ∧
      (cumulativeBlockCount α s lam k : ℤ) =
        (Module.finrank ℂ (LinearMap.range (S ^ (k - 1))) : ℤ) -
          (Module.finrank ℂ (LinearMap.range (S ^ k)) : ℤ)) ∧
    (∀ k : ℕ, 1 ≤ k →
      (exactBlockCount α s lam k : ℤ) =
        2 * (Module.finrank ℂ (LinearMap.ker (S ^ k)) : ℤ) -
          (Module.finrank ℂ (LinearMap.ker (S ^ (k - 1))) : ℤ) -
          (Module.finrank ℂ (LinearMap.ker (S ^ (k + 1))) : ℤ) ∧
      (exactBlockCount α s lam k : ℤ) =
        (Module.finrank ℂ (LinearMap.range (S ^ (k - 1))) : ℤ) -
          2 * (Module.finrank ℂ (LinearMap.range (S ^ k)) : ℤ) +
          (Module.finrank ℂ (LinearMap.range (S ^ (k + 1))) : ℤ)) := by
  classical
  intro S
  -- Milestone 1: Show each `U i` is `S`-invariant.
  have hS_inv : ∀ (i : Fin p), ∀ u ∈ U i, S u ∈ U i := by
    intro i u hu
    have hT_inv : ∀ v ∈ U i, T v ∈ U i := by
      intro v hv
      have h_eq : (⟨v, hv⟩ : U i) = ∑ r : Fin (s i), (C i).repr ⟨v, hv⟩ r • C i r :=
        ((C i).sum_repr ⟨v, hv⟩).symm
      have hv_eq : v = ∑ r : Fin (s i), (C i).repr ⟨v, hv⟩ r • (C i r : V) := by
        calc v = (⟨v, hv⟩ : U i).val := rfl
          _ = (∑ r : Fin (s i), (C i).repr ⟨v, hv⟩ r • C i r).val := congrArg Subtype.val h_eq
          _ = ∑ r : Fin (s i), (C i).repr ⟨v, hv⟩ r • (C i r : V) := by
            rw [Submodule.coe_sum]; rfl
      rw [hv_eq, map_sum]
      apply Submodule.sum_mem
      intro r _
      rw [map_smul]
      apply Submodule.smul_mem
      by_cases hr0 : r.val = 0
      · rw [h_jordan_0 i r hr0]
        exact Submodule.smul_mem _ _ (C i r).property
      · rw [h_jordan_s i r (Nat.pos_of_ne_zero hr0)]
        exact Submodule.add_mem _ (C i ⟨r.val - 1, by omega⟩).property
          (Submodule.smul_mem _ _ (C i r).property)
    change T u - lam • u ∈ U i
    exact Submodule.sub_mem _ (hT_inv u hu) (Submodule.smul_mem _ _ hu)
  -- Milestone 2: Evaluate `finrank (ker ((S|_{U i})^k))` for each block `i`.
  have h_block_finrank : ∀ (i : Fin p) (k : ℕ),
      Module.finrank ℂ (LinearMap.ker ((S.restrict (hS_inv i)) ^ k)) =
        if α i = lam then min k (s i) else 0 := by
    intro i k
    let Si : U i →ₗ[ℂ] U i := S.restrict (hS_inv i)
    have hSi0 : ∀ r : Fin (s i), r.val = 0 → Si (C i r) = (α i - lam) • C i r := by
      intro r hr0
      apply Subtype.ext
      change T (C i r : V) - lam • (C i r : V) = (α i - lam) • (C i r : V)
      rw [h_jordan_0 i r hr0, sub_smul]
    have hSis : ∀ r : Fin (s i), ∀ hr : 0 < r.val,
        Si (C i r) = C i ⟨r.val - 1, by omega⟩ + (α i - lam) • C i r := by
      intro r hr
      apply Subtype.ext
      change T (C i r : V) - lam • (C i r : V) =
        (C i ⟨r.val - 1, by omega⟩ : V) + (α i - lam) • (C i r : V)
      rw [h_jordan_s i r hr, sub_smul]
      abel
    by_cases hlam : α i = lam
    · simp only [hlam, ite_true]
      have hN0 : ∀ r : Fin (s i), r.val = 0 → Si (C i r) = 0 := by
        intro r hr0; rw [hSi0 r hr0, hlam, sub_self, zero_smul]
      have hNs : ∀ r : Fin (s i), ∀ hr : 0 < r.val,
          Si (C i r) = C i ⟨r.val - 1, by omega⟩ := by
        intro r hr; rw [hSis r hr, hlam, sub_self, zero_smul, add_zero]
      exact finrank_ker_nilpotent_block_pow (s i) (C i) Si hN0 hNs k
    · simp only [hlam, ite_false]
      have hδ : α i - lam ≠ 0 := sub_ne_zero.mpr hlam
      have hinj : Function.Injective Si :=
        jordan_block_ne_injective (s i) (C i) (α i - lam) hδ Si hSi0 hSis
      have hpow_inj : Function.Injective (Si ^ k) := by
        induction k with
        | zero => exact Function.injective_id
        | succ m ihm =>
          rw [pow_succ']
          exact hinj.comp ihm
      rw [LinearMap.ker_eq_bot.mpr hpow_inj, finrank_bot]
  -- Milestone 3: Decompose `ker (S^k)` as a direct sum via `h_internal`.
  have h_nullity_sum : ∀ k : ℕ,
      Module.finrank ℂ (LinearMap.ker (S ^ k)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin p => α i = lam), min k (s i) := by
    intro k
    let eV : (∀ i : Fin p, U i) ≃ₗ[ℂ] V :=
      (DirectSum.linearEquivFunOnFintype ℂ (Fin p) (fun i => U i)).symm.trans
        (LinearEquiv.ofBijective (DirectSum.coeLinearMap U) h_internal)
    let f : (∀ i : Fin p, U i) →ₗ[ℂ] (∀ i : Fin p, U i) :=
      LinearMap.pi (fun i => ((S.restrict (hS_inv i)) ^ k).comp (LinearMap.proj i))
    have hcomm : ∀ x : (∀ i : Fin p, U i), (S ^ k) (eV x) = eV (f x) := by
      intro x
      have heV : ∀ y : (∀ i : Fin p, U i), eV y = ∑ i : Fin p, (y i : V) := by
        intro y
        change DirectSum.coeLinearMap U
          ((DirectSum.linearEquivFunOnFintype ℂ (Fin p) (fun i => U i)).symm y) = _
        rw [DirectSum.coeLinearMap_eq_dfinsuppSum,
          DFinsupp.sum_eq_sum_fintype (hf := fun _ => rfl)]
        rfl
      rw [heV x, heV (f x), map_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact restrict_pow_apply (U i) S (hS_inv i) k (x i)
    let eKer : LinearMap.ker f ≃ₗ[ℂ] LinearMap.ker (S ^ k) :=
      { toFun := fun x => ⟨eV x.val, by
          rw [LinearMap.mem_ker, hcomm x.val, LinearMap.mem_ker.mp x.property, map_zero]⟩
        invFun := fun y => ⟨eV.symm y.val, by
          rw [LinearMap.mem_ker]
          apply eV.injective
          rw [← hcomm (eV.symm y.val), eV.apply_symm_apply, LinearMap.mem_ker.mp y.property, map_zero]⟩
        left_inv := fun x => Subtype.ext (eV.symm_apply_apply x.val)
        right_inv := fun y => Subtype.ext (eV.apply_symm_apply y.val)
        map_add' := fun x y => Subtype.ext (map_add eV x.val y.val)
        map_smul' := fun c x => Subtype.ext (map_smul eV c x.val) }
    let ePiKer : (∀ i : Fin p, LinearMap.ker ((S.restrict (hS_inv i)) ^ k)) ≃ₗ[ℂ] LinearMap.ker f :=
      { toFun := fun x => ⟨fun i => (x i).val, by
          rw [LinearMap.mem_ker]
          funext i
          exact LinearMap.mem_ker.mp (x i).property⟩
        invFun := fun y i => ⟨y.val i, by
          rw [LinearMap.mem_ker]
          exact congrFun (LinearMap.mem_ker.mp y.property) i⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    calc
      Module.finrank ℂ (LinearMap.ker (S ^ k))
          = Module.finrank ℂ (∀ i : Fin p, LinearMap.ker ((S.restrict (hS_inv i)) ^ k)) :=
            (ePiKer.trans eKer).symm.finrank_eq
      _ = ∑ i : Fin p, Module.finrank ℂ (LinearMap.ker ((S.restrict (hS_inv i)) ^ k)) :=
            Module.finrank_pi_fintype ℂ
      _ = ∑ i : Fin p, (if α i = lam then min k (s i) else 0) := by
            apply Finset.sum_congr rfl
            intro i _
            exact h_block_finrank i k
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin p => α i = lam), min k (s i) := by
            rw [Finset.sum_filter]
  -- Milestone 4: Derive Part 1 (cumulative block counts, nullity and rank forms).
  have h_cum : ∀ k : ℕ, 1 ≤ k →
      (cumulativeBlockCount α s lam k : ℤ) =
        (Module.finrank ℂ (LinearMap.ker (S ^ k)) : ℤ) -
          (Module.finrank ℂ (LinearMap.ker (S ^ (k - 1))) : ℤ) ∧
      (cumulativeBlockCount α s lam k : ℤ) =
        (Module.finrank ℂ (LinearMap.range (S ^ (k - 1))) : ℤ) -
          (Module.finrank ℂ (LinearMap.range (S ^ k)) : ℤ) := by
    intro k hk
    have h_null_diff : (cumulativeBlockCount α s lam k : ℤ) =
        (Module.finrank ℂ (LinearMap.ker (S ^ k)) : ℤ) -
          (Module.finrank ℂ (LinearMap.ker (S ^ (k - 1))) : ℤ) := by
      have h_sum_eq :
          ∑ i ∈ Finset.univ.filter (fun i : Fin p => α i = lam),
              ((min (k : ℤ) (s i : ℤ)) - (min ((k - 1 : ℕ) : ℤ) (s i : ℤ))) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin p => α i = lam),
              (if k ≤ s i then (1 : ℤ) else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        have := min_first_diff k (s i) hk
        split_ifs with h <;> omega
      rw [h_nullity_sum k, h_nullity_sum (k - 1)]
      push_cast
      rw [← Finset.sum_sub_distrib]
      have h_cast :
          ∑ i ∈ Finset.univ.filter (fun i : Fin p => α i = lam),
              (min (k : ℤ) (s i : ℤ) - min ((k - 1 : ℕ) : ℤ) (s i : ℤ)) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin p => α i = lam),
              (if k ≤ s i then (1 : ℤ) else 0) := h_sum_eq
      rw [h_cast, Finset.sum_boole]
      unfold cumulativeBlockCount
      have hfilt : (Finset.univ.filter (fun i : Fin p => α i = lam)).filter
            (fun i : Fin p => k ≤ s i) =
          Finset.univ.filter (fun i : Fin p => α i = lam ∧ k ≤ s i) := by
        ext i; simp
      rw [hfilt]
      simp only [Nat.cast_inj]
      convert rfl
    have h_rk_k : Module.finrank ℂ (LinearMap.range (S ^ k)) +
        Module.finrank ℂ (LinearMap.ker (S ^ k)) = Module.finrank ℂ V :=
      LinearMap.finrank_range_add_finrank_ker (S ^ k)
    have h_rk_km1 : Module.finrank ℂ (LinearMap.range (S ^ (k - 1))) +
        Module.finrank ℂ (LinearMap.ker (S ^ (k - 1))) = Module.finrank ℂ V :=
      LinearMap.finrank_range_add_finrank_ker (S ^ (k - 1))
    refine ⟨h_null_diff, ?_⟩
    omega
  -- Milestone 5: Derive Part 2 (exact block counts, nullity and rank forms).
  have h_exact : ∀ k : ℕ, 1 ≤ k →
      (exactBlockCount α s lam k : ℤ) =
        2 * (Module.finrank ℂ (LinearMap.ker (S ^ k)) : ℤ) -
          (Module.finrank ℂ (LinearMap.ker (S ^ (k - 1))) : ℤ) -
          (Module.finrank ℂ (LinearMap.ker (S ^ (k + 1))) : ℤ) ∧
      (exactBlockCount α s lam k : ℤ) =
        (Module.finrank ℂ (LinearMap.range (S ^ (k - 1))) : ℤ) -
          2 * (Module.finrank ℂ (LinearMap.range (S ^ k)) : ℤ) +
          (Module.finrank ℂ (LinearMap.range (S ^ (k + 1))) : ℤ) := by
    intro k hk
    have h_partition : cumulativeBlockCount α s lam k =
        exactBlockCount α s lam k + cumulativeBlockCount α s lam (k + 1) := by
      unfold cumulativeBlockCount exactBlockCount
      have hdisj : Disjoint
          (Finset.univ.filter (fun i : Fin p => α i = lam ∧ s i = k))
          (Finset.univ.filter (fun i : Fin p => α i = lam ∧ k + 1 ≤ s i)) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
        omega
      have hunion :
          Finset.univ.filter (fun i : Fin p => α i = lam ∧ k ≤ s i) =
            Finset.univ.filter (fun i : Fin p => α i = lam ∧ s i = k) ∪
            Finset.univ.filter (fun i : Fin p => α i = lam ∧ k + 1 ≤ s i) := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hα, hks⟩ => (eq_or_lt_of_le hks).elim (fun h => Or.inl ⟨hα, h.symm⟩) (fun h => Or.inr ⟨hα, h⟩),
          fun h => h.elim (fun ⟨hα, hsk⟩ => ⟨hα, le_of_eq hsk.symm⟩) (fun ⟨hα, hks⟩ => ⟨hα, by omega⟩)⟩
      convert (congrArg Finset.card hunion).trans (Finset.card_union_of_disjoint hdisj)
    have ⟨hnk, hrk⟩ := h_cum k hk
    have ⟨hnk1, hrk1⟩ := h_cum (k + 1) (by omega)
    rw [show k + 1 - 1 = k by omega] at hnk1 hrk1
    constructor <;> omega
  exact ⟨h_nullity_sum, h_cum, h_exact⟩

/--
Certifies Part 3 (basis independence): the cumulative and exact Jordan block counts
`cumulativeBlockCount` and `exactBlockCount` depend only on the linear operator `T`,
the eigenvalue `lam`, and the index `k`, and are independent of the chosen Jordan basis.
-/
theorem weyr_ferrers_basis_independence
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V)
    (p₁ p₂ : ℕ)
    (U₁ : Fin p₁ → Submodule ℂ V) (U₂ : Fin p₂ → Submodule ℂ V)
    (h_int₁ : DirectSum.IsInternal U₁) (h_int₂ : DirectSum.IsInternal U₂)
    (α₁ : Fin p₁ → ℂ) (α₂ : Fin p₂ → ℂ)
    (s₁ : Fin p₁ → ℕ) (s₂ : Fin p₂ → ℕ)
    (C₁ : ∀ i : Fin p₁, Module.Basis (Fin (s₁ i)) ℂ (U₁ i))
    (C₂ : ∀ i : Fin p₂, Module.Basis (Fin (s₂ i)) ℂ (U₂ i))
    (h_j0₁ : ∀ (i : Fin p₁) (r : Fin (s₁ i)), r.val = 0 →
      T (C₁ i r : V) = α₁ i • (C₁ i r : V))
    (h_js₁ : ∀ (i : Fin p₁) (r : Fin (s₁ i)) (hr : 0 < r.val),
      T (C₁ i r : V) = (C₁ i ⟨r.val - 1, by omega⟩ : V) + α₁ i • (C₁ i r : V))
    (h_j0₂ : ∀ (i : Fin p₂) (r : Fin (s₂ i)), r.val = 0 →
      T (C₂ i r : V) = α₂ i • (C₂ i r : V))
    (h_js₂ : ∀ (i : Fin p₂) (r : Fin (s₂ i)) (hr : 0 < r.val),
      T (C₂ i r : V) = (C₂ i ⟨r.val - 1, by omega⟩ : V) + α₂ i • (C₂ i r : V))
    (lam : ℂ) (k : ℕ) (hk : 1 ≤ k) :
    cumulativeBlockCount α₁ s₁ lam k = cumulativeBlockCount α₂ s₂ lam k ∧
    exactBlockCount α₁ s₁ lam k = exactBlockCount α₂ s₂ lam k := by
  have h1 := weyr_ferrers_counting_formula T p₁ U₁ h_int₁ α₁ s₁ C₁ h_j0₁ h_js₁ lam
  have h2 := weyr_ferrers_counting_formula T p₂ U₂ h_int₂ α₂ s₂ C₂ h_j0₂ h_js₂ lam
  have hc1 := (h1.2.1 k hk).1
  have hc2 := (h2.2.1 k hk).1
  have he1 := (h1.2.2 k hk).1
  have he2 := (h2.2.2 k hk).1
  constructor <;> omega

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `weyr_ferrers_counting_formula` are jointly satisfiable
by a non-degenerate operator on `ℂ³` with Jordan form `diag(J_2(1), J_1(1))`.
-/
lemma weyr_ferrers_counting_formula_witness :
    ∃ (T : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)),
      T ≠ 0 ∧
      T ≠ LinearMap.id ∧
      Module.finrank ℂ (LinearMap.ker (T - (1 : ℂ) • LinearMap.id)) = 2 ∧
      Module.finrank ℂ (LinearMap.ker ((T - (1 : ℂ) • LinearMap.id) ^ 2)) = 3 := by
  let T : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun z => ![z 0 + z 1, z 1, z 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> try ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> try ring }
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrFun (LinearMap.congr_fun h ![0, 0, 1]) 2
    norm_num [T] at this
  · intro h
    have := congrFun (LinearMap.congr_fun h ![0, 1, 0]) 0
    norm_num [T] at this
  · let S : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) := T - (1 : ℂ) • LinearMap.id
    have hker : LinearMap.ker S =
        Submodule.span ℂ (Set.range (fun i : Fin 2 =>
          if i.val = 0 then (![1, 0, 0] : Fin 3 → ℂ) else ![0, 0, 1])) := by
      ext z
      simp only [LinearMap.mem_ker, S, LinearMap.sub_apply, one_smul,
        LinearMap.id_apply, sub_eq_zero]
      constructor
      · intro hz
        have h1 : z 1 = 0 := by
          have := congrFun hz 0
          change z 0 + z 1 = z 0 at this
          simpa using this
        have h_eq : z = z 0 • (![1, 0, 0] : Fin 3 → ℂ) + z 2 • ![0, 0, 1] := by
          ext i; fin_cases i <;> simp [h1]
        rw [h_eq]
        refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
        · exact Submodule.subset_span ⟨0, by simp⟩
        · exact Submodule.subset_span ⟨1, by simp⟩
      · intro hz
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨i, rfl⟩
          ext j; fin_cases i <;> fin_cases j <;> simp [T]
        · simp
        · intro x y _ _ hx hy; simp [hx, hy]
        · intro c x _ hx; simp [hx]
    have hli : LinearIndependent ℂ (fun i : Fin 2 =>
        if i.val = 0 then (![1, 0, 0] : Fin 3 → ℂ) else ![0, 0, 1]) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 := congrFun hg 0
      have h2 := congrFun hg 2
      fin_cases i
      · simpa [Fin.sum_univ_two] using h0
      · simpa [Fin.sum_univ_two] using h2
    change Module.finrank ℂ (LinearMap.ker S) = 2
    rw [hker, finrank_span_eq_card hli, Fintype.card_fin]
  · let S : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) := T - (1 : ℂ) • LinearMap.id
    have hzero : S ^ 2 = 0 := by
      apply LinearMap.ext
      intro z
      ext i
      rw [sq, mul_apply_eq_comp]
      fin_cases i <;> simp [S, T, Matrix.vecHead, Matrix.vecTail]
    change Module.finrank ℂ (LinearMap.ker (S ^ 2)) = 3
    rw [hzero, LinearMap.ker_zero, finrank_top, Module.finrank_pi_fintype ℂ]
    simp

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.cumulativeBlockCount_zero_blocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cumulativeBlockCount_zero_blocks

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.exactBlockCount_zero_blocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exactBlockCount_zero_blocks

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.weyr_ferrers_counting_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weyr_ferrers_counting_formula

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.weyr_ferrers_basis_independence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weyr_ferrers_basis_independence

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.weyr_ferrers_counting_formula_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weyr_ferrers_counting_formula_witness

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3
