-- Zone 1: Targeted Imports
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.RingTheory.Coprime.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8 - Operators on Complex Vector Spaces, Chapter 2
# Target: Theorem: Primary Decomposition Theorem
# Markdown Proof: [[Proof of Primary Decomposition via Coprime Polynomial Factorization]]
# Signature Fidelity Note:
  Formalized over an arbitrary field `F` (which includes both `ℝ` and `ℂ`),
  an arbitrary `F`-vector space `V` (finite-dimensional and nontrivial only in
  the minimal-polynomial part, matching the Markdown statement), an operator
  `T : Module.End F V`, and a finite family `q : Fin k → F[X]` (`k ≥ 1`) of
  pairwise coprime nonconstant polynomials whose product `p = ∏ i, q i`
  annihilates `T` (`Polynomial.aeval T p = 0`).
  Each primary subspace is `W i := LinearMap.ker (Polynomial.aeval T (q i))`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2

open Polynomial

-- Zone 3: Supporting Helper Lemmas

private lemma aeval_restrict_apply
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (U : Submodule F V)
    (hU : ∀ v ∈ U, T v ∈ U)
    (f : F[X]) (u : U) :
    ((Polynomial.aeval (T.restrict hU) f) u : V) = (Polynomial.aeval T f) (u : V) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hp, hq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, mul_apply_eq_comp,
      Module.algebraMap_end_apply, Submodule.coe_smul_of_tower]
    congr 1
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ', mul_apply_eq_comp]
      rw [LinearMap.restrict_apply]
      exact congrArg T ih

private lemma ker_aeval_T_invariant
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (f : F[X]) :
    ∀ v ∈ LinearMap.ker (Polynomial.aeval T f),
      T v ∈ LinearMap.ker (Polynomial.aeval T f) := by
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  have hcomm : Polynomial.aeval T f * T = T * Polynomial.aeval T f := by
    have : Polynomial.aeval T (f * Polynomial.X) = Polynomial.aeval T (Polynomial.X * f) := by
      rw [mul_comm]
    simpa [map_mul, Polynomial.aeval_X] using this
  have h1 : (Polynomial.aeval T f) (T v) = T ((Polynomial.aeval T f) v) := by
    exact congrArg (fun L : Module.End F V => L v) hcomm
  rw [h1, hv, map_zero]

private lemma isCoprime_prod_erase
    {F : Type*} [Field F] {k : ℕ}
    (q : Fin k → F[X])
    (hcop : ∀ i j : Fin k, i ≠ j → IsCoprime (q i) (q j))
    (i : Fin k) :
    IsCoprime (q i) (∏ j ∈ Finset.univ.erase i, q j) := by
  apply IsCoprime.prod_right
  intro j hj
  exact hcop i j (Finset.ne_of_mem_erase hj).symm

-- Zone 4: Primary Target Theorem

/--
**Primary Decomposition Theorem (Parts 1, 2, and 3)** via coprime polynomial
factorization.

For any field `F`, vector space `V` over `F`, linear operator `T : Module.End F V`,
and pairwise coprime polynomials `q : Fin k → F[X]` (`k ≥ 1`) whose product
`p = ∏ i, q i` satisfies `Polynomial.aeval T p = 0`, setting
`W i := LinearMap.ker (Polynomial.aeval T (q i))`:

1. **Direct sum decomposition:** `iSupIndep W ∧ (⨆ i, W i) = ⊤`.
2. **Invariance:** Every `W i` is `T`-invariant. Moreover, if `V` is
   finite-dimensional and nontrivial, `p = minpoly F T`, and each `q i` is monic,
   then each `W i` is nonzero and `minpoly F (T|_{W i}) = q i`.
3. **Spectral projections as polynomials in `T`:** For each `i : Fin k`, let
   `qhat i := ∏ j ∈ univ.erase i, q j`. There exist `u i : F[X]` and
   `P i : Module.End F V` with `P i = Polynomial.aeval T (u i * qhat i)` such that
   `∑ i, P i = 1`, `P i * P i = P i`, `P i * P j = 0` (`i ≠ j`), `P i` projects
   onto `W i` along `⨆ j ≠ i, W j`, and `∃ s i, u i * qhat i = 1 - s i * q i`.
-/
theorem primary_decomposition_theorem
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V)
    {k : ℕ} (_hk : 1 ≤ k)
    (q : Fin k → F[X])
    (hcop : ∀ i j : Fin k, i ≠ j → IsCoprime (q i) (q j))
    (hann : Polynomial.aeval T (∏ i : Fin k, q i) = 0) :
    let W : Fin k → Submodule F V := fun i => LinearMap.ker (Polynomial.aeval T (q i))
    let qhat : Fin k → F[X] := fun i => ∏ j ∈ Finset.univ.erase i, q j
    (iSupIndep W ∧ (⨆ i : Fin k, W i) = ⊤) ∧
    (∀ i : Fin k, ∀ v ∈ W i, T v ∈ W i) ∧
    (∃ (P : Fin k → Module.End F V) (u : Fin k → F[X]),
      (∀ i : Fin k, ∃ s : F[X], u i * qhat i = 1 - s * q i) ∧
      (∀ i : Fin k, P i = Polynomial.aeval T (u i * qhat i)) ∧
      (∀ i : Fin k, ∀ v : V, P i v ∈ W i) ∧
      (∀ i : Fin k, ∀ v ∈ W i, P i v = v) ∧
      (∀ i j : Fin k, i ≠ j → ∀ v ∈ W j, P i v = 0) ∧
      (∑ i : Fin k, P i = 1) ∧
      (∀ i : Fin k, P i * P i = P i) ∧
      (∀ i j : Fin k, i ≠ j → P i * P j = 0)) := by
  intro W qhat
  -- For each i, Bézout's identity yields `s_i * q_i + u_i * qhat_i = 1`.
  have hbez : ∀ i : Fin k, ∃ s u : F[X], u * qhat i = 1 - s * q i := by
    intro i
    obtain ⟨s, u, hsu⟩ := isCoprime_prod_erase q hcop i
    refine ⟨s, u, ?_⟩
    exact eq_sub_of_add_eq' hsu
  choose s u hsu using hbez
  let P : Fin k → Module.End F V := fun i => Polynomial.aeval T (u i * qhat i)
  -- `q_i * qhat_i = ∏ j, q_j`.
  have hprod_eq : ∀ i : Fin k, q i * qhat i = ∏ j : Fin k, q j := fun i =>
    Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)
  -- Each `P i` maps `V` into `W i`.
  have hP_mem : ∀ i : Fin k, ∀ v : V, P i v ∈ W i := by
    intro i v
    rw [LinearMap.mem_ker]
    have hmul : q i * (u i * qhat i) = u i * (∏ j : Fin k, q j) := by
      rw [← hprod_eq i]; ring
    have : (Polynomial.aeval T (q i)) (P i v) =
        (Polynomial.aeval T (q i * (u i * qhat i))) v := by
      simp [P, map_mul]
    rw [this, hmul, map_mul, hann, mul_zero, LinearMap.zero_apply]
  -- Each `P i` acts as the identity on `W i`.
  have hP_id : ∀ i : Fin k, ∀ v ∈ W i, P i v = v := by
    intro i v hv
    rw [LinearMap.mem_ker] at hv
    dsimp only [P]
    rw [hsu i, map_sub, map_one, map_mul, LinearMap.sub_apply,
      one_apply_eq_self, mul_apply_eq_comp, hv, map_zero, sub_zero]
  -- `P i` annihilates `W j` for `i ≠ j`.
  have hP_zero : ∀ i j : Fin k, i ≠ j → ∀ v ∈ W j, P i v = 0 := by
    intro i j hij v hv
    rw [LinearMap.mem_ker] at hv
    have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hdvd : q j ∣ qhat i := Finset.dvd_prod_of_mem q hmem
    obtain ⟨r, hr⟩ := hdvd
    have hmul : u i * qhat i = (u i * r) * q j := by rw [hr]; ring
    dsimp only [P]
    rw [hmul, map_mul, mul_apply_eq_comp, hv, map_zero]
  -- `∑ i, P i = 1`.
  have hsum_eq : ∑ i : Fin k, P i = 1 := by
    -- Wait: we know `∑ i, u i * qhat i ≡ 1 (mod ∏ j, q j)`!
    -- Even easier: prove `(1 - ∑ i, u i * qhat i)` is divisible by every `q j`,
    -- hence by `∏ j, q j` since they are pairwise coprime!
    have hdvd_each : ∀ j : Fin k, q j ∣ (1 - ∑ i : Fin k, u i * qhat i) := by
      intro j
      have hsplit : ∑ i : Fin k, u i * qhat i =
          u j * qhat j + ∑ i ∈ Finset.univ.erase j, u i * qhat i :=
        (Finset.add_sum_erase Finset.univ (fun i => u i * qhat i) (Finset.mem_univ j)).symm
      rw [hsplit, hsu j]
      have : 1 - (1 - s j * q j + ∑ i ∈ Finset.univ.erase j, u i * qhat i) =
          s j * q j - ∑ i ∈ Finset.univ.erase j, u i * qhat i := by ring
      rw [this]
      apply dvd_sub
      · exact dvd_mul_left (q j) (s j)
      · apply Finset.dvd_sum
        intro i hi
        have hji : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hi).symm, Finset.mem_univ j⟩
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem q hji) (u i)
    have hdvd_prod : (∏ j : Fin k, q j) ∣ (1 - ∑ i : Fin k, u i * qhat i) := by
      apply Finset.prod_dvd_of_coprime
      · intro i _ j _ hij
        exact hcop i j hij
      · intro j _
        exact hdvd_each j
    obtain ⟨t, ht⟩ := hdvd_prod
    have heval : Polynomial.aeval T (1 - ∑ i : Fin k, u i * qhat i) = 0 := by
      rw [ht, map_mul, hann, zero_mul]
    rw [map_sub, map_one, map_sum] at heval
    exact (sub_eq_zero.mp heval).symm
  -- Direct sum spanning: `⨆ i, W i = ⊤`.
  have hsup : (⨆ i : Fin k, W i) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ i : Fin k, P i v := by
      have := congrArg (fun L : Module.End F V => L v) hsum_eq
      simpa [LinearMap.sum_apply] using this.symm
    rw [hv]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (hP_mem i v)
  -- Direct sum independence: `iSupIndep W`.
  have hindep : iSupIndep W := by
    rw [iSupIndep_def]
    intro i
    rw [disjoint_iff]
    apply le_antisymm _ bot_le
    intro v ⟨hvi, hvo⟩
    rw [Submodule.mem_bot]
    have h1 : P i v = v := hP_id i v hvi
    have h2 : P i v = 0 := by
      have hker : (⨆ j ∈ Finset.univ.erase i, W j) ≤ LinearMap.ker (P i) := by
        refine iSup_le fun j => iSup_le fun hj => ?_
        intro w hw
        exact hP_zero i j (Finset.ne_of_mem_erase hj).symm w hw
      have hle : (⨆ j ≠ i, W j) ≤ ⨆ j ∈ Finset.univ.erase i, W j := by
        refine iSup_le fun j => iSup_le fun hji => ?_
        exact le_iSup₂ (f := fun j _ => W j) j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      exact hker (hle hvo)
    exact h1.symm.trans h2
  -- Orthogonality and idempotence of `P i`.
  have hP_idem : ∀ i : Fin k, P i * P i = P i := by
    intro i
    ext v
    exact hP_id i (P i v) (hP_mem i v)
  have hP_orth : ∀ i j : Fin k, i ≠ j → P i * P j = 0 := by
    intro i j hij
    ext v
    exact hP_zero i j hij (P j v) (hP_mem j v)
  refine ⟨⟨hindep, hsup⟩, fun i => ker_aeval_T_invariant T (q i),
    P, u, fun i => ⟨s i, hsu i⟩, fun _ => rfl, hP_mem, hP_id, hP_zero,
    hsum_eq, hP_idem, hP_orth⟩

/--
**Primary Decomposition Theorem (Part 2 — Minimal Polynomial Alignment)**:
Under the hypotheses of `primary_decomposition_theorem`, if additionally `V` is
finite-dimensional and nontrivial, `∏ i, q i = minpoly F T`, and each `q i` is
monic, then each primary subspace `W i := ker (q i (T))` is nonzero and the
minimal polynomial of `T|_{W i}` equals `q i`.
-/
theorem primary_decomposition_minpoly_alignment
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Nontrivial V]
    (T : Module.End F V)
    {k : ℕ} (hk : 1 ≤ k)
    (q : Fin k → F[X])
    (hmonic : ∀ i : Fin k, (q i).Monic)
    (hdeg : ∀ i : Fin k, 0 < (q i).natDegree)
    (hcop : ∀ i j : Fin k, i ≠ j → IsCoprime (q i) (q j))
    (hmin : ∏ i : Fin k, q i = minpoly F T) :
    let W : Fin k → Submodule F V := fun i => LinearMap.ker (Polynomial.aeval T (q i))
    let hinv : ∀ i : Fin k, ∀ v ∈ W i, T v ∈ W i := fun i => ker_aeval_T_invariant T (q i)
    ∀ i : Fin k, W i ≠ ⊥ ∧ minpoly F (T.restrict (hinv i)) = q i := by
  intro W hinv i
  have hann : Polynomial.aeval T (∏ j : Fin k, q j) = 0 := by
    rw [hmin]
    exact minpoly.aeval F T
  have hmain := primary_decomposition_theorem T hk q hcop hann
  rcases hmain with ⟨_, _, P, _, _, _, hP_mem, hP_id, hP_zero, hsum_eq, _, _⟩
  let qhat : F[X] := ∏ j ∈ Finset.univ.erase i, q j
  have hqhat_monic : qhat.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ => hmonic j
  have hqhat_ne : qhat ≠ 0 := hqhat_monic.ne_zero
  have hprod_eq : q i * qhat = ∏ j : Fin k, q j :=
    Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)
  -- `W i ≠ ⊥`.
  have hW_ne : W i ≠ ⊥ := by
    intro hbot
    have hqhat_ann : Polynomial.aeval T qhat = 0 := by
      ext v
      have hv : v = ∑ j : Fin k, P j v := by
        have := congrArg (fun L : Module.End F V => L v) hsum_eq
        simpa [LinearMap.sum_apply] using this.symm
      rw [hv, map_sum]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hji : j = i
      · subst hji
        have hmem : P j v ∈ W j := hP_mem j v
        rw [hbot, Submodule.mem_bot] at hmem
        rw [hmem, map_zero]
      · have hmem_er : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem q hmem_er
        have hker : Polynomial.aeval T (q j) (P j v) = 0 := hP_mem j v
        change Polynomial.aeval T qhat (P j v) = 0
        change qhat = q j * r at hr
        rw [hr, mul_comm, map_mul, mul_apply_eq_comp, hker, map_zero]
    have hdvd : minpoly F T ∣ qhat := minpoly.dvd F T hqhat_ann
    rw [← hmin, ← hprod_eq] at hdvd
    obtain ⟨c, hc⟩ := hdvd
    have h1 : qhat * (1 - q i * c) = 0 := by
      calc qhat * (1 - q i * c) = qhat - (q i * qhat) * c := by ring
        _ = 0 := by rw [← hc, sub_self]
    have hqc : q i * c = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hqhat_ne) |>.symm
    have hdeg_pos : 0 < (q i).natDegree := hdeg i
    have hdeg_sum : (q i).natDegree + c.natDegree = 0 := by
      rw [← Polynomial.natDegree_mul (hmonic i).ne_zero]
      · rw [hqc, Polynomial.natDegree_one]
      · intro hc0; rw [hc0, mul_zero] at hqc; exact one_ne_zero hqc.symm
    omega
  -- `minpoly F (T.restrict (hinv i)) = q i`.
  have hmin_i : minpoly F (T.restrict (hinv i)) = q i := by
    let Ti := T.restrict (hinv i)
    have hqi_ann : Polynomial.aeval Ti (q i) = 0 := by
      ext ⟨v, hv⟩
      change (Polynomial.aeval Ti (q i) ⟨v, hv⟩ : V) = 0
      rw [aeval_restrict_apply T (W i) (hinv i) (q i) ⟨v, hv⟩]
      exact hv
    have hdvd1 : minpoly F Ti ∣ q i := minpoly.dvd F Ti hqi_ann
    have hg_ann : Polynomial.aeval T (minpoly F Ti * qhat) = 0 := by
      ext v
      have hv : v = ∑ j : Fin k, P j v := by
        have := congrArg (fun L : Module.End F V => L v) hsum_eq
        simpa [LinearMap.sum_apply] using this.symm
      rw [hv, map_sum]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hji : j = i
      · subst hji
        have hker_Ti : Polynomial.aeval Ti (minpoly F Ti) ⟨P j v, hP_mem j v⟩ = 0 := by
          rw [minpoly.aeval]; rfl
        have hker_T : Polynomial.aeval T (minpoly F Ti) (P j v) = 0 := by
          rw [← aeval_restrict_apply T (W j) (hinv j) (minpoly F Ti) ⟨P j v, hP_mem j v⟩,
            hker_Ti]
          rfl
        have hcomm : minpoly F Ti * qhat = qhat * minpoly F Ti := mul_comm _ _
        rw [hcomm, map_mul, mul_apply_eq_comp, hker_T, map_zero]
      · have hmem_er : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem q hmem_er
        have hker : Polynomial.aeval T (q j) (P j v) = 0 := hP_mem j v
        change (Polynomial.aeval T (minpoly F Ti * qhat)) (P j v) = 0
        change qhat = q j * r at hr
        rw [hr, show minpoly F Ti * (q j * r) = (minpoly F Ti * r) * q j by ring,
          map_mul, mul_apply_eq_comp, hker, map_zero]
    have hdvd2 : minpoly F T ∣ minpoly F Ti * qhat := minpoly.dvd F T hg_ann
    rw [← hmin, ← hprod_eq] at hdvd2
    have hdvd3 : q i ∣ minpoly F Ti := by
      obtain ⟨c, hc⟩ := hdvd2
      have : (minpoly F Ti - q i * c) * qhat = 0 := by
        calc (minpoly F Ti - q i * c) * qhat = minpoly F Ti * qhat - (q i * qhat) * c := by ring
          _ = 0 := by rw [← hc, sub_self]
      have hsub := (mul_eq_zero.mp this).resolve_right hqhat_ne
      exact ⟨c, sub_eq_zero.mp hsub⟩
    exact Polynomial.eq_of_monic_of_associated
      (minpoly.monic (Algebra.IsIntegral.isIntegral Ti))
      (hmonic i)
      (associated_of_dvd_dvd hdvd1 hdvd3)
  exact ⟨hW_ne, hmin_i⟩

-- Zone 5: Non-Vacuity Witness (Fin 2 → ℂ, T(x₀, x₁) = (x₀, 2x₁))
/--
Explicit non-degenerate witness of the Primary Decomposition Theorem on
`Fin 2 → ℂ` with `T(x₀, x₁) = (x₀, 2x₁)`, `q₀(z) = z - 1`, `q₁(z) = z - 2`.
-/
theorem primary_decomposition_witness :
    ∃ (T : Module.End ℂ (Fin 2 → ℂ)) (q : Fin 2 → ℂ[X]),
      (∀ i j : Fin 2, i ≠ j → IsCoprime (q i) (q j)) ∧
      Polynomial.aeval T (∏ i : Fin 2, q i) = 0 ∧
      (∀ i : Fin 2, LinearMap.ker (Polynomial.aeval T (q i)) ≠ ⊥) := by
  let T : Module.End ℂ (Fin 2 → ℂ) :=
    { toFun := fun x => ![x 0, 2 * x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  let q : Fin 2 → ℂ[X] := ![Polynomial.X - 1, Polynomial.X - Polynomial.C 2]
  have hcop : ∀ i j : Fin 2, i ≠ j → IsCoprime (q i) (q j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · refine ⟨1, -1, ?_⟩
      simp only [Fin.zero_eta, Fin.isValue, one_mul, Fin.mk_one, neg_mul, q,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring_nf
      rw [show (1 : ℂ[X]) = Polynomial.C 1 from rfl, ← map_neg, ← map_add]
      norm_num
    · refine ⟨-1, 1, ?_⟩
      simp only [Fin.mk_one, Fin.isValue, neg_mul, one_mul, Fin.zero_eta, q,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      ring_nf
      rw [show (1 : ℂ[X]) = Polynomial.C 1 from rfl, ← map_neg, ← map_add]
      norm_num
    · exact (hij rfl).elim
  have hann : Polynomial.aeval T (∏ i : Fin 2, q i) = 0 := by
    rw [Fin.prod_univ_two]
    ext x i
    fin_cases i
    · simp [T, q]
    · simp [T, q, Matrix.vecHead, Matrix.vecTail]
  have hne : ∀ i : Fin 2, LinearMap.ker (Polynomial.aeval T (q i)) ≠ ⊥ := by
    intro i hbot
    fin_cases i
    · have hmem : (![1, 0] : Fin 2 → ℂ) ∈ LinearMap.ker (Polynomial.aeval T (q 0)) := by
        rw [LinearMap.mem_ker]
        ext j; fin_cases j <;> simp [T, q]
      have h0 : (![1, 0] : Fin 2 → ℂ) = 0 := by
        exact (Submodule.mem_bot ℂ).mp (hbot ▸ hmem)
      have := congrArg (fun w => w 0) h0
      norm_num at this
    · have hmem : (![0, 1] : Fin 2 → ℂ) ∈ LinearMap.ker (Polynomial.aeval T (q 1)) := by
        rw [LinearMap.mem_ker]
        ext j; fin_cases j <;> simp [T, q]
      have h1 : (![0, 1] : Fin 2 → ℂ) = 0 := by
        exact (Submodule.mem_bot ℂ).mp (hbot ▸ hmem)
      have := congrArg (fun w => w 1) h1
      norm_num at this
  exact ⟨T, q, hcop, hann, hne⟩

-- Zone 6: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.primary_decomposition_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms primary_decomposition_theorem

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.primary_decomposition_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms primary_decomposition_witness

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2
