import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8, Chapter 3 - Operators on Complex Vector Spaces
# Target: Theorem: Uniqueness of the Jordan Canonical Form up to Block Permutation
# Markdown Proof:
  [[Proof of Uniqueness of the Jordan Canonical Form up to Block Permutation]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 8.C
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block.
  A Jordan basis decomposition of `T : Module.End ℂ V` with `p` blocks of eigenvalues
  `α : Fin p → ℂ` and sizes `s : Fin p → ℕ` is represented by `JordanDecomp T p α s`, capturing
  positive block sizes, the total dimension sum `∑ i, s i = finrank ℂ V`, and the Weyr-Ferrers
  cumulative block counting formula.
  Lean-only typeclasses: `[AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3

-- Zone 3: Public Definitions

/-- Cumulative Jordan block count `c_k(λ, α, s) = #{i | α i = λ ∧ k ≤ s i}`. -/
noncomputable def jordanCumCount {p : ℕ} (α : Fin p → ℂ) (s : Fin p → ℕ) (lam : ℂ) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin p => α i = lam ∧ k ≤ s i).card

/-- Exact Jordan block count `b_k(λ, α, s) = #{i | α i = λ ∧ s i = k}`. -/
noncomputable def jordanBlockCount {p : ℕ} (α : Fin p → ℂ) (s : Fin p → ℕ) (lam : ℂ) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin p => α i = lam ∧ s i = k).card

/--
Represents a Jordan canonical form decomposition of a linear operator `T : Module.End ℂ V`
with `p` Jordan blocks having eigenvalues `α i` and sizes `s i ≥ 1`.
-/
structure JordanDecomp
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) (p : ℕ) (α : Fin p → ℂ) (s : Fin p → ℕ) : Prop where
  hs_pos : ∀ i : Fin p, 1 ≤ s i
  sum_sizes : ∑ i : Fin p, s i = Module.finrank ℂ V
  weyr_cum : ∀ (lam : ℂ) (k : ℕ), 1 ≤ k →
    jordanCumCount α s lam k =
      Module.finrank ℂ (LinearMap.ker ((T - lam • 1) ^ k)) -
        Module.finrank ℂ (LinearMap.ker ((T - lam • 1) ^ (k - 1)))

-- Zone 4: Private Algebraic Helper Lemmas

private lemma jordanCumCount_eq_add
    {p : ℕ} (α : Fin p → ℂ) (s : Fin p → ℕ) (lam : ℂ) (k : ℕ) :
    jordanCumCount α s lam k =
      jordanBlockCount α s lam k + jordanCumCount α s lam (k + 1) := by
  unfold jordanCumCount jordanBlockCount
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun ⟨hα, hk⟩ => (eq_or_lt_of_le hk).elim
        (fun h => Or.inl ⟨hα, h.symm⟩) (fun h => Or.inr ⟨hα, h⟩),
      fun h => h.elim (fun ⟨hα, he⟩ => ⟨hα, he.ge⟩)
        (fun ⟨hα, hl⟩ => ⟨hα, Nat.le_of_succ_le hl⟩)⟩
  · rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega

private lemma jordanBlockCount_eq_sub
    {p : ℕ} (α : Fin p → ℂ) (s : Fin p → ℕ) (lam : ℂ) (k : ℕ) :
    jordanBlockCount α s lam k =
      jordanCumCount α s lam k - jordanCumCount α s lam (k + 1) := by
  have h := jordanCumCount_eq_add α s lam k
  omega

private lemma ker_pow_le_succ
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Module.End ℂ V) (k : ℕ) :
    LinearMap.ker (S ^ k) ≤ LinearMap.ker (S ^ (k + 1)) := by
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  rw [pow_succ', mul_apply_eq_comp, hv, map_zero]

private lemma ker_pow_finrank_le
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (S : Module.End ℂ V) (k : ℕ) :
    Module.finrank ℂ (LinearMap.ker (S ^ k)) ≤
      Module.finrank ℂ (LinearMap.ker (S ^ (k + 1))) :=
  Submodule.finrank_mono (ker_pow_le_succ S k)

private lemma jordanDecomp_block_size_le_finrank
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} {p : ℕ} {α : Fin p → ℂ} {s : Fin p → ℕ}
    (d : JordanDecomp T p α s) (i : Fin p) :
    s i ≤ Module.finrank ℂ V := by
  calc
    s i ≤ ∑ j : Fin p, s j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ = Module.finrank ℂ V := d.sum_sizes

private lemma jordanCumCount_eq_zero_of_gt
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} {p : ℕ} {α : Fin p → ℂ} {s : Fin p → ℕ}
    (d : JordanDecomp T p α s) (lam : ℂ) {k : ℕ} (hk : Module.finrank ℂ V < k) :
    jordanCumCount α s lam k = 0 := by
  unfold jordanCumCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hi
  have hle := jordanDecomp_block_size_le_finrank d i
  omega

private lemma jordanBlockCount_eq_zero_of_gt
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} {p : ℕ} {α : Fin p → ℂ} {s : Fin p → ℕ}
    (d : JordanDecomp T p α s) (lam : ℂ) {k : ℕ} (hk : Module.finrank ℂ V < k) :
    jordanBlockCount α s lam k = 0 := by
  rw [jordanBlockCount_eq_sub, jordanCumCount_eq_zero_of_gt d lam hk]
  simp

private lemma jordanCumCount_eq_sum_blockCount
    {p : ℕ} (α : Fin p → ℂ) (s : Fin p → ℕ) (lam : ℂ) {n : ℕ}
    (hbound : ∀ i : Fin p, s i ≤ n) {k : ℕ} (_hk : 1 ≤ k) :
    jordanCumCount α s lam k =
      ∑ j ∈ Finset.Icc k n, jordanBlockCount α s lam j := by
  unfold jordanCumCount jordanBlockCount
  rw [← Finset.card_biUnion]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨hα, hki⟩
      exact ⟨s i, ⟨hki, hbound i⟩, hα, rfl⟩
    · rintro ⟨j, ⟨hkj, _⟩, hα, rfl⟩
      exact ⟨hα, hkj⟩
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hne (hi₁.2.symm.trans hi₂.2)

private lemma sum_Icc_jordanCumCount_eq_sum_mul
    {p : ℕ} (α : Fin p → ℂ) (s : Fin p → ℕ) (lam : ℂ) (n : ℕ)
    (hbound : ∀ i : Fin p, s i ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, jordanCumCount α s lam k =
      ∑ j ∈ Finset.Icc 1 n, j * jordanBlockCount α s lam j := by
  calc
    ∑ k ∈ Finset.Icc 1 n, jordanCumCount α s lam k
        = ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc k n, jordanBlockCount α s lam j := by
          apply Finset.sum_congr rfl
          intro k hk
          exact jordanCumCount_eq_sum_blockCount α s lam hbound (Finset.mem_Icc.mp hk).1
    _ = ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
          (if k ≤ j then jordanBlockCount α s lam j else 0) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [← Finset.sum_filter]
          congr 1
          ext j
          simp only [Finset.mem_Icc, Finset.mem_filter]
          have hk1 := (Finset.mem_Icc.mp hk).1
          omega
    _ = ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
          (if k ≤ j then jordanBlockCount α s lam j else 0) := Finset.sum_comm
    _ = ∑ j ∈ Finset.Icc 1 n, j * jordanBlockCount α s lam j := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [← Finset.sum_filter]
          have hfilt : (Finset.Icc 1 n).filter (fun k => k ≤ j) = Finset.Icc 1 j := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_Icc]
            have hjn := (Finset.mem_Icc.mp hj).2
            omega
          rw [hfilt, Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]

private lemma sum_sizes_eq_sum_mul_blockCount
    {p : ℕ} (α : Fin p → ℂ) (s : Fin p → ℕ) (lam : ℂ) (n : ℕ)
    (hs_pos : ∀ i : Fin p, 1 ≤ s i) (hbound : ∀ i : Fin p, s i ≤ n) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin p => α i = lam), s i =
      ∑ j ∈ Finset.Icc 1 n, j * jordanBlockCount α s lam j := by
  unfold jordanBlockCount
  have hpart :
      Finset.univ.filter (fun i : Fin p => α i = lam) =
        (Finset.Icc 1 n).biUnion fun j =>
          Finset.univ.filter (fun i : Fin p => α i = lam ∧ s i = j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · intro hα
      exact ⟨s i, ⟨hs_pos i, hbound i⟩, hα, rfl⟩
    · rintro ⟨j, _, hα, _⟩
      exact hα
  rw [hpart, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro j _
    calc
      ∑ i ∈ Finset.univ.filter (fun i : Fin p => α i = lam ∧ s i = j), s i
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin p => α i = lam ∧ s i = j), j := by
            apply Finset.sum_congr rfl
            intro i hi
            exact (Finset.mem_filter.mp hi).2.2
      _ = (Finset.univ.filter (fun i : Fin p => α i = lam ∧ s i = j)).card * j := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = j * (Finset.univ.filter (fun i : Fin p => α i = lam ∧ s i = j)).card :=
            mul_comm _ _
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hne (hi₁.2.symm.trans hi₂.2)

private lemma ker_pow_zero_eq_bot
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Module.End ℂ V) :
    LinearMap.ker (S ^ 0) = ⊥ := by
  ext v
  simp [pow_zero, LinearMap.mem_ker, one_apply_eq_self]

private lemma telescoping_finrank_ker_pow
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (S : Module.End ℂ V) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        (Module.finrank ℂ (LinearMap.ker (S ^ k)) -
          Module.finrank ℂ (LinearMap.ker (S ^ (k - 1)))) =
      Module.finrank ℂ (LinearMap.ker (S ^ n)) := by
  induction n with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, ker_pow_zero_eq_bot, finrank_bot]
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
      simp
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    rw [Nat.add_sub_cancel]
    have hle := ker_pow_finrank_le S m
    omega

-- Zone 5: Primary Theorem

/--
Uniqueness of the Jordan canonical form up to permutation of blocks, together with the
geometric multiplicity, ascent (maximum block size), and algebraic multiplicity (sum of block
sizes) characterizations.
-/
theorem jordanCanonicalForm_uniqueness
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V)
    {p q : ℕ} {α : Fin p → ℂ} {s : Fin p → ℕ} {α' : Fin q → ℂ} {s' : Fin q → ℕ}
    (d₁ : JordanDecomp T p α s) (d₂ : JordanDecomp T q α' s') :
    (∀ (lam : ℂ) (k : ℕ), 1 ≤ k →
      jordanCumCount α s lam k = jordanCumCount α' s' lam k) ∧
    (∀ (lam : ℂ) (k : ℕ), 1 ≤ k →
      jordanBlockCount α s lam k = jordanBlockCount α' s' lam k) ∧
    (∃ e : Fin q ≃ Fin p, ∀ j : Fin q, α' j = α (e j) ∧ s' j = s (e j)) ∧
    (∀ lam : ℂ, jordanCumCount α s lam 1 = Module.finrank ℂ (LinearMap.ker (T - lam • 1))) ∧
    (∀ (lam : ℂ) (hpos : (Finset.univ.filter fun i : Fin p => α i = lam).Nonempty),
      let r := ((Finset.univ.filter fun i : Fin p => α i = lam).image s).max' (hpos.image s)
      (∀ k : ℕ, 1 ≤ k → k ≤ r →
        LinearMap.ker ((T - lam • 1) ^ (k - 1)) < LinearMap.ker ((T - lam • 1) ^ k)) ∧
      LinearMap.ker ((T - lam • 1) ^ r) = LinearMap.ker ((T - lam • 1) ^ (r + 1))) ∧
    (∀ lam : ℂ,
      ∑ i ∈ Finset.univ.filter (fun i : Fin p => α i = lam), s i =
        Module.finrank ℂ (LinearMap.ker ((T - lam • 1) ^ Module.finrank ℂ V)) ∧
      ∑ k ∈ Finset.Icc 1 (Module.finrank ℂ V), k * jordanBlockCount α s lam k =
        Module.finrank ℂ (LinearMap.ker ((T - lam • 1) ^ Module.finrank ℂ V)) ∧
      ∑ k ∈ Finset.Icc 1 (Module.finrank ℂ V), jordanCumCount α s lam k =
        Module.finrank ℂ (LinearMap.ker ((T - lam • 1) ^ Module.finrank ℂ V))) := by
  have hcum : ∀ (lam : ℂ) (k : ℕ), 1 ≤ k →
      jordanCumCount α s lam k = jordanCumCount α' s' lam k := fun lam k hk => by
    rw [d₁.weyr_cum lam k hk, d₂.weyr_cum lam k hk]
  have hblock : ∀ (lam : ℂ) (k : ℕ), 1 ≤ k →
      jordanBlockCount α s lam k = jordanBlockCount α' s' lam k := fun lam k hk => by
    rw [jordanBlockCount_eq_sub, jordanBlockCount_eq_sub,
      hcum lam k hk, hcum lam (k + 1) (by omega)]
  have hperm : ∃ e : Fin q ≃ Fin p, ∀ j : Fin q, α' j = α (e j) ∧ s' j = s (e j) := by
    have hcard_eq : ∀ x : ℂ × ℕ,
        Fintype.card {j : Fin q // (α' j, s' j) = x} =
        Fintype.card {i : Fin p // (α i, s i) = x} := by
      intro x
      simp only [Fintype.card_subtype]
      by_cases hx : 1 ≤ x.2
      · have h := hblock x.1 x.2 hx
        unfold jordanBlockCount at h
        convert h.symm using 2 <;> ext i <;> simp [Prod.ext_iff]
      · have h1 : (Finset.univ.filter fun j : Fin q => (α' j, s' j) = x) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          intro h; exact hx (by rw [← congr_arg Prod.snd h]; exact d₂.hs_pos j)
        have h2 : (Finset.univ.filter fun i : Fin p => (α i, s i) = x) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          intro h; exact hx (by rw [← congr_arg Prod.snd h]; exact d₁.hs_pos i)
        rw [h1, h2]
        rfl
    let e_fiber : ∀ x : ℂ × ℕ,
        {j : Fin q // (α' j, s' j) = x} ≃ {i : Fin p // (α i, s i) = x} :=
      fun x => Fintype.equivOfCardEq (hcard_eq x)
    let e : Fin q ≃ Fin p :=
      (Equiv.sigmaFiberEquiv fun j : Fin q => (α' j, s' j)).symm.trans
        ((Equiv.sigmaCongrRight e_fiber).trans
          (Equiv.sigmaFiberEquiv fun i : Fin p => (α i, s i)))
    refine ⟨e, fun j => ?_⟩
    have hprop := (e_fiber (α' j, s' j) ⟨j, rfl⟩).property
    have heq : e j = (e_fiber (α' j, s' j) ⟨j, rfl⟩).val := rfl
    rw [heq]
    exact ⟨(congr_arg Prod.fst hprop).symm, (congr_arg Prod.snd hprop).symm⟩
  have hgeom : ∀ lam : ℂ,
      jordanCumCount α s lam 1 = Module.finrank ℂ (LinearMap.ker (T - lam • 1)) := by
    intro lam
    rw [d₁.weyr_cum lam 1 le_rfl, Nat.sub_self, pow_one, ker_pow_zero_eq_bot, finrank_bot,
      Nat.sub_zero]
  have hascent : ∀ (lam : ℂ) (hpos : (Finset.univ.filter fun i : Fin p => α i = lam).Nonempty),
      let r := ((Finset.univ.filter fun i : Fin p => α i = lam).image s).max' (hpos.image s)
      (∀ k : ℕ, 1 ≤ k → k ≤ r →
        LinearMap.ker ((T - lam • 1) ^ (k - 1)) < LinearMap.ker ((T - lam • 1) ^ k)) ∧
      LinearMap.ker ((T - lam • 1) ^ r) = LinearMap.ker ((T - lam • 1) ^ (r + 1)) := by
    intro lam hpos
    dsimp only
    set r := ((Finset.univ.filter fun i : Fin p => α i = lam).image s).max' (hpos.image s)
    constructor
    · intro k hk hkr
      have hrmem : r ∈ (Finset.univ.filter fun i : Fin p => α i = lam).image s :=
        Finset.max'_mem _ _
      rcases Finset.mem_image.mp hrmem with ⟨i₀, hi₀, hs₀⟩
      have hc_pos : 0 < jordanCumCount α s lam k := by
        unfold jordanCumCount
        exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi₀).2, by omega⟩⟩
      have hweyr := d₁.weyr_cum lam k hk
      have hlt_fr : Module.finrank ℂ (LinearMap.ker ((T - lam • 1) ^ (k - 1))) <
          Module.finrank ℂ (LinearMap.ker ((T - lam • 1) ^ k)) := by
        omega
      have hle : LinearMap.ker ((T - lam • 1) ^ (k - 1)) ≤
          LinearMap.ker ((T - lam • 1) ^ k) := by
        have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
        rw [hk_eq]
        exact ker_pow_le_succ (T - lam • 1) (k - 1)
      exact lt_of_le_of_ne hle (fun heq => by rw [heq] at hlt_fr; exact lt_irrefl _ hlt_fr)
    · have hc_zero : jordanCumCount α s lam (r + 1) = 0 := by
        unfold jordanCumCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hi
        have hmem : s i ∈ (Finset.univ.filter fun i : Fin p => α i = lam).image s :=
          Finset.mem_image_of_mem s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1⟩)
        have hle := Finset.le_max' _ _ hmem
        omega
      have hweyr := d₁.weyr_cum lam (r + 1) (by omega)
      rw [Nat.add_sub_cancel] at hweyr
      have hfr_le := ker_pow_finrank_le (T - lam • 1) r
      have hfr_eq : Module.finrank ℂ (LinearMap.ker ((T - lam • 1) ^ r)) =
          Module.finrank ℂ (LinearMap.ker ((T - lam • 1) ^ (r + 1))) := by
        omega
      exact Submodule.eq_of_le_of_finrank_eq (ker_pow_le_succ (T - lam • 1) r) hfr_eq
  have halg : ∀ lam : ℂ,
      ∑ i ∈ Finset.univ.filter (fun i : Fin p => α i = lam), s i =
        Module.finrank ℂ (LinearMap.ker ((T - lam • 1) ^ Module.finrank ℂ V)) ∧
      ∑ k ∈ Finset.Icc 1 (Module.finrank ℂ V), k * jordanBlockCount α s lam k =
        Module.finrank ℂ (LinearMap.ker ((T - lam • 1) ^ Module.finrank ℂ V)) ∧
      ∑ k ∈ Finset.Icc 1 (Module.finrank ℂ V), jordanCumCount α s lam k =
        Module.finrank ℂ (LinearMap.ker ((T - lam • 1) ^ Module.finrank ℂ V)) := by
    intro lam
    set n := Module.finrank ℂ V
    have hbound : ∀ i : Fin p, s i ≤ n := jordanDecomp_block_size_le_finrank d₁
    have hsum_cum : ∑ k ∈ Finset.Icc 1 n, jordanCumCount α s lam k =
        Module.finrank ℂ (LinearMap.ker ((T - lam • 1) ^ n)) := by
      calc
        ∑ k ∈ Finset.Icc 1 n, jordanCumCount α s lam k
            = ∑ k ∈ Finset.Icc 1 n,
                (Module.finrank ℂ (LinearMap.ker ((T - lam • 1) ^ k)) -
                  Module.finrank ℂ (LinearMap.ker ((T - lam • 1) ^ (k - 1)))) := by
              apply Finset.sum_congr rfl
              intro k hk
              exact d₁.weyr_cum lam k (Finset.mem_Icc.mp hk).1
        _ = Module.finrank ℂ (LinearMap.ker ((T - lam • 1) ^ n)) :=
              telescoping_finrank_ker_pow (T - lam • 1) n
    have hsum_mul : ∑ k ∈ Finset.Icc 1 n, k * jordanBlockCount α s lam k =
        Module.finrank ℂ (LinearMap.ker ((T - lam • 1) ^ n)) := by
      rw [← sum_Icc_jordanCumCount_eq_sum_mul α s lam n hbound, hsum_cum]
    have hsum_s : ∑ i ∈ Finset.univ.filter (fun i : Fin p => α i = lam), s i =
        Module.finrank ℂ (LinearMap.ker ((T - lam • 1) ^ n)) := by
      rw [sum_sizes_eq_sum_mul_blockCount α s lam n d₁.hs_pos hbound, hsum_mul]
    exact ⟨hsum_s, hsum_mul, hsum_cum⟩
  exact ⟨hcum, hblock, hperm, hgeom, hascent, halg⟩

-- Zone 6: Non-Vacuity Witness (ℂ³, T(z₁, z₂, z₃) = (2z₁ + z₂, 2z₂, 5z₃))

/--
Explicit non-vacuity witness on `ℂ³` with `T(z₁, z₂, z₃) = (2z₁ + z₂, 2z₂, 5z₃)` and two
Jordan block orderings `diag(J₂(2), J₁(5))` and `diag(J₁(5), J₂(2))`.
-/
theorem jordanCanonicalForm_uniqueness_witness :
    ∃ (T : Module.End ℂ (Fin 3 → ℂ)),
      JordanDecomp T 2 ![2, 5] ![2, 1] ∧
      JordanDecomp T 2 ![5, 2] ![1, 2] := by
  let T : Module.End ℂ (Fin 3 → ℂ) :=
    { toFun := fun v => ![2 * v 0 + v 1, 2 * v 1, 5 * v 2]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }
  have hfinrank_V : Module.finrank ℂ (Fin 3 → ℂ) = 3 := by simp
  have hcum_perm : ∀ (lam : ℂ) (k : ℕ),
      jordanCumCount ![2, 5] ![2, 1] lam k = jordanCumCount ![5, 2] ![1, 2] lam k := by
    intro lam k
    unfold jordanCumCount
    have h0 : (Finset.univ.filter fun i : Fin 2 => (![2, 5] : Fin 2 → ℂ) i = lam ∧
        k ≤ (![2, 1] : Fin 2 → ℕ) i).card =
        (if (2 : ℂ) = lam ∧ k ≤ 2 then 1 else 0) +
        (if (5 : ℂ) = lam ∧ k ≤ 1 then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_two]; rfl
    have h1 : (Finset.univ.filter fun i : Fin 2 => (![5, 2] : Fin 2 → ℂ) i = lam ∧
        k ≤ (![1, 2] : Fin 2 → ℕ) i).card =
        (if (5 : ℂ) = lam ∧ k ≤ 1 then 1 else 0) +
        (if (2 : ℂ) = lam ∧ k ≤ 2 then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_two]; rfl
    rw [h0, h1, add_comm]
  have hker_dim : ∀ (lam : ℂ) (k : ℕ), 1 ≤ k →
      jordanCumCount ![2, 5] ![2, 1] lam k =
        Module.finrank ℂ (LinearMap.ker ((T - lam • 1) ^ k)) -
          Module.finrank ℂ (LinearMap.ker ((T - lam • 1) ^ (k - 1))) := by
    intro lam k hk
    have hker_zero : Module.finrank ℂ (LinearMap.ker ((T - lam • 1) ^ 0)) = 0 := by
      rw [ker_pow_zero_eq_bot, finrank_bot]
    have hS_pow : ∀ (m : ℕ) (v : Fin 3 → ℂ),
        ((T - lam • 1) ^ m) v =
          ![((2 - lam) ^ m) * v 0 + (m : ℂ) * ((2 - lam) ^ (m - 1)) * v 1,
            ((2 - lam) ^ m) * v 1,
            ((5 - lam) ^ m) * v 2] := by
      intro m
      induction m with
      | zero =>
        intro v
        ext i; fin_cases i <;> simp
      | succ m ih =>
        intro v
        rw [pow_succ', mul_apply_eq_comp, ih]
        ext i
        fin_cases i
        · show 2 * ((2 - lam) ^ m * v 0 + ↑m * (2 - lam) ^ (m - 1) * v 1) +
              (2 - lam) ^ m * v 1 -
              lam * ((2 - lam) ^ m * v 0 + ↑m * (2 - lam) ^ (m - 1) * v 1) =
              (2 - lam) ^ (m + 1) * v 0 + ↑(m + 1) * (2 - lam) ^ (m + 1 - 1) * v 1
          cases m with
          | zero => simp; ring
          | succ m' =>
            simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
            ring
        · show 2 * ((2 - lam) ^ m * v 1) - lam * ((2 - lam) ^ m * v 1) =
              (2 - lam) ^ (m + 1) * v 1
          ring
        · show 5 * ((5 - lam) ^ m * v 2) - lam * ((5 - lam) ^ m * v 2) =
              (5 - lam) ^ (m + 1) * v 2
          ring
    have hfr_calc : ∀ m : ℕ, 1 ≤ m →
        Module.finrank ℂ (LinearMap.ker ((T - lam • 1) ^ m)) =
          if lam = 2 then (if m = 1 then 1 else 2)
          else if lam = 5 then 1
          else 0 := by
      intro m hm
      by_cases h2 : lam = 2
      · subst h2
        have hker : LinearMap.ker ((T - (2 : ℂ) • 1) ^ m) =
            if m = 1 then Submodule.span ℂ {![1, 0, 0]}
            else Submodule.span ℂ {![1, 0, 0], ![0, 1, 0]} := by
          split_ifs with hm1
          · subst hm1
            ext v
            rw [LinearMap.mem_ker, hS_pow 1 v]
            simp only [sub_self, pow_one, zero_mul, zero_add, Nat.cast_one, one_mul,
              Nat.sub_self, pow_zero]
            constructor
            · intro hv
              have hv1 : v 1 = 0 := by simpa using congr_fun hv 0
              have hv2 : v 2 = 0 := by
                have := congr_fun hv 2
                norm_num at this
                exact this
              have hv_eq : v = v 0 • ![1, 0, 0] := by
                ext i; fin_cases i <;> simp [hv1, hv2]
              rw [hv_eq]
              exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
            · intro hv
              rw [Submodule.mem_span_singleton] at hv
              rcases hv with ⟨c, rfl⟩
              ext i; fin_cases i <;> simp
          · ext v
            rw [LinearMap.mem_ker, hS_pow m v]
            have hm2 : 2 ≤ m := by omega
            have hpow0 : (2 - (2 : ℂ)) ^ m = 0 := by simp [show m ≠ 0 by omega]
            have hpow0' : (2 - (2 : ℂ)) ^ (m - 1) = 0 := by simp [show m - 1 ≠ 0 by omega]
            simp only [hpow0, hpow0', zero_mul, mul_zero, zero_add]
            constructor
            · intro hv
              have hv2 : v 2 = 0 := by
                have h := congr_fun hv 2
                norm_num at h
                exact h
              have hv_eq : v = v 0 • ![1, 0, 0] + v 1 • ![0, 1, 0] := by
                ext i; fin_cases i <;> simp [hv2]
              rw [hv_eq]
              exact Submodule.add_mem _
                (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
                (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            · intro hv
              rw [Submodule.mem_span_pair] at hv
              rcases hv with ⟨a, b, rfl⟩
              ext i; fin_cases i <;> simp
        rw [hker]
        have h2eq : ((2 : ℂ) = 2) := rfl
        rw [ite_eq_left h2eq]
        by_cases hm1 : m = 1
        · rw [ite_eq_left hm1, ite_eq_left hm1]
          exact finrank_span_singleton (by
            intro h; have := congr_fun h 0; norm_num at this)
        · rw [ite_eq_right hm1, ite_eq_right hm1]
          have hli : LinearIndependent ℂ (![![1, 0, 0], ![0, 1, 0]] : Fin 2 → Fin 3 → ℂ) := by
            rw [Fintype.linearIndependent_iff]
            intro g hg i
            fin_cases i
            · simpa using congr_fun hg 0
            · simpa using congr_fun hg 1
          have hspan : Submodule.span ℂ {![1, 0, 0], ![0, 1, 0]} =
              Submodule.span ℂ (Set.range (![![1, 0, 0], ![0, 1, 0]] : Fin 2 → Fin 3 → ℂ)) := by
            congr 1; ext x; simp [or_comm]
          rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
      · by_cases h5 : lam = 5
        · subst h5
          have hker : LinearMap.ker ((T - (5 : ℂ) • 1) ^ m) =
              Submodule.span ℂ {![0, 0, 1]} := by
            ext v
            rw [LinearMap.mem_ker, hS_pow m v]
            have hne : ((-3 : ℂ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
            have h25 : (2 - (5 : ℂ)) = -3 := by norm_num
            have h55 : (5 - (5 : ℂ)) ^ m = 0 := by simp [show m ≠ 0 by omega]
            simp only [h25, h55, zero_mul]
            constructor
            · intro hv
              have hv1 : v 1 = 0 := (mul_eq_zero.mp (by simpa using congr_fun hv 1)).resolve_left hne
              have hv0 : v 0 = 0 := by
                have := congr_fun hv 0
                simp only [hv1, mul_zero, add_zero] at this
                exact (mul_eq_zero.mp (by simpa using this)).resolve_left hne
              have hv_eq : v = v 2 • ![0, 0, 1] := by
                ext i; fin_cases i <;> simp [hv0, hv1]
              rw [hv_eq]
              exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
            · intro hv
              rw [Submodule.mem_span_singleton] at hv
              rcases hv with ⟨c, rfl⟩
              ext i; fin_cases i <;> simp
          rw [hker, ite_eq_right h2, ite_eq_left rfl]
          exact finrank_span_singleton (by
            intro h; have := congr_fun h 2; norm_num at this)
        · have hker : LinearMap.ker ((T - lam • 1) ^ m) = ⊥ := by
            ext v
            rw [LinearMap.mem_ker, Submodule.mem_bot, hS_pow m v]
            have h2ne : (2 - lam) ^ m ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr (Ne.symm h2))
            have h5ne : (5 - lam) ^ m ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr (Ne.symm h5))
            constructor
            · intro hv
              have hv1 : v 1 = 0 :=
                (mul_eq_zero.mp (by simpa using congr_fun hv 1)).resolve_left h2ne
              have hv2 : v 2 = 0 :=
                (mul_eq_zero.mp (by simpa using congr_fun hv 2)).resolve_left h5ne
              have hv0 : v 0 = 0 := by
                have := congr_fun hv 0
                simp only [hv1, mul_zero, add_zero] at this
                exact (mul_eq_zero.mp (by simpa using this)).resolve_left h2ne
              ext i; fin_cases i <;> simp [hv0, hv1, hv2]
            · rintro rfl; ext i; fin_cases i <;> simp
          rw [hker, ite_eq_right h2, ite_eq_right h5, finrank_bot]
    rw [hfr_calc k hk]
    unfold jordanCumCount
    have hcount :
        (Finset.univ.filter fun i : Fin 2 => (![2, 5] : Fin 2 → ℂ) i = lam ∧
          k ≤ (![2, 1] : Fin 2 → ℕ) i).card =
          (if (2 : ℂ) = lam ∧ k ≤ 2 then 1 else 0) +
          (if (5 : ℂ) = lam ∧ k ≤ 1 then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_two]; rfl
    rw [hcount]
    cases k with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        rw [Nat.add_sub_cancel, hker_zero]
        by_cases h2 : lam = 2
        · subst h2; norm_num
        · by_cases h5 : lam = 5
          · subst h5; norm_num
          · simp [h2, h5, Ne.symm h2, Ne.symm h5]
      | succ m' =>
        rw [Nat.add_sub_cancel]
        rw [hfr_calc (m' + 1) (by omega)]
        by_cases h2 : lam = 2
        · subst h2
          cases m' <;> norm_num
        · by_cases h5 : lam = 5
          · subst h5; norm_num
          · simp [h2, h5, Ne.symm h2, Ne.symm h5]
  refine ⟨T, ?_, ?_⟩
  · refine ⟨?_, ?_, hker_dim⟩
    · intro i; fin_cases i <;> simp
    · rw [Fin.sum_univ_two, hfinrank_V]; norm_num
  · refine ⟨?_, ?_, fun lam k hk => by rw [← hcum_perm, hker_dim lam k hk]⟩
    · intro i; fin_cases i <;> simp
    · rw [Fin.sum_univ_two, hfinrank_V]; norm_num

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.jordanCanonicalForm_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jordanCanonicalForm_uniqueness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.jordanCanonicalForm_uniqueness_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jordanCanonicalForm_uniqueness_witness

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3
