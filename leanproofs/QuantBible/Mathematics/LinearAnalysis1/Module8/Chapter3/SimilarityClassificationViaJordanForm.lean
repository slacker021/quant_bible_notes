import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8, Chapter 3 - Operators on Complex Vector Spaces
# Target: Theorem: Complete Similarity Classification of Complex Operators via Jordan Form
# Markdown Proof:
  [[Proof of Complete Similarity Classification of Complex Operators via Jordan Form]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 8.C
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Part 1 formalizes operator similarity, shifted-power nullities,
  shifted-power ranks, and Weyr-Ferrers block counts on equidimensional finite-dimensional
  complex vector spaces. Part 2 connects matrix similarity to operator similarity via
  `Matrix.toLin'`. Part 3 formalizes the reversal matrix `R_k` proving `R_k^2 = I_k` and
  `R_k J_k(μ) R_k⁻¹ = J_k(μ)ᵀ` for every Jordan block `J_k(μ)`.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3

open scoped Matrix

-- Zone 1: Core Definitions

/--
Upper-triangular Jordan block `J_k(μ) ∈ M_{k×k}(ℂ)` with eigenvalue `μ` on the diagonal
and `1` on the superdiagonal.
-/
def jordanBlock (k : ℕ) (μ : ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j =>
    if i = j then μ
    else if i.val + 1 = j.val then 1
    else 0

/--
Reversal (anti-diagonal) matrix `R_k ∈ M_{k×k}(ℂ)` with `(R_k)_{i,j} = 1` if `i + j + 1 = k`
and `0` otherwise.
-/
def reversalMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j => if i.val + j.val + 1 = k then 1 else 0

/--
Similarity of complex linear operators `S ∈ L(V)` and `T ∈ L(W)`: there exists a linear
equivalence `P : V ≃ₗ[ℂ] W` such that `T = P ∘ S ∘ P⁻¹`.
-/
def OperatorsSimilar
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (S : Module.End ℂ V) (T : Module.End ℂ W) : Prop :=
  ∃ P : V ≃ₗ[ℂ] W, T = P.toLinearMap.comp (S.comp P.symm.toLinearMap)

/--
Equality of shifted-power nullities `dim ker (S - μI)^k = dim ker (T - μI)^k` for all
`μ ∈ ℂ` and `k ≥ 1`.
-/
def EqualShiftedNullities
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (S : Module.End ℂ V) (T : Module.End ℂ W) : Prop :=
  ∀ (μ : ℂ) (k : ℕ), 1 ≤ k →
    Module.finrank ℂ (LinearMap.ker ((S - μ • LinearMap.id) ^ k)) =
    Module.finrank ℂ (LinearMap.ker ((T - μ • LinearMap.id) ^ k))

/--
Equality of shifted-power ranks `dim range (S - μI)^k = dim range (T - μI)^k` for all
`μ ∈ ℂ` and `k ≥ 1`.
-/
def EqualShiftedRanks
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (S : Module.End ℂ V) (T : Module.End ℂ W) : Prop :=
  ∀ (μ : ℂ) (k : ℕ), 1 ≤ k →
    Module.finrank ℂ (LinearMap.range ((S - μ • LinearMap.id) ^ k)) =
    Module.finrank ℂ (LinearMap.range ((T - μ • LinearMap.id) ^ k))

/--
Weyr-Ferrers Jordan block count `b_k(μ, S) = 2 n_k - n_{k-1} - n_{k+1}` where
`n_r = dim ker (S - μI)^r`.
-/
noncomputable def weyrFerrersCount
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Module.End ℂ V) (μ : ℂ) (k : ℕ) : ℤ :=
  2 * (Module.finrank ℂ (LinearMap.ker ((S - μ • LinearMap.id) ^ k)) : ℤ)
  - (Module.finrank ℂ (LinearMap.ker ((S - μ • LinearMap.id) ^ (k - 1))) : ℤ)
  - (Module.finrank ℂ (LinearMap.ker ((S - μ • LinearMap.id) ^ (k + 1))) : ℤ)

/--
Similarity of square complex matrices `A, B ∈ M_{n×n}(ℂ)`: there exists an invertible matrix
`P ∈ GL_n(ℂ)` such that `B = P A P⁻¹`.
-/
def MatricesSimilar {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ P : (Matrix (Fin n) (Fin n) ℂ)ˣ, B = P.val * A * (P⁻¹).val

-- Zone 2: Part 1 — Operator Similarity Classification

/--
On equidimensional finite-dimensional complex vector spaces, equal shifted-power nullities
hold if and only if equal shifted-power ranks hold (by the Fundamental Theorem of Linear Maps).
-/
theorem equalShiftedNullities_iff_equalShiftedRanks
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (hdim : Module.finrank ℂ V = Module.finrank ℂ W)
    (S : Module.End ℂ V) (T : Module.End ℂ W) :
    EqualShiftedNullities S T ↔ EqualShiftedRanks S T := by
  constructor
  · intro h μ k hk
    have hS := LinearMap.finrank_range_add_finrank_ker ((S - μ • LinearMap.id) ^ k)
    have hT := LinearMap.finrank_range_add_finrank_ker ((T - μ • LinearMap.id) ^ k)
    have hnull := h μ k hk
    omega
  · intro h μ k hk
    have hS := LinearMap.finrank_range_add_finrank_ker ((S - μ • LinearMap.id) ^ k)
    have hT := LinearMap.finrank_range_add_finrank_ker ((T - μ • LinearMap.id) ^ k)
    have hrank := h μ k hk
    omega

/--
Conjugation identity for shifted operators: if `T = P ∘ S ∘ P⁻¹`, then
`T - μI_W = P ∘ (S - μI_V) ∘ P⁻¹`.
-/
private lemma conj_sub_smul_id
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (P : V ≃ₗ[ℂ] W) (S : Module.End ℂ V) (T : Module.End ℂ W)
    (hT : T = P.toLinearMap.comp (S.comp P.symm.toLinearMap)) (μ : ℂ) :
    T - μ • LinearMap.id =
      P.toLinearMap.comp ((S - μ • LinearMap.id).comp P.symm.toLinearMap) := by
  ext w
  rw [hT]
  simp [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul]

/--
Conjugation identity for powers of shifted operators: if `T = P ∘ S ∘ P⁻¹`, then
`(T - μI_W)^k = P ∘ (S - μI_V)^k ∘ P⁻¹` for all `k : ℕ`.
-/
private lemma conj_sub_smul_id_pow
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (P : V ≃ₗ[ℂ] W) (S : Module.End ℂ V) (T : Module.End ℂ W)
    (hT : T = P.toLinearMap.comp (S.comp P.symm.toLinearMap)) (μ : ℂ) (k : ℕ) :
    (T - μ • LinearMap.id) ^ k =
      P.toLinearMap.comp (((S - μ • LinearMap.id) ^ k).comp P.symm.toLinearMap) := by
  induction k with
  | zero =>
    ext w
    simp
  | succ k ih =>
    have h1 := conj_sub_smul_id P S T hT μ
    rw [pow_succ, ih, h1, pow_succ]
    ext w
    simp

/--
Part 1, `(i) ⇒ (ii)`: Similar complex linear operators have equal shifted-power nullities
for all `μ ∈ ℂ` and `k ≥ 1`.
-/
theorem operatorsSimilar_imp_equalShiftedNullities
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (S : Module.End ℂ V) (T : Module.End ℂ W)
    (hsim : OperatorsSimilar S T) :
    EqualShiftedNullities S T := by
  rcases hsim with ⟨P, hT⟩
  intro μ k _hk
  have hpow := conj_sub_smul_id_pow P S T hT μ k
  let e : LinearMap.ker ((S - μ • LinearMap.id) ^ k) ≃ₗ[ℂ]
          LinearMap.ker ((T - μ • LinearMap.id) ^ k) :=
    { toFun := fun v =>
        ⟨P v.val, by
          rw [LinearMap.mem_ker, hpow]
          simp [LinearMap.mem_ker.mp v.property]⟩
      invFun := fun w =>
        ⟨P.symm w.val, by
          rw [LinearMap.mem_ker]
          have hw : ((T - μ • (LinearMap.id : Module.End ℂ W)) ^ k) w.val = 0 :=
            LinearMap.mem_ker.mp w.property
          have hpow_w := congr_arg (fun f : Module.End ℂ W => f w.val) hpow
          have : P (((S - μ • (LinearMap.id : Module.End ℂ V)) ^ k) (P.symm w.val)) = 0 := by
            simpa using hpow_w.symm.trans hw
          exact P.injective (by simpa using this)⟩
      left_inv := fun v => by ext; simp
      right_inv := fun w => by ext; simp
      map_add' := fun u v => by ext; simp
      map_smul' := fun c v => by ext; simp }
  exact e.finrank_eq

/--
Part 1, `(ii) ⇒ (iii)` (Weyr-Ferrers counts): Operators with equal shifted-power nullities
have identical Weyr-Ferrers Jordan block counts `b_k(μ, S) = b_k(μ, T)` for all `μ ∈ ℂ` and
`k ≥ 1`.
-/
theorem equalShiftedNullities_imp_equalWeyrFerrers
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (S : Module.End ℂ V) (T : Module.End ℂ W)
    (hnull : EqualShiftedNullities S T) (μ : ℂ) (k : ℕ) (hk : 1 ≤ k) :
    weyrFerrersCount S μ k = weyrFerrersCount T μ k := by
  unfold weyrFerrersCount
  have hk_eq : Module.finrank ℂ (LinearMap.ker ((S - μ • LinearMap.id) ^ k)) =
               Module.finrank ℂ (LinearMap.ker ((T - μ • LinearMap.id) ^ k)) :=
    hnull μ k hk
  have hk1_eq : Module.finrank ℂ (LinearMap.ker ((S - μ • LinearMap.id) ^ (k + 1))) =
                Module.finrank ℂ (LinearMap.ker ((T - μ • LinearMap.id) ^ (k + 1))) :=
    hnull μ (k + 1) (by omega)
  have hkm1_eq : Module.finrank ℂ (LinearMap.ker ((S - μ • LinearMap.id) ^ (k - 1))) =
                 Module.finrank ℂ (LinearMap.ker ((T - μ • LinearMap.id) ^ (k - 1))) := by
    by_cases h1 : k = 1
    · subst h1
      change Module.finrank ℂ (LinearMap.ker ((S - μ • LinearMap.id) ^ 0)) =
             Module.finrank ℂ (LinearMap.ker ((T - μ • LinearMap.id) ^ 0))
      rw [pow_zero, pow_zero]
      have hS0 : LinearMap.ker (1 : Module.End ℂ V) = ⊥ := by
        ext v; simp [LinearMap.mem_ker]
      have hT0 : LinearMap.ker (1 : Module.End ℂ W) = ⊥ := by
        ext w; simp [LinearMap.mem_ker]
      rw [hS0, hT0, finrank_bot, finrank_bot]
    · exact hnull μ (k - 1) (by omega)
  rw [hk_eq, hkm1_eq, hk1_eq]

-- Zone 3: Part 2 — Matrix Similarity

/--
Part 2 bridge: Two square complex matrices `A, B ∈ M_{n×n}(ℂ)` are similar if and only if
their left-multiplication operators `Matrix.toLin' A` and `Matrix.toLin' B` are similar.
-/
theorem matricesSimilar_iff_toLin_similar
    {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    MatricesSimilar A B ↔ OperatorsSimilar (Matrix.toLin' A) (Matrix.toLin' B) := by
  constructor
  · rintro ⟨P, hB⟩
    let e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
      { toFun := P.val.mulVecLin
        invFun := (P⁻¹).val.mulVecLin
        left_inv := fun v => by
          change ((P⁻¹).val.mulVecLin ∘ₗ P.val.mulVecLin) v = v
          rw [← Matrix.mulVecLin_mul, Units.inv_mul, Matrix.mulVecLin_one]
          rfl
        right_inv := fun v => by
          change (P.val.mulVecLin ∘ₗ (P⁻¹).val.mulVecLin) v = v
          rw [← Matrix.mulVecLin_mul, Units.mul_inv, Matrix.mulVecLin_one]
          rfl
        map_add' := P.val.mulVecLin.map_add
        map_smul' := P.val.mulVecLin.map_smul }
    refine ⟨e, ?_⟩
    rw [hB]
    change (P.val * A * (P⁻¹).val).mulVecLin =
           P.val.mulVecLin ∘ₗ (A.mulVecLin ∘ₗ (P⁻¹).val.mulVecLin)
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.comp_assoc]
  · rintro ⟨e, hB⟩
    let Pmat := LinearMap.toMatrix' e.toLinearMap
    let Qmat := LinearMap.toMatrix' e.symm.toLinearMap
    have hPQ : Pmat * Qmat = 1 := by
      change LinearMap.toMatrix' e.toLinearMap * LinearMap.toMatrix' e.symm.toLinearMap = 1
      rw [← LinearMap.toMatrix'_comp]
      have : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
        ext v; simp
      rw [this, LinearMap.toMatrix'_id]
    have hQP : Qmat * Pmat = 1 := by
      change LinearMap.toMatrix' e.symm.toLinearMap * LinearMap.toMatrix' e.toLinearMap = 1
      rw [← LinearMap.toMatrix'_comp]
      have : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
        ext v; simp
      rw [this, LinearMap.toMatrix'_id]
    let P : (Matrix (Fin n) (Fin n) ℂ)ˣ := ⟨Pmat, Qmat, hPQ, hQP⟩
    refine ⟨P, ?_⟩
    have h1 := congr_arg LinearMap.toMatrix' hB
    change LinearMap.toMatrix' B.mulVecLin =
           LinearMap.toMatrix' (e.toLinearMap.comp (A.mulVecLin.comp e.symm.toLinearMap)) at h1
    rw [Matrix.toMatrix'_mulVecLin] at h1
    rw [h1]
    change LinearMap.toMatrix' (e.toLinearMap.comp (A.mulVecLin.comp e.symm.toLinearMap)) =
           Pmat * A * Qmat
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, Matrix.toMatrix'_mulVecLin]
    exact (Matrix.mul_assoc Pmat A Qmat).symm

-- Zone 4: Part 3 — Reversal Matrix and Similarity of Jordan Blocks to Their Transposes

/--
The reversal matrix `R_k` is an involution: `R_k * R_k = I_k`.
-/
theorem reversalMatrix_mul_self (k : ℕ) :
    reversalMatrix k * reversalMatrix k = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hr : ∃ r : Fin k, i.val + r.val + 1 = k :=
    ⟨⟨k - 1 - i.val, by omega⟩, by dsimp; omega⟩
  rcases hr with ⟨r₀, hr₀⟩
  rw [Finset.sum_eq_single r₀]
  · simp only [reversalMatrix, hr₀, ↓reduceIte, one_mul]
    by_cases hij : i = j
    · subst hij
      have : r₀.val + i.val + 1 = k := by omega
      simp [this]
    · have : r₀.val + j.val + 1 ≠ k := by
        intro h
        apply hij
        ext
        omega
      simp [this, hij]
  · intro r _ hr
    have : i.val + r.val + 1 ≠ k := by
      intro h
      apply hr
      ext
      omega
    simp [reversalMatrix, this]
  · intro h
    exact (h (Finset.mem_univ r₀)).elim

/--
Conjugating a Jordan block `J_k(μ)` by the reversal matrix `R_k` yields its transpose:
`R_k * J_k(μ) * R_k = J_k(μ)ᵀ`.
-/
theorem reversalMatrix_conj_jordanBlock (k : ℕ) (μ : ℂ) :
    reversalMatrix k * jordanBlock k μ * reversalMatrix k = (jordanBlock k μ)ᵀ := by
  ext i j
  have hri : i.val + (k - 1 - i.val) + 1 = k := by omega
  have hrj : (k - 1 - j.val) + j.val + 1 = k := by omega
  let r₀ : Fin k := ⟨k - 1 - i.val, by omega⟩
  let s₀ : Fin k := ⟨k - 1 - j.val, by omega⟩
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single s₀]
  · rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single r₀]
    · simp only [reversalMatrix, jordanBlock, Matrix.transpose_apply]
      have hri' : i.val + r₀.val + 1 = k := hri
      have hrj' : s₀.val + j.val + 1 = k := hrj
      rw [if_pos hri', if_pos hrj', one_mul, mul_one]
      have heq : (r₀ = s₀) ↔ (j = i) := by
        constructor
        · intro h; ext; have := congr_arg Fin.val h; dsimp [r₀, s₀] at this; omega
        · intro h; ext; have := congr_arg Fin.val h; dsimp [r₀, s₀]; omega
      have hsup : (r₀.val + 1 = s₀.val) ↔ (j.val + 1 = i.val) := by
        dsimp [r₀, s₀]; omega
      simp [heq, hsup]
    · intro r _ hr
      have : i.val + r.val + 1 ≠ k := by
        intro h; apply hr; ext; dsimp [r₀]; omega
      simp [reversalMatrix, this]
    · intro h; exact (h (Finset.mem_univ r₀)).elim
  · intro s _ hs
    have : s.val + j.val + 1 ≠ k := by
      intro h; apply hs; ext; dsimp [s₀]; omega
    simp [reversalMatrix, this]
  · intro h; exact (h (Finset.mem_univ s₀)).elim

/--
Part 3 (Jordan block case): Every Jordan block `J_k(μ)` is similar to its transpose `J_k(μ)ᵀ`
over `ℂ`.
-/
theorem jordanBlock_similar_transpose (k : ℕ) (μ : ℂ) :
    MatricesSimilar (jordanBlock k μ) (jordanBlock k μ)ᵀ := by
  let R : (Matrix (Fin k) (Fin k) ℂ)ˣ :=
    ⟨reversalMatrix k, reversalMatrix k, reversalMatrix_mul_self k, reversalMatrix_mul_self k⟩
  exact ⟨R, (reversalMatrix_conj_jordanBlock k μ).symm⟩

-- Zone 5: Non-Vacuity Witness (n = 2 from Markdown Proof)

/--
Explicit non-degenerate witness on `ℂ²` (`n = 2`):
`S(z₁, z₂) = (2z₁ + z₂, 2z₂)`, `P(z₁, z₂) = (z₁, z₁ + z₂)`, and `T = P S P⁻¹`
satisfy `OperatorsSimilar S T`, `EqualShiftedNullities S T`, `EqualShiftedRanks S T`,
and `R₂ * J₂(2) * R₂ = J₂(2)ᵀ`.
-/
theorem operator_similarity_classification_witness :
    ∃ (S T : Module.End ℂ (Fin 2 → ℂ)),
      OperatorsSimilar S T ∧
      EqualShiftedNullities S T ∧
      EqualShiftedRanks S T ∧
      reversalMatrix 2 * jordanBlock 2 2 * reversalMatrix 2 = (jordanBlock 2 2)ᵀ := by
  let S : Module.End ℂ (Fin 2 → ℂ) :=
    { toFun := fun v => ![2 * v 0 + v 1, 2 * v 1]
      map_add' := fun u v => by ext i; fin_cases i <;> (simp; ring)
      map_smul' := fun c v => by ext i; fin_cases i <;> (simp; ring) }
  let P : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun v => ![v 0, v 0 + v 1]
      invFun := fun v => ![v 0, v 1 - v 0]
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun v => by ext i; fin_cases i <;> simp
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }
  let T : Module.End ℂ (Fin 2 → ℂ) := P.toLinearMap.comp (S.comp P.symm.toLinearMap)
  have hsim : OperatorsSimilar S T := ⟨P, rfl⟩
  have hnull : EqualShiftedNullities S T := operatorsSimilar_imp_equalShiftedNullities S T hsim
  have hrank : EqualShiftedRanks S T :=
    (equalShiftedNullities_iff_equalShiftedRanks rfl S T).mp hnull
  exact ⟨S, T, hsim, hnull, hrank, reversalMatrix_conj_jordanBlock 2 2⟩

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3
