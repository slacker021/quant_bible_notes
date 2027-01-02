import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Volume: Linear Analysis 1
# Chapter: Module 9 - Multilinearity and Determinants, Chapter 1
# Target: Diagonalizability and Symmetry Equivalence for Bilinear Forms
# Markdown Proof:
  [[Proof of Diagonalizability and Symmetry Equivalence for Bilinear Forms]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed. (2024), Chapter 9.
# Signature Fidelity Note: Generalized from `F ∈ {ℝ, ℂ}` to any field `F` with `(2 : F) ≠ 0`.
  Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`, and
  `[FiniteDimensional F V]` (for finite bases and dimension formulas).
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module9.Chapter1

section HelperLemmas

variable {F : Type*} [Field F]

/--
Polarization identity for a symmetric bilinear form:
`2 * ρ u w = ρ (u + w) (u + w) - ρ u u - ρ w w`.
-/
private lemma symm_polarization {V : Type*} [AddCommGroup V] [Module F V]
    (ρ : LinearMap.BilinForm F V) (h_sym : ∀ u w : V, ρ u w = ρ w u) (u w : V) :
    (2 : F) * ρ u w = ρ (u + w) (u + w) - ρ u u - ρ w w := by
  have h_exp : ρ (u + w) (u + w) = ρ u u + ρ u w + ρ w u + ρ w w := by
    simp [map_add, LinearMap.add_apply]
    ring
  rw [h_exp, h_sym w u]
  ring

/--
Every nonzero symmetric bilinear form over a field of characteristic different from `2`
admits a vector `v` with `ρ v v ≠ 0`.
-/
private lemma exists_ne_zero_diag {V : Type*} [AddCommGroup V] [Module F V]
    (h_char : (2 : F) ≠ 0)
    (ρ : LinearMap.BilinForm F V) (h_sym : ∀ u w : V, ρ u w = ρ w u)
    (h_ne : ρ ≠ 0) :
    ∃ v : V, ρ v v ≠ 0 := by
  have h_ex : ∃ u w : V, ρ u w ≠ 0 := by
    by_contra h
    push Not at h
    apply h_ne
    ext u w
    exact h u w
  obtain ⟨u, w, huw⟩ := h_ex
  have h_pol := symm_polarization ρ h_sym u w
  have h_lhs : (2 : F) * ρ u w ≠ 0 := mul_ne_zero h_char huw
  by_contra h_all
  push Not at h_all
  rw [h_all (u + w), h_all u, h_all w] at h_pol
  rw [sub_zero, sub_zero] at h_pol
  exact h_lhs h_pol

/--
Inductive core of `(a) ⟹ (d)`: every symmetric bilinear form on an `n`-dimensional
vector space over a field of characteristic different from `2` has a diagonal matrix
with respect to some basis.
-/
private lemma exists_basis_isDiag_of_isSymm (h_char : (2 : F) ≠ 0) :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V],
      Module.finrank F V = n →
      ∀ (ρ : LinearMap.BilinForm F V),
        (∀ u w : V, ρ u w = ρ w u) →
        ∃ b : Module.Basis (Fin n) F V,
          ∀ i j : Fin n, i ≠ j → LinearMap.BilinForm.toMatrix b ρ i j = 0
  | 0, V, _, _, _, h_dim, ρ, _ => by
      let b : Module.Basis (Fin 0) F V := Module.finBasisOfFinrankEq F V h_dim
      refine ⟨b, ?_⟩
      intro i j hij
      exact Fin.elim0 i
  | n + 1, V, _, _, _, h_dim, ρ, h_sym => by
      by_cases h_zero : ρ = 0
      · let b : Module.Basis (Fin (n + 1)) F V := Module.finBasisOfFinrankEq F V h_dim
        refine ⟨b, ?_⟩
        intro i j hij
        subst h_zero
        simp [LinearMap.BilinForm.toMatrix_apply]
      · obtain ⟨v, hv⟩ := exists_ne_zero_diag h_char ρ h_sym h_zero
        let φ : V →ₗ[F] F := ρ.flip v
        have hφ_v : φ v = ρ v v := rfl
        have hφ_ne : φ ≠ 0 := by
          intro h
          have : φ v = 0 := by rw [h]; rfl
          exact hv (hφ_v ▸ this)
        let U : Submodule F V := LinearMap.ker φ
        have h_range_ne_bot : LinearMap.range φ ≠ ⊥ := by
          intro h_bot
          apply hφ_ne
          exact LinearMap.range_eq_bot.mp h_bot
        have h_range_top : LinearMap.range φ = ⊤ :=
          (eq_bot_or_eq_top (LinearMap.range φ)).resolve_left h_range_ne_bot |>
            (fun h => h)
        have h_rank_range : Module.finrank F (LinearMap.range φ) = 1 := by
          rw [h_range_top, finrank_top, Module.finrank_self]
        have h_rn := LinearMap.finrank_range_add_finrank_ker φ
        have h_dim_U : Module.finrank F U = n := by
          change Module.finrank F (LinearMap.ker φ) = n
          omega
        let ρU : LinearMap.BilinForm F U := ρ.restrict U
        have h_sym_U : ∀ u w : U, ρU u w = ρU w u := by
          intro u w
          exact h_sym u.val w.val
        obtain ⟨bU, hbU_diag⟩ := exists_basis_isDiag_of_isSymm h_char n h_dim_U ρU h_sym_U
        let f : Fin (n + 1) → V := Fin.snoc (fun i => (bU i : V)) v
        have hf_li : LinearIndependent F f := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          rw [Fin.sum_univ_castSucc] at hc
          simp only [f, Fin.snoc_castSucc, Fin.snoc_last] at hc
          have h_apply_φ : φ (∑ i : Fin n, c i.castSucc • (bU i : V) + c (Fin.last n) • v) = 0 := by
            rw [hc, map_zero]
          rw [map_add, map_sum, map_smul, smul_eq_mul] at h_apply_φ
          have h_sum_zero : ∑ i : Fin n, φ (c i.castSucc • (bU i : V)) = 0 := by
            apply Finset.sum_eq_zero
            intro i _
            rw [map_smul, smul_eq_mul]
            have hmem : (bU i : V) ∈ U := (bU i).property
            rw [LinearMap.mem_ker.mp hmem, mul_zero]
          rw [h_sum_zero, zero_add] at h_apply_φ
          have h_last : c (Fin.last n) = 0 := (mul_eq_zero.mp h_apply_φ).resolve_right hv
          rw [h_last, zero_smul, add_zero] at hc
          have hc_U : ∑ i : Fin n, c i.castSucc • bU i = 0 := by
            apply Subtype.ext
            simpa using hc
          have h_init : ∀ i : Fin n, c i.castSucc = 0 :=
            Fintype.linearIndependent_iff.mp bU.linearIndependent (fun i => c i.castSucc) hc_U
          intro j
          refine Fin.lastCases ?_ ?_ j
          · exact h_last
          · intro i
            exact h_init i
        have h_card : Fintype.card (Fin (n + 1)) = Module.finrank F V := by
          simp [h_dim]
        let b : Module.Basis (Fin (n + 1)) F V := basisOfLinearIndependentOfCardEqFinrank hf_li h_card
        have hb_apply : ∀ i : Fin (n + 1), b i = f i := by
          intro i
          simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
        refine ⟨b, ?_⟩
        intro i j hij
        rw [LinearMap.BilinForm.toMatrix_apply, hb_apply i, hb_apply j]
        revert hij
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · intro h; exact absurd rfl h
          · intro _
            simp only [f, Fin.snoc_last, Fin.snoc_castSucc]
            rw [h_sym v (bU j').val]
            exact LinearMap.mem_ker.mp (bU j').property
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · intro _
            simp only [f, Fin.snoc_castSucc, Fin.snoc_last]
            exact LinearMap.mem_ker.mp (bU i').property
          · intro hij
            simp only [f, Fin.snoc_castSucc]
            have hne : i' ≠ j' := fun h => hij (congrArg Fin.castSucc h)
            have := hbU_diag i' j' hne
            simpa [LinearMap.BilinForm.toMatrix_apply, ρU] using this

end HelperLemmas

section MainTheorems

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/--
**(a) ⟺ (b) ⟺ (c) ⟺ (d):** For a bilinear form `ρ` on a finite-dimensional vector
space `V` over a field `F` with `(2 : F) ≠ 0`, the following are equivalent:
- (a) `ρ` is symmetric (`∀ u w, ρ u w = ρ w u`);
- (b) for every basis `b : Basis (Fin (finrank F V)) F V`, `toMatrix b ρ` is symmetric;
- (c) there exists a basis `b` such that `toMatrix b ρ` is symmetric;
- (d) there exists a basis `b` such that `toMatrix b ρ` is diagonal.
-/
theorem symm_bilin_equiv
    (h_char : (2 : F) ≠ 0)
    (ρ : LinearMap.BilinForm F V) :
    ((∀ u w : V, ρ u w = ρ w u) ↔
      (∀ b : Module.Basis (Fin (Module.finrank F V)) F V, (LinearMap.BilinForm.toMatrix b ρ).IsSymm)) ∧
    ((∀ b : Module.Basis (Fin (Module.finrank F V)) F V, (LinearMap.BilinForm.toMatrix b ρ).IsSymm) ↔
      (∃ b : Module.Basis (Fin (Module.finrank F V)) F V, (LinearMap.BilinForm.toMatrix b ρ).IsSymm)) ∧
    ((∃ b : Module.Basis (Fin (Module.finrank F V)) F V, (LinearMap.BilinForm.toMatrix b ρ).IsSymm) ↔
      (∃ b : Module.Basis (Fin (Module.finrank F V)) F V,
        ∀ i j, i ≠ j → LinearMap.BilinForm.toMatrix b ρ i j = 0)) := by
  have h_ab : (∀ u w : V, ρ u w = ρ w u) →
      (∀ b : Module.Basis (Fin (Module.finrank F V)) F V, (LinearMap.BilinForm.toMatrix b ρ).IsSymm) := by
    intro h_sym b
    ext i j
    simp [Matrix.transpose_apply, LinearMap.BilinForm.toMatrix_apply, h_sym]
  have h_bc : (∀ b : Module.Basis (Fin (Module.finrank F V)) F V, (LinearMap.BilinForm.toMatrix b ρ).IsSymm) →
      (∃ b : Module.Basis (Fin (Module.finrank F V)) F V, (LinearMap.BilinForm.toMatrix b ρ).IsSymm) := by
    intro h
    exact ⟨Module.finBasis F V, h (Module.finBasis F V)⟩
  have h_ca : (∃ b : Module.Basis (Fin (Module.finrank F V)) F V, (LinearMap.BilinForm.toMatrix b ρ).IsSymm) →
      (∀ u w : V, ρ u w = ρ w u) := by
    rintro ⟨b, hb⟩ u w
    have h_entry : ∀ i j, ρ (b i) (b j) = ρ (b j) (b i) := by
      intro i j
      have := congrFun (congrFun hb i) j
      simpa [Matrix.transpose_apply, LinearMap.BilinForm.toMatrix_apply] using this.symm
    conv_lhs => rw [← b.sum_repr u, ← b.sum_repr w]
    conv_rhs => rw [← b.sum_repr w, ← b.sum_repr u]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [h_entry i j]
    ring
  have h_ad : (∀ u w : V, ρ u w = ρ w u) →
      (∃ b : Module.Basis (Fin (Module.finrank F V)) F V,
        ∀ i j, i ≠ j → LinearMap.BilinForm.toMatrix b ρ i j = 0) := by
    intro h_sym
    exact exists_basis_isDiag_of_isSymm h_char (Module.finrank F V) rfl ρ h_sym
  have h_dc : (∃ b : Module.Basis (Fin (Module.finrank F V)) F V,
        ∀ i j, i ≠ j → LinearMap.BilinForm.toMatrix b ρ i j = 0) →
      (∃ b : Module.Basis (Fin (Module.finrank F V)) F V, (LinearMap.BilinForm.toMatrix b ρ).IsSymm) := by
    rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.transpose_apply]
    · have h1 : LinearMap.BilinForm.toMatrix b ρ i j = 0 := hb i j hij
      have h2 : LinearMap.BilinForm.toMatrix b ρ j i = 0 := hb j i (Ne.symm hij)
      simp [Matrix.transpose_apply, h1, h2]
  exact ⟨⟨h_ab, fun h => h_ca (h_bc h)⟩,
         ⟨h_bc, fun h => h_ab (h_ca h)⟩,
         ⟨fun h => h_ad (h_ca h), h_dc⟩⟩

end MainTheorems

section NonVacuityWitness

/--
Explicit non-vacuity witness on `V = Fin 2 → ℝ`: the bilinear form
`ρ((x₁, x₂), (y₁, y₂)) = x₁ y₂ + x₂ y₁` is symmetric, nonzero, and satisfies
the hypotheses of `symm_bilin_equiv`.
-/
lemma symm_bilin_equiv_witness :
    (2 : ℝ) ≠ 0 ∧
    ∃ ρ : LinearMap.BilinForm ℝ (Fin 2 → ℝ),
      (∀ u w, ρ u w = ρ w u) ∧
      ρ ≠ 0 ∧
      (∃ b : Module.Basis (Fin (Module.finrank ℝ (Fin 2 → ℝ))) ℝ (Fin 2 → ℝ),
        ∀ i j, i ≠ j → LinearMap.BilinForm.toMatrix b ρ i j = 0) := by
  have h_char : (2 : ℝ) ≠ 0 := by norm_num
  let ρ : LinearMap.BilinForm ℝ (Fin 2 → ℝ) :=
    LinearMap.mk₂ ℝ (fun u w => u 0 * w 1 + u 1 * w 0)
      (by intro u₁ u₂ w; simp; ring)
      (by intro c u w; simp; ring)
      (by intro u w₁ w₂; simp; ring)
      (by intro c u w; simp; ring)
  have h_sym : ∀ u w : Fin 2 → ℝ, ρ u w = ρ w u := by
    intro u w
    change u 0 * w 1 + u 1 * w 0 = w 0 * u 1 + w 1 * u 0
    ring
  have h_ne : ρ ≠ 0 := by
    intro h
    have h_eval : ρ (Pi.single 0 1) (Pi.single 1 1) = 0 := by rw [h]; simp
    have h_one : ρ (Pi.single 0 1) (Pi.single 1 1) = 1 := by
      change (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) 0 * (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) 1 +
        (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) 1 * (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) 0 = 1
      simp
    rw [h_one] at h_eval
    exact one_ne_zero h_eval
  have h_diag : ∃ b : Module.Basis (Fin (Module.finrank ℝ (Fin 2 → ℝ))) ℝ (Fin 2 → ℝ),
      ∀ i j, i ≠ j → LinearMap.BilinForm.toMatrix b ρ i j = 0 := by
    have ⟨h_ab, h_bc, h_cd⟩ := symm_bilin_equiv h_char ρ
    exact h_cd.mp (h_bc.mp (h_ab.mp h_sym))
  exact ⟨h_char, ρ, h_sym, h_ne, h_diag⟩

end NonVacuityWitness

section AxiomChecks

/--
info: 'QuantBible.LinearAnalysis1.Module9.Chapter1.symm_bilin_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms symm_bilin_equiv

/--
info: 'QuantBible.LinearAnalysis1.Module9.Chapter1.symm_bilin_equiv_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms symm_bilin_equiv_witness

end AxiomChecks

end QuantBible.LinearAnalysis1.Module9.Chapter1
