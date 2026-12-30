-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.RestrictionOfShiftedOperators
import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.GeneralizedEigenspaceDecomposition

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8 - Operators on Complex Vector Spaces, Chapter 3
# Target: Theorem: Existence of Square Roots of Invertible Complex Operators
# Markdown Proof: [[Proof of Existence of Square Roots of Invertible Complex Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 8.39
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Invertibility of an operator `T : Module.End ℂ V` is expressed using Mathlib's
  canonical `IsUnit T`.
  Additional Lean-only technical typeclasses: `[AddCommGroup V]`, `[Module ℂ V]`,
  and `[FiniteDimensional ℂ V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3

open QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1
open QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2
open scoped DirectSum

-- Zone 3: Supporting Helper Lemmas
/--
Recursive coefficients `c_k ∈ ℂ` of the formal binomial series `(1 + x)^(1/2) = ∑ c_k x^k`,
defined so that the Cauchy product satisfies `∑_{i=0}^{m} c_i c_{m-i} = 1` for `m ∈ {0, 1}`
and `0` for `m ≥ 2`.
-/
private noncomputable def sqrtSeriesCoeff : ℕ → ℂ
  | 0 => 1
  | 1 => (1 : ℂ) / 2
  | m + 2 =>
    -((∑ i ∈ (Finset.Ico 1 (m + 2)).attach,
        sqrtSeriesCoeff i.1 * sqrtSeriesCoeff (m + 2 - i.1)) / 2)
termination_by n => n
decreasing_by
  · have := (Finset.mem_Ico.mp i.2).2; omega
  · have := (Finset.mem_Ico.mp i.2).1; omega

private lemma sqrtSeriesCoeff_zero : sqrtSeriesCoeff 0 = 1 := by
  rw [sqrtSeriesCoeff]

private lemma sqrtSeriesCoeff_one : sqrtSeriesCoeff 1 = (1 : ℂ) / 2 := by
  rw [sqrtSeriesCoeff]

private lemma sqrtSeriesCoeff_succ_succ (m : ℕ) :
    sqrtSeriesCoeff (m + 2) =
      -((∑ i ∈ Finset.Ico 1 (m + 2),
          sqrtSeriesCoeff i * sqrtSeriesCoeff (m + 2 - i)) / 2) := by
  rw [sqrtSeriesCoeff]
  congr 2
  exact Finset.sum_attach (Finset.Ico 1 (m + 2))
    (fun i => sqrtSeriesCoeff i * sqrtSeriesCoeff (m + 2 - i))

private lemma sqrtSeriesCoeff_cauchy_zero :
    ∑ i ∈ Finset.range 1, sqrtSeriesCoeff i * sqrtSeriesCoeff (0 - i) = 1 := by
  simp [sqrtSeriesCoeff_zero]

private lemma sqrtSeriesCoeff_cauchy_one :
    ∑ i ∈ Finset.range 2, sqrtSeriesCoeff i * sqrtSeriesCoeff (1 - i) = 1 := by
  norm_num [Finset.sum_range_succ, sqrtSeriesCoeff_zero, sqrtSeriesCoeff_one]

private lemma sqrtSeriesCoeff_cauchy_succ_succ (m : ℕ) :
    ∑ i ∈ Finset.range (m + 3),
      sqrtSeriesCoeff i * sqrtSeriesCoeff (m + 2 - i) = 0 := by
  rw [Finset.sum_range_succ]
  have h0 : Finset.range (m + 2) = insert 0 (Finset.Ico 1 (m + 2)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [h0, Finset.sum_insert (by simp)]
  simp only [Nat.sub_self, tsub_zero]
  rw [sqrtSeriesCoeff_zero, one_mul, mul_one, sqrtSeriesCoeff_succ_succ]
  ring

/--
If `M` is a nilpotent endomorphism of a complex vector space `W`, then `1 + M`
admits a square root `U : Module.End ℂ W` with `U ^ 2 = 1 + M`.
-/
private lemma exists_sqrt_one_add_nilpotent
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (M : Module.End ℂ W) (hM : IsNilpotent M) :
    ∃ U : Module.End ℂ W, U ^ 2 = 1 + M := by
  obtain ⟨r, hr⟩ := hM
  have hpow_zero : ∀ k : ℕ, r ≤ k → M ^ k = 0 := by
    intro k hk
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, hr, zero_mul]
  let U : Module.End ℂ W :=
    ∑ k ∈ Finset.range r, sqrtSeriesCoeff k • M ^ k
  refine ⟨U, ?_⟩
  rw [sq]
  change (∑ i ∈ Finset.range r, sqrtSeriesCoeff i • M ^ i) *
      (∑ j ∈ Finset.range r, sqrtSeriesCoeff j • M ^ j) = 1 + M
  rw [Finset.sum_mul_sum]
  have hsimp :
      ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range r,
          (sqrtSeriesCoeff i • M ^ i) * (sqrtSeriesCoeff j • M ^ j) =
        ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range r,
          (sqrtSeriesCoeff i * sqrtSeriesCoeff j) • M ^ (i + j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, ← pow_add]
  rw [hsimp]
  -- Reindex the double sum by `m = i + j` and drop terms with `m ≥ r`.
  have hreindex :
      ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range r,
          (sqrtSeriesCoeff i * sqrtSeriesCoeff j) • M ^ (i + j) =
        ∑ m ∈ Finset.range r,
          (∑ i ∈ Finset.range (m + 1),
            sqrtSeriesCoeff i * sqrtSeriesCoeff (m - i)) • M ^ m := by
    calc
      ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range r,
          (sqrtSeriesCoeff i * sqrtSeriesCoeff j) • M ^ (i + j)
          = ∑ p ∈ Finset.range r ×ˢ Finset.range r,
              (sqrtSeriesCoeff p.1 * sqrtSeriesCoeff p.2) • M ^ (p.1 + p.2) := by
            rw [Finset.sum_product]
      _ = ∑ p ∈ (Finset.range r ×ˢ Finset.range r).filter (fun p => p.1 + p.2 < r),
            (sqrtSeriesCoeff p.1 * sqrtSeriesCoeff p.2) • M ^ (p.1 + p.2) := by
            symm
            refine Finset.sum_filter_of_ne fun p _ hne => ?_
            by_contra hlt
            push Not at hlt
            exact hne (by rw [hpow_zero (p.1 + p.2) hlt, smul_zero])
      _ = ∑ m ∈ Finset.range r,
            ∑ i ∈ Finset.range (m + 1),
              (sqrtSeriesCoeff i * sqrtSeriesCoeff (m - i)) • M ^ m := by
            rw [← Finset.sum_fiberwise_of_maps_to
              (g := fun p : ℕ × ℕ => p.1 + p.2)
              (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)]
            refine Finset.sum_congr rfl fun m hm => ?_
            have hm_lt : m < r := Finset.mem_range.mp hm
            refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
            · intro p hp
              have hsum : p.1 + p.2 = m := (Finset.mem_filter.mp hp).2
              exact Finset.mem_range.mpr (by omega)
            · intro p1 hp1 p2 hp2 h1
              have hs1 : p1.1 + p1.2 = m := (Finset.mem_filter.mp hp1).2
              have hs2 : p2.1 + p2.2 = m := (Finset.mem_filter.mp hp2).2
              ext
              · exact h1
              · omega
            · intro i hi
              have hi_lt : i < m + 1 := Finset.mem_range.mp hi
              refine ⟨(i, m - i), ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
              omega
            · intro p hp
              have hsum : p.1 + p.2 = m := (Finset.mem_filter.mp hp).2
              have hsub : m - p.1 = p.2 := by omega
              rw [hsub, hsum]
      _ = ∑ m ∈ Finset.range r,
            (∑ i ∈ Finset.range (m + 1),
              sqrtSeriesCoeff i * sqrtSeriesCoeff (m - i)) • M ^ m := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_smul]
  rw [hreindex]
  match r with
  | 0 =>
    have h10 : (1 : Module.End ℂ W) = 0 := by simpa using hr
    have hM0 : M = 0 := by
      calc M = 1 * M := (one_mul M).symm
        _ = 0 * M := by rw [h10]
        _ = 0 := zero_mul M
    simp [h10, hM0]
  | 1 =>
    have hM0 : M = 0 := by simpa using hr
    simp [sqrtSeriesCoeff_zero, hM0]
  | r' + 2 =>
    have hsplit : Finset.range (r' + 2) =
        insert 0 (insert 1 (Finset.Ico 2 (r' + 2))) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hrest :
        ∑ m ∈ Finset.Ico 2 (r' + 2),
          (∑ i ∈ Finset.range (m + 1),
            sqrtSeriesCoeff i * sqrtSeriesCoeff (m - i)) • M ^ m = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm2
      have hcz := sqrtSeriesCoeff_cauchy_succ_succ k
      have hk : k + 2 = 2 + k := Nat.add_comm k 2
      rw [← hk, hcz, zero_smul]
    rw [hrest, add_zero, sqrtSeriesCoeff_cauchy_zero, sqrtSeriesCoeff_cauchy_one]
    simp

-- Zone 4: Primary Target Theorem
/--
Every invertible linear operator `T` on a finite-dimensional complex vector space `V`
admits an invertible square root: there exists `R : Module.End ℂ V` such that
`IsUnit R` and `R ^ 2 = T`.
-/
theorem exists_square_root_of_invertible_operator
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) (hT : IsUnit T) :
    ∃ R : Module.End ℂ V, IsUnit R ∧ R ^ 2 = T := by
  classical
  obtain ⟨s, h_eig_mem, ⟨h_indep, h_sup⟩, h_props, _⟩ :=
    generalized_eigenspace_decomposition T
  -- Every eigenvalue of an invertible operator is nonzero.
  have h_lam_ne_zero : ∀ lam : s, (lam : ℂ) ≠ 0 := by
    intro lam hzero
    have h_eig : T.HasEigenvalue (lam : ℂ) := (h_eig_mem (lam : ℂ)).mp lam.property
    rw [hzero, Module.End.hasEigenvalue_iff] at h_eig
    apply h_eig
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [Module.End.mem_eigenspace_iff, zero_smul] at hv
    obtain ⟨u, hu⟩ := hT
    have h_inv : (↑u⁻¹ : Module.End ℂ V) (T v) = v := by
      rw [← hu]
      change ((↑u⁻¹ * ↑u : Module.End ℂ V) v) = v
      simp
    rw [hv, map_zero] at h_inv
    exact h_inv.symm
  -- Subspace `T`-invariance gives a well-defined restriction `T_lam` on each block.
  let T_mapsTo : ∀ lam : s,
      Set.MapsTo T (T.maxGenEigenspace (lam : ℂ)) (T.maxGenEigenspace (lam : ℂ)) :=
    fun lam v hv => (h_props lam.val lam.property).2.1 v hv
  let T_lam : ∀ lam : s, Module.End ℂ (T.maxGenEigenspace (lam : ℂ)) :=
    fun lam => T.restrict (T_mapsTo lam)
  -- Construct a square root `R_lam` on each generalized eigenspace.
  have h_block_sqrt : ∀ lam : s,
      ∃ Rl : Module.End ℂ (T.maxGenEigenspace (lam : ℂ)), Rl ^ 2 = T_lam lam := by
    intro lam
    let N : Module.End ℂ (T.maxGenEigenspace (lam : ℂ)) :=
      (T - (lam : ℂ) • (1 : Module.End ℂ V)).restrict
        (shifted_mapsTo_maxGenEigenspace T lam lam)
    have hN_nil : IsNilpotent N := (h_props lam.val lam.property).2.2.1
    have hM_nil : IsNilpotent ((lam : ℂ)⁻¹ • N) := by
      obtain ⟨r, hr⟩ := hN_nil
      refine ⟨r, ?_⟩
      rw [smul_pow, hr, smul_zero]
    obtain ⟨U, hU⟩ := exists_sqrt_one_add_nilpotent ((lam : ℂ)⁻¹ • N) hM_nil
    obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq (lam : ℂ) (by norm_num : 0 < 2)
    refine ⟨ω • U, ?_⟩
    rw [smul_pow, hω, hU, smul_add, smul_smul,
      mul_inv_cancel₀ (h_lam_ne_zero lam), one_smul]
    ext v
    change (lam : ℂ) • (v : V) + (T (v : V) - (lam : ℂ) • (v : V)) = T (v : V)
    abel
  choose R_lam hR_lam using h_block_sqrt
  -- Assemble the block operator on `V` via the internal direct-sum equivalence.
  have h_internal :
      Function.Bijective (DirectSum.coeLinearMap (fun lam : s => T.maxGenEigenspace (lam : ℂ))) := by
    constructor
    · intro f g hfg
      have hsub : DirectSum.coeLinearMap (fun lam : s => T.maxGenEigenspace (lam : ℂ)) (f - g) = 0 := by
        rw [map_sub, hfg, sub_self]
      have hzero : f - g = 0 := by
        ext lam
        have h_disj := iSupIndep_def.mp h_indep lam
        have h_sum : ∑ x : s, ((f - g) x : V) = 0 := by
          simpa [DirectSum.coeLinearMap_eq_dfinsuppSum] using hsub
        have h_eq : ((f - g) lam : V) = -∑ x ∈ Finset.univ.erase lam, ((f - g) x : V) := by
          rw [← Finset.add_sum_erase Finset.univ (fun x => ((f - g) x : V)) (Finset.mem_univ lam)] at h_sum
          exact eq_neg_of_add_eq_zero_left h_sum
        have h_mem_sup : ((f - g) lam : V) ∈ ⨆ (y : s) (_ : y ≠ lam), T.maxGenEigenspace (y : ℂ) := by
          rw [h_eq]
          apply Submodule.neg_mem
          apply Submodule.sum_mem
          intro y hy
          have h_ne : y ≠ lam := (Finset.mem_erase.mp hy).1
          exact Submodule.mem_iSup_of_mem y (Submodule.mem_iSup_of_mem h_ne ((f - g) y).property)
        have h_val : ((f - g) lam : V) = 0 :=
          (Submodule.mem_bot ℂ).mp (h_disj.le_bot ⟨((f - g) lam).property, h_mem_sup⟩)
        exact by simpa using h_val
      exact sub_eq_zero.mp hzero
    · intro v
      have hv : v ∈ ⨆ lam : s, T.maxGenEigenspace (lam : ℂ) := by rw [h_sup]; trivial
      have hrange : LinearMap.range
          (DirectSum.coeLinearMap (fun lam : s => T.maxGenEigenspace (lam : ℂ))) =
          ⨆ lam : s, T.maxGenEigenspace (lam : ℂ) := by
        apply le_antisymm
        · rintro _ ⟨f, rfl⟩
          rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum_eq_sum_fintype]
          · apply Submodule.sum_mem
            intro lam _
            exact Submodule.mem_iSup_of_mem lam (f lam).property
          · intro; rfl
        · apply iSup_le
          intro lam x hx
          exact ⟨DirectSum.lof ℂ s (fun i : s => T.maxGenEigenspace (i : ℂ)) lam ⟨x, hx⟩, by
            simp [DirectSum.coeLinearMap_of]⟩
      rw [← hrange] at hv
      exact hv
  let e : (⨁ lam : s, T.maxGenEigenspace (lam : ℂ)) ≃ₗ[ℂ] V :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap _) h_internal
  let R_ds : Module.End ℂ (⨁ lam : s, T.maxGenEigenspace (lam : ℂ)) :=
    DirectSum.lmap R_lam
  let T_ds : Module.End ℂ (⨁ lam : s, T.maxGenEigenspace (lam : ℂ)) :=
    DirectSum.lmap T_lam
  let R : Module.End ℂ V := e.toLinearMap ∘ₗ R_ds ∘ₗ e.symm.toLinearMap
  have hR_ds_sq : R_ds ∘ₗ R_ds = T_ds := by
    ext lam v
    simp [R_ds, T_ds, ← hR_lam lam, sq]
  have hT_ds_conj : e.toLinearMap ∘ₗ T_ds = T ∘ₗ e.toLinearMap := by
    ext lam v
    simp [e, T_ds, T_lam]
    rfl
  have hR_sq : R ^ 2 = T := by
    change R ∘ₗ R = T
    calc
      R ∘ₗ R
          = e.toLinearMap ∘ₗ R_ds ∘ₗ (e.symm.toLinearMap ∘ₗ e.toLinearMap) ∘ₗ
              R_ds ∘ₗ e.symm.toLinearMap := by
            simp [R, LinearMap.comp_assoc]
      _ = e.toLinearMap ∘ₗ (R_ds ∘ₗ R_ds) ∘ₗ e.symm.toLinearMap := by
            have : e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id := by
              ext x; simp
            rw [this]
            simp [LinearMap.comp_assoc]
      _ = (e.toLinearMap ∘ₗ T_ds) ∘ₗ e.symm.toLinearMap := by
            rw [hR_ds_sq]
            simp [LinearMap.comp_assoc]
      _ = T ∘ₗ (e.toLinearMap ∘ₗ e.symm.toLinearMap) := by
            rw [hT_ds_conj]
            simp [LinearMap.comp_assoc]
      _ = T := by
            have : e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id := by
              ext x; simp
            rw [this, LinearMap.comp_id]
  -- Invertibility of `R` follows from `R ^ 2 = T` and invertibility of `T`.
  have hR_unit : IsUnit R := by
    obtain ⟨u, hu⟩ := hT
    have h_comm : R * (↑u⁻¹ : Module.End ℂ V) = (↑u⁻¹ : Module.End ℂ V) * R := by
      calc
        R * ↑u⁻¹ = (↑u⁻¹ * ↑u) * (R * ↑u⁻¹) := by simp [Units.inv_mul]
        _ = ↑u⁻¹ * (T * (R * ↑u⁻¹)) := by rw [hu]; simp [mul_assoc]
        _ = ↑u⁻¹ * (R ^ 2 * (R * ↑u⁻¹)) := by rw [hR_sq]
        _ = ↑u⁻¹ * (R * (R ^ 2 * ↑u⁻¹)) := by simp [sq, mul_assoc]
        _ = ↑u⁻¹ * (R * (T * ↑u⁻¹)) := by rw [hR_sq]
        _ = ↑u⁻¹ * (R * (↑u * ↑u⁻¹)) := by rw [hu]
        _ = ↑u⁻¹ * R := by simp [Units.mul_inv]
    refine isUnit_iff_exists.mpr ⟨R * (↑u⁻¹ : Module.End ℂ V), ?_, ?_⟩
    · calc
        R * (R * ↑u⁻¹) = R ^ 2 * ↑u⁻¹ := by rw [← mul_assoc, sq]
        _ = T * ↑u⁻¹ := by rw [hR_sq]
        _ = ↑u * ↑u⁻¹ := by rw [← hu]
        _ = 1 := Units.mul_inv u
    · calc
        (R * ↑u⁻¹) * R = (↑u⁻¹ * R) * R := by rw [h_comm]
        _ = ↑u⁻¹ * R ^ 2 := by rw [mul_assoc, ← sq]
        _ = ↑u⁻¹ * T := by rw [hR_sq]
        _ = ↑u⁻¹ * ↑u := by rw [← hu]
        _ = 1 := Units.inv_mul u
  exact ⟨R, hR_unit, hR_sq⟩

-- Zone 5: Non-Vacuity Witness (Constructive Concrete Instantiation)
/--
Non-degenerate, non-diagonalizable concrete witness on `ℂ²`:
`T(z₀, z₁) = (4 z₀ + z₁, 4 z₁)` is invertible and `R(z₀, z₁) = (2 z₀ + (1/4) z₁, 2 z₁)`
is an invertible square root satisfying `R ^ 2 = T`.
-/
lemma exists_square_root_of_invertible_operator_witness :
    ∃ (T R : Module.End ℂ (Fin 2 → ℂ)),
      IsUnit T ∧ IsUnit R ∧ R ^ 2 = T := by
  let T : Module.End ℂ (Fin 2 → ℂ) :=
    { toFun := fun z => ![4 * z 0 + z 1, 4 * z 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  let Tinv : Module.End ℂ (Fin 2 → ℂ) :=
    { toFun := fun z => ![z 0 / 4 - z 1 / 16, z 1 / 4]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  let R : Module.End ℂ (Fin 2 → ℂ) :=
    { toFun := fun z => ![2 * z 0 + z 1 / 4, 2 * z 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  let Rinv : Module.End ℂ (Fin 2 → ℂ) :=
    { toFun := fun z => ![z 0 / 2 - z 1 / 16, z 1 / 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  have hT : IsUnit T := by
    refine isUnit_iff_exists.mpr ⟨Tinv, ?_, ?_⟩
    · ext z i; fin_cases i <;> simp [T, Tinv] <;> ring
    · ext z i; fin_cases i <;> simp [T, Tinv] <;> ring
  have hR : IsUnit R := by
    refine isUnit_iff_exists.mpr ⟨Rinv, ?_, ?_⟩
    · ext z i; fin_cases i <;> simp [R, Rinv] <;> ring
    · ext z i; fin_cases i <;> simp [R, Rinv] <;> ring
  have hsq : R ^ 2 = T := by
    ext z i; fin_cases i <;> simp [sq, R, T] <;> ring
  exact ⟨T, R, hT, hR, hsq⟩

-- Zone 6: Guarded Axiom Audit
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.exists_square_root_of_invertible_operator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_square_root_of_invertible_operator

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3
