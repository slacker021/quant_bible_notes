-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.DivisibilityCharacterizationOfAnnihilatingPolynomials
import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.ExistenceUniquenessAndDegreeBoundOfTheMinimalPolynomial

/-!
# Volume: Linear Analysis 1
# Chapter: Module 5 - Eigenvalues and Eigenvectors, Chapter 2 - The Minimal Polynomial
# Target: Theorem: Rank-Tight Degree Bound and Two-Dimensional Minimal Polynomial
# Markdown Proof: [[Proof of Rank-Tight Degree Bound and Two-Dimensional Minimal Polynomial]]
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 over an
  arbitrary field `F` and finite-dimensional vector space `V` over `F`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`,
  `[FiniteDimensional F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter2

open Polynomial

-- Zone 4: Private Helper Lemma (Restriction Polynomial Evaluation)
/--
Evaluating a polynomial at a restricted operator `T.restrict hU` agrees with
evaluating the same polynomial at `T` on vectors in `U`.
-/
private lemma aeval_restrict_apply
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V)
    (U : Submodule F V)
    (hU : ∀ u ∈ U, T u ∈ U)
    (q : Polynomial F)
    (u : U) :
    ((Polynomial.aeval (T.restrict hU) q) u : V) = (Polynomial.aeval T q) (u : V) := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    simp [map_add, hp₁, hp₂]
  | monomial n a =>
    have h_pow : ∀ k : ℕ, (((T.restrict hU) ^ k) u : V) = (T ^ k) (u : V) := by
      intro k
      induction k with
      | zero => simp
      | succ k hk =>
        rw [pow_succ', pow_succ']
        have : ((T.restrict hU) (((T.restrict hU) ^ k) u) : V) =
            T (((T.restrict hU) ^ k) u : V) := rfl
        change ((T.restrict hU) (((T.restrict hU) ^ k) u) : V) =
          T ((T ^ k) (u : V))
        rw [this, hk]
    simp [Polynomial.aeval_monomial, h_pow]

-- Zone 5: Primary Target Theorems
/--
Part 1 (Rank-Tight Bound): For any linear operator `T` on a finite-dimensional
vector space `V` over a field `F`, its minimal polynomial `pT` satisfies
`pT.natDegree ≤ 1 + Module.finrank F (LinearMap.range T)`.
-/
theorem rank_tight_degree_bound
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : Module.End F V)
    (pT : Polynomial F)
    (hp : IsMinimalPoly T pT) :
    pT.natDegree ≤ 1 + Module.finrank F (LinearMap.range T) := by
  let U : Submodule F V := LinearMap.range T
  have hU : ∀ u ∈ U, T u ∈ U := fun u _ => LinearMap.mem_range_self T u
  let TU : Module.End F U := T.restrict hU
  let q : Polynomial F := minpoly F TU
  have h_int : IsIntegral F TU :=
    ⟨TU.charpoly, TU.charpoly_monic, LinearMap.aeval_self_charpoly TU⟩
  have hq_monic : q.Monic := minpoly.monic h_int
  have hq_ann : Polynomial.aeval TU q = 0 := minpoly.aeval F TU
  have hq_deg : q.natDegree ≤ Module.finrank F U := by
    calc
      q.natDegree ≤ TU.charpoly.natDegree :=
        Polynomial.natDegree_le_natDegree
          (minpoly.min F TU TU.charpoly_monic (LinearMap.aeval_self_charpoly TU))
      _ = Module.finrank F U := LinearMap.charpoly_natDegree TU
  let r : Polynomial F := X * q
  have hr_ann : Polynomial.aeval T r = 0 := by
    ext v
    change (Polynomial.aeval T (X * q)) v = 0
    rw [mul_comm X q, map_mul, Polynomial.aeval_X]
    change (Polynomial.aeval T q) (T v) = 0
    have hv_mem : T v ∈ U := LinearMap.mem_range_self T v
    let u : U := ⟨T v, hv_mem⟩
    have h_eq := aeval_restrict_apply T U hU q u
    rw [hq_ann] at h_eq
    simpa [u] using h_eq.symm
  have h_dvd : pT ∣ r :=
    (divisibility_characterization_of_annihilating_polynomials T pT r hp.1 hp.2.1 hp.2.2).mp hr_ann
  have hr_ne : r ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hq_monic.ne_zero
  calc
    pT.natDegree ≤ r.natDegree := Polynomial.natDegree_le_of_dvd h_dvd hr_ne
    _ = (X : Polynomial F).natDegree + q.natDegree :=
        Polynomial.natDegree_mul Polynomial.X_ne_zero hq_monic.ne_zero
    _ = 1 + q.natDegree := by rw [Polynomial.natDegree_X]
    _ ≤ 1 + Module.finrank F U := Nat.add_le_add_left hq_deg 1

/--
Part 2 (Two-Dimensional Annihilator and Explicit Minimal Polynomial):
If `dim V = 2` and `T` has matrix `[[a, c], [b, d]]` with respect to a basis `v` of `V`,
then `q(z) = z² - (a + d)z + (ad - bc)` annihilates `T`. Moreover, if `b = c = 0` and
`a = d` then `pT(z) = z - a`; otherwise `pT(z) = q(z)`.
-/
theorem two_dim_minimal_polynomial
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : Module.End F V)
    (v : Module.Basis (Fin 2) F V)
    (a b c d : F)
    (hTv0 : T (v 0) = a • v 0 + b • v 1)
    (hTv1 : T (v 1) = c • v 0 + d • v 1)
    (pT : Polynomial F)
    (hp : IsMinimalPoly T pT) :
    let q : Polynomial F := X ^ 2 - C (a + d) * X + C (a * d - b * c)
    Polynomial.aeval T q = 0 ∧
      ((b = 0 ∧ c = 0 ∧ a = d) → pT = X - C a) ∧
      (¬ (b = 0 ∧ c = 0 ∧ a = d) → pT = q) := by
  intro q
  have hT2v0 : (T ^ 2) (v 0) = (a ^ 2 + b * c) • v 0 + (b * (a + d)) • v 1 := by
    rw [pow_two, mul_apply_eq_comp, hTv0, map_add, map_smul, map_smul, hTv0, hTv1]
    simp only [smul_add, smul_smul]
    rw [add_add_add_comm, ← add_smul, ← add_smul]
    congr 2 <;> ring
  have hT2v1 : (T ^ 2) (v 1) = (c * (a + d)) • v 0 + (b * c + d ^ 2) • v 1 := by
    rw [pow_two, mul_apply_eq_comp, hTv1, map_add, map_smul, map_smul, hTv0, hTv1]
    simp only [smul_add, smul_smul]
    rw [add_add_add_comm, ← add_smul, ← add_smul]
    congr 2 <;> ring
  have hq_ann : Polynomial.aeval T q = 0 := by
    have hq_op : Polynomial.aeval T q =
        T ^ 2 - (a + d) • T + (a * d - b * c) • (1 : Module.End F V) := by
      simp only [q, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X,
        Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      ext x
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.mul_apply, Module.End.one_apply]
      module
    apply v.ext
    intro i
    fin_cases i
    · change (Polynomial.aeval T q) (v 0) = 0
      rw [hq_op]
      change (T ^ 2) (v 0) - (a + d) • T (v 0) + (a * d - b * c) • v 0 = 0
      rw [hT2v0, hTv0]
      simp only [smul_add, smul_smul]
      module
    · change (Polynomial.aeval T q) (v 1) = 0
      rw [hq_op]
      change (T ^ 2) (v 1) - (a + d) • T (v 1) + (a * d - b * c) • v 1 = 0
      rw [hT2v1, hTv1]
      simp only [smul_add, smul_smul]
      module
  have hq_monic : q.Monic := by
    have h1 : (X ^ 2 - C (a + d) * X + C (a * d - b * c) : Polynomial F) =
        X ^ 2 + (-(C (a + d) * X) + C (a * d - b * c)) := by ring
    change (X ^ 2 - C (a + d) * X + C (a * d - b * c) : Polynomial F).Monic
    rw [h1]
    apply Polynomial.monic_X_pow_add
    have h_lt1 : (-(C (a + d) * X) : Polynomial F).degree < (2 : WithBot ℕ) := by
      rw [Polynomial.degree_neg]
      calc
        (C (a + d) * X).degree ≤ (C (a + d)).degree + (X : Polynomial F).degree :=
          Polynomial.degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (le_of_eq Polynomial.degree_X)
        _ < (2 : WithBot ℕ) := by norm_num
    have h_lt2 : (C (a * d - b * c) : Polynomial F).degree < (2 : WithBot ℕ) :=
      lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt h_lt1 h_lt2)
  have hq_natdeg : q.natDegree = 2 := by
    have h1 : (X ^ 2 - C (a + d) * X + C (a * d - b * c) : Polynomial F) =
        X ^ 2 + (-(C (a + d) * X) + C (a * d - b * c)) := by ring
    change (X ^ 2 - C (a + d) * X + C (a * d - b * c) : Polynomial F).natDegree = 2
    rw [h1, Polynomial.natDegree_add_eq_left_of_degree_lt]
    · exact Polynomial.natDegree_X_pow 2
    · rw [Polynomial.degree_X_pow]
      have h_lt1 : (-(C (a + d) * X) : Polynomial F).degree < (2 : WithBot ℕ) := by
        rw [Polynomial.degree_neg]
        calc
          (C (a + d) * X).degree ≤ (C (a + d)).degree + (X : Polynomial F).degree :=
            Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (le_of_eq Polynomial.degree_X)
          _ < (2 : WithBot ℕ) := by norm_num
      have h_lt2 : (C (a * d - b * c) : Polynomial F).degree < (2 : WithBot ℕ) :=
        lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
      exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt h_lt1 h_lt2)
  have hp_pos : 1 ≤ pT.natDegree := by
    by_contra hlt
    have h0 : pT.natDegree = 0 := by omega
    have hp1 : pT = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp.1 h0
    have h1_zero : (1 : Module.End F V) = 0 := by
      have := hp.2.1
      rw [hp1, map_one] at this
      exact this
    have hv0_zero : v 0 = 0 := by
      have := congrArg (fun f : Module.End F V => f (v 0)) h1_zero
      simpa using this
    exact v.ne_zero 0 hv0_zero
  have h_dvd_q : pT ∣ q :=
    (divisibility_characterization_of_annihilating_polynomials T pT q hp.1 hp.2.1 hp.2.2).mp hq_ann
  refine ⟨hq_ann, ?_, ?_⟩
  · rintro ⟨hb, hc, had⟩
    subst hb hc had
    have hlin_ann : Polynomial.aeval T (X - C a) = 0 := by
      apply v.ext
      intro i
      fin_cases i
      · simp [Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, hTv0]
      · simp [Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, hTv1]
    have h_dvd_lin : pT ∣ (X - C a) :=
      (divisibility_characterization_of_annihilating_polynomials
        T pT (X - C a) hp.1 hp.2.1 hp.2.2).mp hlin_ann
    have hlin_monic : (X - C a).Monic := Polynomial.monic_X_sub_C a
    have hdeg_le : pT.natDegree ≤ 1 := by
      calc
        pT.natDegree ≤ (X - C a).natDegree :=
          Polynomial.natDegree_le_of_dvd h_dvd_lin hlin_monic.ne_zero
        _ = 1 := Polynomial.natDegree_X_sub_C a
    have hdeg_eq : pT.natDegree = 1 := le_antisymm hdeg_le hp_pos
    rcases h_dvd_lin with ⟨s, hs⟩
    have hs_monic : s.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hs
      rw [hlin_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hp.1.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hs_deg : s.natDegree = 0 := by
      have hd := congrArg Polynomial.natDegree hs
      rw [Polynomial.natDegree_X_sub_C,
          Polynomial.natDegree_mul hp.1.ne_zero hs_monic.ne_zero, hdeg_eq] at hd
      omega
    have hs1 : s = 1 := Polynomial.eq_one_of_monic_natDegree_zero hs_monic hs_deg
    rw [hs1, mul_one] at hs
    exact hs.symm
  · intro hnot
    have hp_deg_le : pT.natDegree ≤ 2 := by
      calc
        pT.natDegree ≤ q.natDegree := Polynomial.natDegree_le_of_dvd h_dvd_q hq_monic.ne_zero
        _ = 2 := hq_natdeg
    have hp_deg_ne_1 : pT.natDegree ≠ 1 := by
      intro hp1
      have hcoeff1 : pT.coeff 1 = 1 := by
        have hlc : pT.leadingCoeff = 1 := hp.1.leadingCoeff
        rwa [Polynomial.leadingCoeff, hp1] at hlc
      let lam : F := -pT.coeff 0
      have hp_eq_lin : pT = X - C lam := by
        ext n
        cases n with
        | zero => simp [lam]
        | succ n =>
          cases n with
          | zero => simp [hcoeff1]
          | succ n =>
            have h0 : pT.coeff (n + 2) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp [h0, Polynomial.coeff_X]
      have hT_eq : T = lam • (1 : Module.End F V) := by
        have h_ann := hp.2.1
        rw [hp_eq_lin, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
            Algebra.algebraMap_eq_smul_one] at h_ann
        exact sub_eq_zero.mp h_ann
      have hv0_eq : a • v 0 + b • v 1 = lam • v 0 + (0 : F) • v 1 := by
        rw [← hTv0, hT_eq]
        simp
      have hv1_eq : c • v 0 + d • v 1 = (0 : F) • v 0 + lam • v 1 := by
        rw [← hTv1, hT_eq]
        simp
      have ha_eq : a = lam := by
        have := congrArg (fun x => v.repr x 0) hv0_eq
        simpa [map_add, map_smul] using this
      have hb_eq : b = 0 := by
        have := congrArg (fun x => v.repr x 1) hv0_eq
        simpa [map_add, map_smul] using this
      have hc_eq : c = 0 := by
        have := congrArg (fun x => v.repr x 0) hv1_eq
        simpa [map_add, map_smul] using this
      have hd_eq : d = lam := by
        have := congrArg (fun x => v.repr x 1) hv1_eq
        simpa [map_add, map_smul] using this
      exact hnot ⟨hb_eq, hc_eq, ha_eq.trans hd_eq.symm⟩
    have hp_deg_eq : pT.natDegree = 2 := by omega
    rcases h_dvd_q with ⟨s, hs⟩
    have hs_monic : s.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hs
      rw [hq_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hp.1.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hs_deg : s.natDegree = 0 := by
      have hd := congrArg Polynomial.natDegree hs
      rw [hq_natdeg, Polynomial.natDegree_mul hp.1.ne_zero hs_monic.ne_zero, hp_deg_eq] at hd
      omega
    have hs1 : s = 1 := Polynomial.eq_one_of_monic_natDegree_zero hs_monic hs_deg
    rw [hs1, mul_one] at hs
    exact hs.symm

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Explicit non-degenerate witness on `Fin 2 → ℝ` with `T(x₀, x₁) = (x₀ + x₁, 0)`,
whose range has dimension `1`, matrix is `[[1, 1], [0, 0]]`, and minimal polynomial
is `pT(z) = z² - z` of degree `2`.
-/
lemma rank_tight_degree_bound_and_two_dim_minimal_polynomial_witness :
    ∃ (T : Module.End ℝ (Fin 2 → ℝ)) (pT : Polynomial ℝ),
      IsMinimalPoly T pT ∧
      Module.finrank ℝ (LinearMap.range T) = 1 ∧
      pT.natDegree = 2 ∧
      pT.natDegree ≤ 1 + Module.finrank ℝ (LinearMap.range T) ∧
      pT = X ^ 2 - X ∧
      T ≠ 0 := by
  let T : Module.End ℝ (Fin 2 → ℝ) :=
    { toFun := fun x i => if i = 0 then x 0 + x 1 else 0
      map_add' := fun x y => by
        funext i; fin_cases i <;> simp; ring
      map_smul' := fun c x => by
        funext i; fin_cases i <;> simp; ring }
  let pT : Polynomial ℝ := X ^ 2 - X
  have hp_monic : pT.Monic := by
    change (X ^ 2 - X : Polynomial ℝ).Monic
    rw [sub_eq_add_neg]
    apply Polynomial.monic_X_pow_add
    rw [Polynomial.degree_neg, Polynomial.degree_X]
    norm_num
  have hp_ann : Polynomial.aeval T pT = 0 := by
    ext x i
    fin_cases i
    · simp [pT, T, pow_two, mul_apply_eq_comp, map_sub, Polynomial.aeval_X]
    · simp [pT, T, pow_two, mul_apply_eq_comp, map_sub, Polynomial.aeval_X]
  have hp_deg : pT.natDegree = 2 := by
    change (X ^ 2 - X : Polynomial ℝ).natDegree = 2
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_degree_lt]
    · exact Polynomial.natDegree_X_pow 2
    · rw [Polynomial.degree_neg, Polynomial.degree_X, Polynomial.degree_X_pow]
      norm_num
  have hp_min : ∀ r : Polynomial ℝ, r.Monic → Polynomial.aeval T r = 0 →
      pT.natDegree ≤ r.natDegree := by
    intro r hrm hra
    rw [hp_deg]
    by_contra hlt
    have hr_le : r.natDegree ≤ 1 := by omega
    let v : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
    have hTv0 : T (v 0) = (1 : ℝ) • v 0 + (0 : ℝ) • v 1 := by
      funext i; fin_cases i <;> simp [T, v]
    have hTv1 : T (v 1) = (1 : ℝ) • v 0 + (0 : ℝ) • v 1 := by
      funext i; fin_cases i <;> simp [T, v]
    by_cases h0 : r.natDegree = 0
    · have hr1 : r = 1 := Polynomial.eq_one_of_monic_natDegree_zero hrm h0
      rw [hr1, map_one] at hra
      have := congrArg (fun f : Module.End ℝ (Fin 2 → ℝ) => f (v 0) 0) hra
      simp [v] at this
    · have h1 : r.natDegree = 1 := by omega
      have hcoeff1 : r.coeff 1 = 1 := by
        have hlc : r.leadingCoeff = 1 := hrm.leadingCoeff
        rwa [Polynomial.leadingCoeff, h1] at hlc
      let lam : ℝ := -r.coeff 0
      have hr_eq : r = X - C lam := by
        ext n
        cases n with
        | zero => simp [lam]
        | succ n =>
          cases n with
          | zero => simp [hcoeff1]
          | succ n =>
            have hc0 : r.coeff (n + 2) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp [hc0, Polynomial.coeff_X]
      rw [hr_eq, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
          Algebra.algebraMap_eq_smul_one] at hra
      have hT_eq : T = lam • (1 : Module.End ℝ (Fin 2 → ℝ)) := sub_eq_zero.mp hra
      have h10 := congrArg (fun f : Module.End ℝ (Fin 2 → ℝ) => f (v 1) 0) hT_eq
      simp [T, v] at h10
  have hp : IsMinimalPoly T pT := ⟨hp_monic, hp_ann, hp_min⟩
  have hrange : LinearMap.range T = Submodule.span ℝ {(Pi.single 0 (1 : ℝ) : Fin 2 → ℝ)} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨x 0 + x 1, ?_⟩
      funext i; fin_cases i <;> simp [T]
    · rw [Submodule.mem_span_singleton]
      rintro ⟨c, rfl⟩
      refine ⟨fun i => if i = 0 then c else 0, ?_⟩
      funext i; fin_cases i <;> simp [T]
  have hfinrank : Module.finrank ℝ (LinearMap.range T) = 1 := by
    rw [hrange]
    apply finrank_span_singleton
    intro h0
    have := congrFun h0 0
    simp at this
  have hbound : pT.natDegree ≤ 1 + Module.finrank ℝ (LinearMap.range T) := by
    omega
  have hT_ne : T ≠ 0 := by
    intro h0
    have := congrArg (fun f : Module.End ℝ (Fin 2 → ℝ) => f (fun _ => 1) 0) h0
    simp [T] at this
  exact ⟨T, pT, hp, hfinrank, hp_deg, hbound, rfl, hT_ne⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.rank_tight_degree_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rank_tight_degree_bound

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.two_dim_minimal_polynomial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_dim_minimal_polynomial

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.rank_tight_degree_bound_and_two_dim_minimal_polynomial_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rank_tight_degree_bound_and_two_dim_minimal_polynomial_witness

end QuantBible.LinearAnalysis1.Module5.Chapter2
