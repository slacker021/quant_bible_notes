import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Fin.VecNotation

/-!
# Unique Low-Degree Representative and Operator Algebra Dimension

Formalization of unique low-degree polynomial representatives modulo the minimal polynomial
and the dimension of the operator polynomial algebra `E_T = {q(T) : q ∈ P(F)}`.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.UniqueLowDegreeRepresentativeAndOperatorAlgebraDimension

open Polynomial

/-- The subalgebra (viewed as an `F`-submodule) of `Module.End F V` consisting of all
polynomials evaluated at `T`. -/
noncomputable def operatorPolyRange {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) : Submodule F (Module.End F V) :=
  LinearMap.range (Polynomial.aeval T : F[X] →ₐ[F] Module.End F V).toLinearMap

/-- Part 1 (Unique Low-Degree Representative): For every polynomial `q`, there exists a
unique polynomial `r` with `r.degree < (minpoly F T).degree` and `aeval T r = aeval T q`. -/
theorem existsUnique_lowDegree_rep {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (T : Module.End F V) (q : F[X]) :
    ∃! r : F[X], r.degree < (minpoly F T).degree ∧ aeval T r = aeval T q := by
  have hInt : IsIntegral F T := IsIntegral.of_finite F T
  have hMonic : (minpoly F T).Monic := minpoly.monic hInt
  -- Existence via polynomial division algorithm
  refine ⟨q %ₘ minpoly F T, ⟨Polynomial.degree_modByMonic_lt q hMonic, ?_⟩, ?_⟩
  · have hdiv : q %ₘ minpoly F T + minpoly F T * (q /ₘ minpoly F T) = q :=
      Polynomial.modByMonic_add_div q (minpoly F T)
    have heval := congrArg (aeval T) hdiv
    simp only [map_add, map_mul, minpoly.aeval, zero_mul, add_zero] at heval
    exact heval
  -- Uniqueness via divisibility characterization of annihilating polynomials
  · rintro r' ⟨hdeg, heval⟩
    have hsub_eval : aeval T (r' - q %ₘ minpoly F T) = 0 := by
      have hrem_eval : aeval T (q %ₘ minpoly F T) = aeval T q := by
        have hdiv : q %ₘ minpoly F T + minpoly F T * (q /ₘ minpoly F T) = q :=
          Polynomial.modByMonic_add_div q (minpoly F T)
        have h := congrArg (aeval T) hdiv
        simp only [map_add, map_mul, minpoly.aeval, zero_mul, add_zero] at h
        exact h
      rw [map_sub, heval, hrem_eval, sub_self]
    have hdvd : minpoly F T ∣ r' - q %ₘ minpoly F T := minpoly.dvd F T hsub_eval
    have hrem_deg : (q %ₘ minpoly F T).degree < (minpoly F T).degree :=
      Polynomial.degree_modByMonic_lt q hMonic
    have hsub_deg : (r' - q %ₘ minpoly F T).degree < (minpoly F T).degree :=
      lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hdeg hrem_deg)
    have hzero : r' - q %ₘ minpoly F T = 0 := by
      by_contra hne
      obtain ⟨h, hh⟩ := hdvd
      have hh_ne : h ≠ 0 := by
        intro h0
        apply hne
        rw [hh, h0, mul_zero]
      have hdeg_eq : (r' - q %ₘ minpoly F T).degree = (minpoly F T).degree + h.degree := by
        rw [hh, Polynomial.degree_mul]
      have hdeg_ge : (minpoly F T).degree ≤ (r' - q %ₘ minpoly F T).degree := by
        rw [hdeg_eq]
        exact le_add_of_nonneg_right (Polynomial.zero_le_degree_iff.mpr hh_ne)
      exact not_lt_of_ge hdeg_ge hsub_deg
    exact sub_eq_zero.mp hzero

/-- Part 2 (Basis and Dimension of the Operator Polynomial Algebra):
The powers `I, T, T^2, ..., T^{m-1}` (where `m = (minpoly F T).natDegree`) form an
`F`-basis of `operatorPolyRange T`, and hence `Module.finrank F (operatorPolyRange T) = m`. -/
theorem operatorPolyRange_finrank {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (T : Module.End F V) :
    Module.finrank F (operatorPolyRange T) = (minpoly F T).natDegree := by
  have hInt : IsIntegral F T := IsIntegral.of_finite F T
  have hMonic : (minpoly F T).Monic := minpoly.monic hInt
  set m := (minpoly F T).natDegree
  have hdeg_eq : (minpoly F T).degree = m := Polynomial.degree_eq_natDegree hMonic.ne_zero
  let v : Fin m → operatorPolyRange T :=
    fun i => ⟨T ^ (i : ℕ), ⟨X ^ (i : ℕ), by simp⟩⟩
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    set r : F[X] := ∑ i : Fin m, Polynomial.C (c i) * X ^ (i : ℕ)
    have hr_eval : aeval T r = 0 := by
      have hval := congrArg Subtype.val hc
      simpa [r, v, map_sum, map_mul, map_pow, aeval_X, aeval_C, Algebra.smul_def] using hval
    have hr_deg : r.degree < (minpoly F T).degree := by
      rw [hdeg_eq]
      rcases Nat.eq_zero_or_pos m with hm | hm
      · have hr0 : r = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          have hi : (i : ℕ) < 0 := by simpa [hm] using i.isLt
          exact (Nat.not_lt_zero _ hi).elim
        rw [hr0, Polynomial.degree_zero, hm]
        exact WithBot.bot_lt_coe 0
      · refine lt_of_le_of_lt (Polynomial.degree_sum_le Finset.univ _) ?_
        have hle : Finset.univ.sup (fun i : Fin m => (Polynomial.C (c i) * X ^ (i : ℕ)).degree) ≤
            ((m - 1 : ℕ) : WithBot ℕ) := by
          refine Finset.sup_le fun i _ => ?_
          calc (Polynomial.C (c i) * X ^ (i : ℕ)).degree
              ≤ (Polynomial.C (c i)).degree + (X ^ (i : ℕ)).degree := Polynomial.degree_mul_le _ _
            _ ≤ 0 + (i : ℕ) := by
                gcongr
                · exact Polynomial.degree_C_le
                · exact Polynomial.degree_X_pow_le (i : ℕ)
            _ = (i : ℕ) := zero_add _
            _ ≤ ((m - 1 : ℕ) : WithBot ℕ) :=
                WithBot.coe_le_coe.mpr (Nat.le_sub_one_of_lt i.isLt)
        exact lt_of_le_of_lt hle (WithBot.coe_lt_coe.mpr (Nat.sub_lt hm Nat.one_pos))
    have hr_zero : r = 0 :=
      (existsUnique_lowDegree_rep T 0).unique
        ⟨hr_deg, by simpa using hr_eval⟩
        ⟨by rw [Polynomial.degree_zero, hdeg_eq]; exact WithBot.bot_lt_coe m, map_zero _⟩
    intro i
    have hcoeff : r.coeff (i : ℕ) = 0 := by rw [hr_zero, Polynomial.coeff_zero]
    have hsum_coeff : r.coeff (i : ℕ) = c i := by
      simp [r, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb
        have hne : (i : ℕ) ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hsum_coeff.symm.trans hcoeff
  have hspan : ⊤ ≤ Submodule.span F (Set.range v) := by
    intro ⟨A, q, hq⟩ _
    obtain ⟨r, ⟨hr_deg, hr_eval⟩, _⟩ := existsUnique_lowDegree_rep T q
    have hr_eq : r = ∑ i : Fin m, Polynomial.C (r.coeff (i : ℕ)) * X ^ (i : ℕ) := by
      ext k
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hk : k < m
      · rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro b _ hb
          have hne : k ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hzero : r.coeff k = 0 := by
          apply Polynomial.coeff_eq_zero_of_degree_lt
          rw [hdeg_eq] at hr_deg
          exact lt_of_lt_of_le hr_deg (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hk))
        rw [hzero]
        symm
        apply Finset.sum_eq_zero
        intro b _
        have hne : k ≠ (b : ℕ) := fun h => hk (h ▸ b.isLt)
        simp [hne]
    have hmem : (⟨A, q, hq⟩ : operatorPolyRange T) =
        ∑ i : Fin m, r.coeff (i : ℕ) • v i := by
      apply Subtype.ext
      have hA : A = aeval T r := by
        rw [hr_eval]
        exact hq.symm
      simpa [v, map_sum, map_mul, map_pow, aeval_X, aeval_C, Algebra.smul_def] using
        (hA.trans (congrArg (aeval T) hr_eq))
    rw [hmem]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let B : Module.Basis (Fin m) F (operatorPolyRange T) := Module.Basis.mk hli hspan
  rw [Module.finrank_eq_card_basis B, Fintype.card_fin]

/-- Explicit non-degenerate witness on `ℚ × ℚ` with the nilpotent shift `T(x, y) = (0, x)`,
whose minimal polynomial is `X^2` (degree `2`) and where `q = X^3 + 3X + 1` has unique
low-degree representative `r = 3X + 1`. -/
lemma witness_nilpotent_shift :
    ∃ (T : Module.End ℚ (Fin 2 → ℚ)) (q r : ℚ[X]),
      r.degree < (minpoly ℚ T).degree ∧
      aeval T r = aeval T q ∧
      Module.finrank ℚ (operatorPolyRange T) = 2 := by
  let T : Module.End ℚ (Fin 2 → ℚ) :=
    { toFun := fun v => ![0, v 0]
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  have hT2 : T ^ 2 = 0 := by
    ext v i
    fin_cases i <;> simp [T, pow_two]
  have hT_ne : T ≠ 0 := by
    intro h
    have h1 := congrFun (congrArg (fun f : Module.End ℚ (Fin 2 → ℚ) => f ![1, 0]) h) 1
    simp [T] at h1
  have hmin : minpoly ℚ T = X ^ 2 := by
    symm
    apply minpoly.unique ℚ T (Polynomial.monic_X_pow 2)
    · simpa using hT2
    · intro p hp_monic hp_eval
      by_contra hlt
      push Not at hlt
      have hp_deg : p.degree < (2 : ℕ) := by
        simpa [Polynomial.degree_X_pow] using hlt
      have hp_eq : p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * X := by
        ext k
        cases k with
        | zero => simp
        | succ k =>
          cases k with
          | zero => simp
          | succ k =>
            have hc : p.coeff (k + 2) = 0 :=
              Polynomial.coeff_eq_zero_of_degree_lt
                (lt_of_lt_of_le hp_deg (WithBot.coe_le_coe.mpr (Nat.le_add_left 2 k)))
            simp [hc]
      have h0 : p.coeff 0 = 0 := by
        have := congrFun (congrArg (fun f : Module.End ℚ (Fin 2 → ℚ) => f ![1, 0]) hp_eval) 0
        rw [hp_eq] at this
        simpa [T, aeval_X, aeval_C, Algebra.smul_def] using this
      have h1 : p.coeff 1 = 0 := by
        have := congrFun (congrArg (fun f : Module.End ℚ (Fin 2 → ℚ) => f ![1, 0]) hp_eval) 1
        rw [hp_eq, h0] at this
        simpa [T, aeval_X, aeval_C, Algebra.smul_def] using this
      have hp_zero : p = 0 := by
        rw [hp_eq, h0, h1]
        simp
      exact hp_monic.ne_zero hp_zero
  refine ⟨T, X ^ 3 + 3 * X + 1, 3 * X + 1, ?_, ?_, ?_⟩
  · rw [hmin, Polynomial.degree_X_pow]
    calc (3 * X + 1 : ℚ[X]).degree
        ≤ max (3 * X : ℚ[X]).degree (1 : ℚ[X]).degree := Polynomial.degree_add_le _ _
      _ ≤ 1 := by
          apply max_le
          · calc (3 * X : ℚ[X]).degree
                ≤ (3 : ℚ[X]).degree + X.degree := Polynomial.degree_mul_le _ _
              _ ≤ 0 + 1 := by
                  gcongr
                  · exact Polynomial.degree_C_le
                  · exact Polynomial.degree_X_le
              _ = 1 := zero_add 1
          · exact le_trans Polynomial.degree_one_le (by decide)
      _ < (2 : ℕ) := by decide
  · simp only [map_add, map_mul, map_pow, aeval_X, map_one, map_ofNat]
    have hT3 : T ^ 3 = 0 := by
      calc T ^ 3 = T ^ 2 * T := by rw [pow_succ]
        _ = 0 := by rw [hT2, zero_mul]
    rw [hT3, zero_add]
  · rw [operatorPolyRange_finrank T, hmin, Polynomial.natDegree_X_pow]

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.UniqueLowDegreeRepresentativeAndOperatorAlgebraDimension.existsUnique_lowDegree_rep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms existsUnique_lowDegree_rep

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.UniqueLowDegreeRepresentativeAndOperatorAlgebraDimension.operatorPolyRange_finrank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms operatorPolyRange_finrank

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.UniqueLowDegreeRepresentativeAndOperatorAlgebraDimension.witness_nilpotent_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms witness_nilpotent_shift

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.UniqueLowDegreeRepresentativeAndOperatorAlgebraDimension
