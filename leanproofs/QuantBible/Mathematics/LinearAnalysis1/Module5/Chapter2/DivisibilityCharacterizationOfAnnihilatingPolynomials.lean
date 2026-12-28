-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Linear Analysis 1
# Chapter: Module 5 - Eigenvalues and Eigenvectors, Chapter 2 - The Minimal Polynomial
# Target: Theorem: Divisibility Characterization of Annihilating Polynomials
# Markdown Proof: [[Proof of Divisibility Characterization of Annihilating Polynomials]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Thm. 5.29
  (ISBN: 978-3-031-41025-3)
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

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Characterizes the annihilating polynomials of a linear operator `T` on a
finite-dimensional vector space `V` over a field `F` as precisely the polynomial
multiples of its minimal polynomial `pT`.
-/
theorem divisibility_characterization_of_annihilating_polynomials
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : Module.End F V)
    (pT q : Polynomial F)
    (h_monic : pT.Monic)
    (h_ann : Polynomial.aeval T pT = 0)
    (h_min : ∀ r : Polynomial F, r.Monic → Polynomial.aeval T r = 0 → pT.natDegree ≤ r.natDegree) :
    Polynomial.aeval T q = 0 ↔ pT ∣ q := by
  constructor
  · -- Forward direction: q(T) = 0 implies pT ∣ q.
    intro h_q_ann
    have h_pT_ne : pT ≠ 0 := h_monic.ne_zero
    -- Milestone 1: Apply the division algorithm for monic polynomials to q and pT.
    let s : Polynomial F := q /ₘ pT
    let r : Polynomial F := q %ₘ pT
    have h_div : r + pT * s = q := Polynomial.modByMonic_add_div q pT
    have h_deg_lt : r.degree < pT.degree := Polynomial.degree_modByMonic_lt q h_monic
    -- Milestone 2: Evaluate the division identity at T to obtain r(T) = 0.
    have h_r_ann : Polynomial.aeval T r = 0 := by
      have h_eval : Polynomial.aeval T (r + pT * s) = Polynomial.aeval T q :=
        congrArg (Polynomial.aeval T) h_div
      calc
        Polynomial.aeval T r
            = Polynomial.aeval T r + 0 := by rw [add_zero]
        _ = Polynomial.aeval T r + (0 : Module.End F V) * Polynomial.aeval T s := by
            rw [zero_mul]
        _ = Polynomial.aeval T r + Polynomial.aeval T pT * Polynomial.aeval T s := by
            rw [h_ann]
        _ = Polynomial.aeval T (r + pT * s) := by
            simp [map_add, map_mul]
        _ = Polynomial.aeval T q := h_eval
        _ = 0 := h_q_ann
    -- Milestone 3: Show r = 0 by contradiction using the minimality of pT.
    have h_r_zero : r = 0 := by
      by_contra h_r_ne
      have h_lc_ne : r.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h_r_ne
      have h_inv_ne : r.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero h_lc_ne
      let r_monic : Polynomial F := Polynomial.C r.leadingCoeff⁻¹ * r
      have h_r_monic : r_monic.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
        exact inv_mul_cancel₀ h_lc_ne
      have h_r_monic_ann : Polynomial.aeval T r_monic = 0 := by
        calc
          Polynomial.aeval T r_monic
              = Polynomial.aeval T (Polynomial.C r.leadingCoeff⁻¹) * Polynomial.aeval T r := by
                rw [map_mul]
          _ = Polynomial.aeval T (Polynomial.C r.leadingCoeff⁻¹) * 0 := by
                rw [h_r_ann]
          _ = 0 := mul_zero _
      have h_le : pT.natDegree ≤ r_monic.natDegree := h_min r_monic h_r_monic h_r_monic_ann
      have h_natdeg_eq : r_monic.natDegree = r.natDegree := by
        rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr h_inv_ne) h_r_ne,
            Polynomial.natDegree_C, zero_add]
      have h_natdeg_lt : r.natDegree < pT.natDegree := by
        rw [Polynomial.degree_eq_natDegree h_r_ne,
            Polynomial.degree_eq_natDegree h_pT_ne] at h_deg_lt
        exact Nat.cast_lt.mp h_deg_lt
      exact (not_le_of_gt h_natdeg_lt) (h_natdeg_eq ▸ h_le)
    -- Milestone 4: Substitute r = 0 to conclude pT ∣ q.
    refine ⟨s, ?_⟩
    calc
      q = r + pT * s := h_div.symm
      _ = 0 + pT * s := by rw [h_r_zero]
      _ = pT * s := zero_add _
  · -- Converse direction: pT ∣ q implies q(T) = 0.
    rintro ⟨s, rfl⟩
    calc
      Polynomial.aeval T (pT * s)
          = Polynomial.aeval T pT * Polynomial.aeval T s := by rw [map_mul]
      _ = (0 : Module.End F V) * Polynomial.aeval T s := by rw [h_ann]
      _ = 0 := zero_mul _

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of
`divisibility_characterization_of_annihilating_polynomials` are jointly
satisfiable by the non-degenerate diagonal operator `T(x₀, x₁) = (x₀, 2x₁)` on
`Fin 2 → ℝ`, with minimal polynomial `pT(z) = (z - 1)(z - 2)` and annihilating
multiple `q(z) = (z - 1)(z - 2)(z + 3)`.
-/
lemma divisibility_characterization_of_annihilating_polynomials_witness :
    ∃ (T : Module.End ℝ (Fin 2 → ℝ)) (pT q : Polynomial ℝ),
      pT.Monic ∧
      Polynomial.aeval T pT = 0 ∧
      (∀ r : Polynomial ℝ, r.Monic → Polynomial.aeval T r = 0 → pT.natDegree ≤ r.natDegree) ∧
      Polynomial.aeval T q = 0 ∧
      pT ∣ q ∧
      T ≠ 0 ∧
      q ≠ 0 := by
  let T : Module.End ℝ (Fin 2 → ℝ) :=
    { toFun := fun x i => if i = 0 then x 0 else 2 * x 1
      map_add' := fun x y => by
        funext i
        fin_cases i
        · simp
        · simp; ring
      map_smul' := fun c x => by
        funext i
        fin_cases i
        · simp
        · simp; ring }
  let pT : Polynomial ℝ := (X - 1) * (X - C (2 : ℝ))
  let q : Polynomial ℝ := pT * (X + C (3 : ℝ))
  have h_pT_monic : pT.Monic :=
    (Polynomial.monic_X_sub_C (1 : ℝ)).mul (Polynomial.monic_X_sub_C (2 : ℝ))
  have h_pT_ann : Polynomial.aeval T pT = 0 := by
    ext x i
    fin_cases i
    · simp [pT, T, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    · simp [pT, T, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; ring
  have h_pT_natdeg : pT.natDegree = 2 := by
    have h1 : (X - (1 : Polynomial ℝ)).Monic := Polynomial.monic_X_sub_C (1 : ℝ)
    have h2 : (X - C (2 : ℝ)).Monic := Polynomial.monic_X_sub_C (2 : ℝ)
    rw [Polynomial.natDegree_mul h1.ne_zero h2.ne_zero,
        show (X - (1 : Polynomial ℝ)) = X - C (1 : ℝ) by simp,
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have h_min : ∀ r : Polynomial ℝ, r.Monic → Polynomial.aeval T r = 0 →
      pT.natDegree ≤ r.natDegree := by
    intro r h_r_monic h_r_ann
    rw [h_pT_natdeg]
    -- Evaluate r(T) on the standard basis vectors to obtain roots 1 and 2 of r.
    have h_aeval_apply : ∀ (p : Polynomial ℝ) (c : ℝ) (v : Fin 2 → ℝ),
        T v = c • v → (Polynomial.aeval T p) v = (p.eval c) • v := by
      intro p c v hv
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
        simp [map_add, hp₁, hp₂, add_smul]
      | monomial n a =>
        have h_pow : ∀ k : ℕ, (T ^ k) v = c ^ k • v := by
          intro k
          induction k with
          | zero => simp
          | succ k hk =>
            rw [pow_succ, mul_apply_eq_comp, hv, map_smul, hk, smul_smul, pow_succ']
        simp [Polynomial.aeval_monomial, Polynomial.eval_monomial, h_pow, smul_smul, mul_comm]
    let e0 : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    let e1 : Fin 2 → ℝ := fun i => if i = 1 then 1 else 0
    have h_Te0 : T e0 = (1 : ℝ) • e0 := by
      funext i; fin_cases i <;> simp [T, e0]
    have h_Te1 : T e1 = (2 : ℝ) • e1 := by
      funext i; fin_cases i <;> simp [T, e1]
    have h_root1 : r.eval 1 = 0 := by
      have h0 : ((Polynomial.aeval T r) e0) 0 = 0 := by simp [h_r_ann]
      rw [h_aeval_apply r 1 e0 h_Te0] at h0
      simpa [e0] using h0
    have h_root2 : r.eval 2 = 0 := by
      have h1 : ((Polynomial.aeval T r) e1) 1 = 0 := by simp [h_r_ann]
      rw [h_aeval_apply r 2 e1 h_Te1] at h1
      simpa [e1] using h1
    have h_dvd1 : (X - C (1 : ℝ)) ∣ r := Polynomial.dvd_iff_isRoot.mpr h_root1
    have h_dvd2 : (X - C (2 : ℝ)) ∣ r := Polynomial.dvd_iff_isRoot.mpr h_root2
    rcases h_dvd1 with ⟨r1, hr1⟩
    have h_r1_eval2 : r1.eval 2 = 0 := by
      have h_mul := congrArg (Polynomial.eval (2 : ℝ)) hr1
      simp only [h_root2, Polynomial.eval_mul, Polynomial.eval_sub,
                 Polynomial.eval_X, Polynomial.eval_C] at h_mul
      norm_num at h_mul
      exact h_mul.symm
    have h_dvd_r1 : (X - C (2 : ℝ)) ∣ r1 := Polynomial.dvd_iff_isRoot.mpr h_r1_eval2
    rcases h_dvd_r1 with ⟨r2, hr2⟩
    have h_r2_ne : r2 ≠ 0 := by
      intro hz
      apply h_r_monic.ne_zero
      simp [hr1, hr2, hz]
    have h_eq : r = (X - C (1 : ℝ)) * ((X - C (2 : ℝ)) * r2) := by
      rw [hr1, hr2]
    rw [h_eq]
    have h1_ne : (X - C (1 : ℝ)) ≠ 0 := (Polynomial.monic_X_sub_C (1 : ℝ)).ne_zero
    have h2_ne : (X - C (2 : ℝ)) ≠ 0 := (Polynomial.monic_X_sub_C (2 : ℝ)).ne_zero
    rw [Polynomial.natDegree_mul h1_ne (mul_ne_zero h2_ne h_r2_ne),
        Polynomial.natDegree_mul h2_ne h_r2_ne,
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    omega
  have h_q_dvd : pT ∣ q := ⟨X + C (3 : ℝ), rfl⟩
  have h_q_ann : Polynomial.aeval T q = 0 :=
    (divisibility_characterization_of_annihilating_polynomials
      T pT q h_pT_monic h_pT_ann h_min).mpr h_q_dvd
  have h_T_ne : T ≠ 0 := by
    intro h0
    have hval : (T (fun _ => 1)) 0 = 0 := by simp [h0]
    simp [T] at hval
  have h_q_ne : q ≠ 0 :=
    mul_ne_zero h_pT_monic.ne_zero (Polynomial.monic_X_add_C (3 : ℝ)).ne_zero
  exact ⟨T, pT, q, h_pT_monic, h_pT_ann, h_min, h_q_ann, h_q_dvd, h_T_ne, h_q_ne⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.divisibility_characterization_of_annihilating_polynomials' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms divisibility_characterization_of_annihilating_polynomials

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.divisibility_characterization_of_annihilating_polynomials_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms divisibility_characterization_of_annihilating_polynomials_witness

end QuantBible.LinearAnalysis1.Module5.Chapter2
