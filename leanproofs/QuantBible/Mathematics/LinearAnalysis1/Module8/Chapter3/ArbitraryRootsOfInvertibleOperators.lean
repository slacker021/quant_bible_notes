import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8, Chapter 3 - Operators on Complex Vector Spaces
# Target: Theorem: Existence of Arbitrary Positive Integer Roots of Invertible Complex Operators
# Markdown Proof:
  [[Proof of Existence of Arbitrary Positive Integer Roots of Invertible Complex Operators]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 8.C
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Invertibility of `T : V →ₗ[ℂ] V` is expressed canonically as `IsUnit T` in `Module.End ℂ V`.
  Lean-only typeclasses: `[AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3

open Polynomial
open scoped DirectSum

-- Zone 4: Private Algebraic Helper Lemmas

/--
Defines the degree-`r` binomial polynomial `x(x - 1)...(x - r + 1) / r!` over `ℂ`.
-/
private noncomputable def binomPoly (r : ℕ) : Polynomial ℂ :=
  Polynomial.C ((r.factorial : ℂ)⁻¹) * descPochhammer ℂ r

/--
Evaluates `binomPoly r` at a natural number `m` to obtain `(m.choose r : ℂ)`.
-/
private lemma eval_binomPoly_nat (r m : ℕ) :
    Polynomial.eval (m : ℂ) (binomPoly r) = (m.choose r : ℂ) := by
  unfold binomPoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial]
  have h_fac : (r.factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero r
  have h_choose : (m.descFactorial r : ℂ) = (r.factorial : ℂ) * (m.choose r : ℂ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m r
  rw [h_choose]
  field_simp [h_fac]

/--
Establishes that if `S ^ k = T` with `k > 0` and `T` is a unit, then `S` is a unit.
-/
private lemma isUnit_of_pow_eq_isUnit
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S T : Module.End ℂ V) (k : ℕ) (hk : 0 < k) (hT : IsUnit T) (hpow : S ^ k = T) :
    IsUnit S := by
  have hk_pred : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have h_eq : S * S ^ (k - 1) = T := by
    rw [← pow_succ', hk_pred, hpow]
  have h_eq' : S ^ (k - 1) * S = T := by
    rw [← pow_succ, hk_pred, hpow]
  have h_comm_T : Commute S T := by
    rw [← hpow]
    exact (Commute.pow_self S k).symm
  have h_comm_inv : Commute S (↑hT.unit⁻¹ : Module.End ℂ V) :=
    h_comm_T.units_inv_right
  refine ⟨⟨S, S ^ (k - 1) * ↑hT.unit⁻¹, ?_, ?_⟩, rfl⟩
  · rw [← mul_assoc, h_eq, hT.mul_val_inv]
  · rw [mul_assoc, h_comm_inv.eq.symm, ← mul_assoc, h_eq', hT.mul_val_inv]

/--
Computes the `r`-th coefficient of a `k`-th power of a polynomial by induction on `k`,
using `Finset.Nat.antidiagonal` at each step.
-/
private lemma coeff_pow_eq_sum_antidiagonalTuple (p : Polynomial ℂ) (k r : ℕ) :
    (p ^ k).coeff r =
      ∑ j ∈ Finset.Nat.antidiagonalTuple k r, ∏ i : Fin k, p.coeff (j i) := by
  induction k generalizing r with
  | zero =>
    by_cases hr : r = 0
    · subst hr
      simp [Finset.Nat.antidiagonalTuple]
    · simp only [pow_zero, Polynomial.coeff_one, ite_eq_right hr]
      have h_empty : Finset.Nat.antidiagonalTuple 0 r = ∅ := by
        ext f
        simp [Finset.Nat.mem_antidiagonalTuple, Ne.symm hr]
      rw [h_empty, Finset.sum_empty]
  | succ k ih =>
    rw [pow_succ', Polynomial.coeff_mul]
    have h_bij :
        Finset.Nat.antidiagonalTuple (k + 1) r =
          (Finset.antidiagonal r).biUnion fun ab =>
            (Finset.Nat.antidiagonalTuple k ab.2).map
              ⟨Fin.cons ab.1, fun g₁ g₂ h => by
                funext i
                simpa using congr_fun h i.succ⟩ := by
      ext f
      simp only [Finset.Nat.mem_antidiagonalTuple, Finset.mem_biUnion,
        Finset.mem_antidiagonal, Finset.mem_map]
      constructor
      · intro hf
        refine ⟨(f 0, ∑ i : Fin k, f i.succ), ?_, Fin.tail f, ?_, Fin.cons_self_tail f⟩
        · simpa [Fin.sum_univ_succ] using hf
        · rfl
      · rintro ⟨⟨a, b⟩, hab, g, hg, rfl⟩
        change ∑ i : Fin (k + 1), Fin.cons a g i = r
        simpa [Fin.sum_univ_succ, hg] using hab
    rw [h_bij, Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro ab _
      rw [Finset.sum_map]
      simp only [Fin.prod_univ_succ]
      change p.coeff ab.1 * (p ^ k).coeff ab.2 =
        ∑ x ∈ Finset.Nat.antidiagonalTuple k ab.2,
          p.coeff ab.1 * ∏ i : Fin k, p.coeff (x i)
      rw [← Finset.mul_sum, ← ih ab.2]
    · intro ab₁ _ ab₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro f hf₁ hf₂
      simp only [Finset.mem_map] at hf₁ hf₂
      obtain ⟨g₁, hg₁, rfl⟩ := hf₁
      obtain ⟨g₂, hg₂, heq⟩ := hf₂
      change Fin.cons (α := fun _ => ℕ) ab₂.1 g₂ = Fin.cons (α := fun _ => ℕ) ab₁.1 g₁ at heq
      apply hne
      have h0 : ab₁.1 = ab₂.1 := by
        simpa [Fin.cons_zero] using (congr_fun heq 0).symm
      have h1 : ab₁.2 = ab₂.2 := by
        rw [← Finset.Nat.mem_antidiagonalTuple.mp hg₁,
            ← Finset.Nat.mem_antidiagonalTuple.mp hg₂]
        apply Finset.sum_congr rfl
        intro i _
        simpa [Fin.cons_succ] using (congr_fun heq i.succ).symm
      exact Prod.ext h0 h1

/--
Establishes the `k`-fold Vandermonde identity evaluated at `1 / k` for every `k ≥ 1` and `r ≥ 0`.
-/
private lemma genBinom_vandermonde (k r : ℕ) (hk : 0 < k) :
    ∑ j ∈ Finset.Nat.antidiagonalTuple k r,
      ∏ i : Fin k, Polynomial.eval ((k : ℂ)⁻¹) (binomPoly (j i)) =
        (Nat.choose 1 r : ℂ) := by
  let Q : Polynomial ℂ :=
    (∑ j ∈ Finset.Nat.antidiagonalTuple k r, ∏ i : Fin k, binomPoly (j i)) -
      (binomPoly r).comp (Polynomial.C (k : ℂ) * Polynomial.X)
  have h_root : ∀ m : ℕ, Q.IsRoot (m : ℂ) := by
    intro m
    rw [Polynomial.IsRoot.def]
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_comp,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have h_ev :
        Polynomial.eval (m : ℂ)
            (∑ j ∈ Finset.Nat.antidiagonalTuple k r, ∏ i : Fin k, binomPoly (j i)) =
          ∑ j ∈ Finset.Nat.antidiagonalTuple k r, ∏ i : Fin k, (m.choose (j i) : ℂ) := by
      rw [← Polynomial.coe_evalRingHom, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro i _
      simp [eval_binomPoly_nat]
    rw [h_ev]
    have h_mul : (k : ℂ) * (m : ℂ) = ((k * m : ℕ) : ℂ) := by push_cast; rfl
    rw [h_mul, eval_binomPoly_nat]
    have h_lhs :
        ∑ j ∈ Finset.Nat.antidiagonalTuple k r, ∏ i : Fin k, (m.choose (j i) : ℂ) =
          (((1 + Polynomial.X : Polynomial ℂ) ^ m) ^ k).coeff r := by
      rw [coeff_pow_eq_sum_antidiagonalTuple]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.prod_congr rfl
      intro i _
      rw [Polynomial.coeff_one_add_X_pow]
    have h_rhs :
        ((k * m).choose r : ℂ) = ((1 + Polynomial.X : Polynomial ℂ) ^ (k * m)).coeff r := by
      rw [Polynomial.coeff_one_add_X_pow]
    rw [h_lhs, h_rhs, ← pow_mul, mul_comm m k, sub_self]
  have h_inf : Set.Infinite {x : ℂ | Q.IsRoot x} :=
    Set.infinite_of_injective_forall_mem Nat.cast_injective h_root
  have hQ_zero : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot Q h_inf
  have h_eval := congr_arg (Polynomial.eval ((k : ℂ)⁻¹)) hQ_zero
  have h_ev_inv :
      Polynomial.eval ((k : ℂ)⁻¹)
          (∑ j ∈ Finset.Nat.antidiagonalTuple k r, ∏ i : Fin k, binomPoly (j i)) =
        ∑ j ∈ Finset.Nat.antidiagonalTuple k r,
          ∏ i : Fin k, Polynomial.eval ((k : ℂ)⁻¹) (binomPoly (j i)) := by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_prod]
  simp only [Q, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero] at h_eval
  rw [h_ev_inv] at h_eval
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  rw [mul_inv_cancel₀ hk_ne] at h_eval
  have h_one : Polynomial.eval (1 : ℂ) (binomPoly r) = (Nat.choose 1 r : ℂ) := by
    simpa using eval_binomPoly_nat r 1
  rw [h_one] at h_eval
  exact sub_eq_zero.mp h_eval

/--
Proves the existence of a `k`-th root of `1 + M` for any nilpotent operator `M` on a complex
vector space.
-/
private lemma exists_pow_eq_one_add_of_isNilpotent
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (M : Module.End ℂ W) (hM : IsNilpotent M) (k : ℕ) (hk : 0 < k) :
    ∃ U : Module.End ℂ W, U ^ k = 1 + M := by
  obtain ⟨d, hd⟩ := hM
  let p : Polynomial ℂ :=
    ∑ r ∈ Finset.range d,
      Polynomial.C (Polynomial.eval ((k : ℂ)⁻¹) (binomPoly r)) * Polynomial.X ^ r
  have h_coeff : ∀ r < d, (p ^ k - (1 + Polynomial.X)).coeff r = 0 := by
    intro r hr
    rw [Polynomial.coeff_sub, coeff_pow_eq_sum_antidiagonalTuple]
    have h_sum :
        ∑ j ∈ Finset.Nat.antidiagonalTuple k r, ∏ i : Fin k, p.coeff (j i) =
          ∑ j ∈ Finset.Nat.antidiagonalTuple k r,
            ∏ i : Fin k, Polynomial.eval ((k : ℂ)⁻¹) (binomPoly (j i)) := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.prod_congr rfl
      intro i _
      have hj_le : j i ≤ r := by
        have h_sum_eq : ∑ l : Fin k, j l = r := Finset.Nat.mem_antidiagonalTuple.mp hj
        rw [← h_sum_eq]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hj_lt : j i < d := lt_of_le_of_lt hj_le hr
      simp [p, hj_lt]
    rw [h_sum, genBinom_vandermonde k r hk]
    have h_lin : (1 + Polynomial.X : Polynomial ℂ).coeff r = (Nat.choose 1 r : ℂ) := by
      rw [← pow_one (1 + Polynomial.X), Polynomial.coeff_one_add_X_pow]
    rw [h_lin, sub_self]
  have h_dvd : Polynomial.X ^ d ∣ p ^ k - (1 + Polynomial.X) := by
    rw [Polynomial.X_pow_dvd_iff]
    exact h_coeff
  obtain ⟨q, hq⟩ := h_dvd
  refine ⟨Polynomial.aeval M p, ?_⟩
  have h_eval := congr_arg (Polynomial.aeval M) hq
  simp only [map_sub, map_pow, map_add, map_one, map_mul, Polynomial.aeval_X] at h_eval
  rw [hd, zero_mul] at h_eval
  exact sub_eq_zero.mp h_eval

-- Zone 5: Primary Target Theorem

/--
Every invertible linear operator `T` on a finite-dimensional complex vector space `V`
possesses an invertible `k`-th root `S` for every positive integer `k`.
-/
theorem exists_invertible_pow_eq
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V)
    (k : ℕ)
    (h_inv : IsUnit T)
    (h_kpos : 0 < k) :
    ∃ S : Module.End ℂ V, IsUnit S ∧ S ^ k = T := by
  by_cases hk1 : k = 1
  · subst hk1
    exact ⟨T, h_inv, pow_one T⟩
  have h_inv_mem : ∀ μ : ℂ, ∀ v ∈ T.maxGenEigenspace μ, T v ∈ T.maxGenEigenspace μ :=
    fun μ => Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl T) μ
  have h_internal : DirectSum.IsInternal (fun μ : ℂ => T.maxGenEigenspace μ) := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    exact ⟨Module.End.independent_maxGenEigenspace T, T.iSup_maxGenEigenspace_eq_top⟩
  have h_block :
      ∀ μ : ℂ, ∃ Sμ : Module.End ℂ (T.maxGenEigenspace μ),
        Sμ ^ k = T.restrict (h_inv_mem μ) := by
    intro μ
    by_cases hμ0 : μ = 0
    · subst hμ0
      have h_bot : T.maxGenEigenspace 0 = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro v hv
        rw [Module.End.mem_maxGenEigenspace] at hv
        obtain ⟨m, hm⟩ := hv
        simp only [zero_smul, sub_zero] at hm
        have h_inj : Function.Injective T := ((Module.End.isUnit_iff T).mp h_inv).1
        have h_pow_inj : Function.Injective (T ^ m) := by
          clear hm
          induction m with
          | zero => simpa using Function.injective_id
          | succ m ih =>
            rw [pow_succ']
            exact h_inj.comp ih
        exact h_pow_inj (by simpa using hm)
      refine ⟨1, ?_⟩
      ext ⟨v, hv⟩
      rw [h_bot, Submodule.mem_bot] at hv
      simp [hv]
    · let Tμ : Module.End ℂ (T.maxGenEigenspace μ) := T.restrict (h_inv_mem μ)
      let Nμ : Module.End ℂ (T.maxGenEigenspace μ) := Tμ - μ • 1
      have hN_nil : IsNilpotent Nμ :=
        Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap T μ
      let Mμ : Module.End ℂ (T.maxGenEigenspace μ) := μ⁻¹ • Nμ
      have hM_nil : IsNilpotent Mμ := by
        obtain ⟨d, hd⟩ := hN_nil
        refine ⟨d, ?_⟩
        simp [Mμ, smul_pow, hd]
      obtain ⟨Uμ, hUμ⟩ := exists_pow_eq_one_add_of_isNilpotent Mμ hM_nil k h_kpos
      obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq μ h_kpos
      refine ⟨ρ • Uμ, ?_⟩
      rw [smul_pow, hρ, hUμ, smul_add, smul_smul, mul_inv_cancel₀ hμ0, one_smul]
      simp [Nμ, Tμ]
  choose S_block hS_block using h_block
  let e : (⨁ μ : ℂ, T.maxGenEigenspace μ) ≃ₗ[ℂ] V :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap _) h_internal
  let S_ds : Module.End ℂ (⨁ μ : ℂ, T.maxGenEigenspace μ) :=
    DirectSum.lmap S_block
  let S : Module.End ℂ V :=
    e.toLinearMap.comp (S_ds.comp e.symm.toLinearMap)
  have hS_pow : S ^ k = T := by
    have h_conj : S ^ k = e.toLinearMap.comp ((S_ds ^ k).comp e.symm.toLinearMap) := by
      clear h_kpos hS_block hk1
      induction k with
      | zero =>
        ext v
        simp
      | succ n ih =>
        rw [pow_succ, pow_succ, ih]
        ext v
        simp [S]
    rw [h_conj]
    ext v
    obtain ⟨x, rfl⟩ := e.surjective v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    induction x using DirectSum.induction_on with
    | zero => simp
    | of μ vμ =>
      have h_pow_of : (S_ds ^ k) (DirectSum.of _ μ vμ) = DirectSum.of _ μ ((S_block μ ^ k) vμ) := by
        clear hS_block h_conj h_kpos hk1
        induction k with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
          simp [S_ds]
      rw [h_pow_of, hS_block μ]
      change DirectSum.coeLinearMap _ (DirectSum.of _ μ ⟨T ↑vμ, _⟩) =
        T (DirectSum.coeLinearMap _ (DirectSum.of _ μ vμ))
      simp [DirectSum.coeLinearMap_of]
    | add x y hx hy =>
      simp [map_add, hx, hy]
  exact ⟨S, isUnit_of_pow_eq_isUnit S T k h_kpos h_inv hS_pow, hS_pow⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that all hypotheses of `exists_invertible_pow_eq` are jointly satisfiable by the
non-diagonalizable invertible operator `T(z₁, z₂) = (8 z₁ + z₂, 8 z₂)` on `ℂ²` with `k = 3`,
having explicit invertible cube root `S(z₁, z₂) = (2 z₁ + (1/12) z₂, 2 z₂)`.
-/
lemma exists_invertible_pow_eq_witness :
    ∃ (T S : Module.End ℂ (Fin 2 → ℂ)) (k : ℕ),
      IsUnit T ∧
      0 < k ∧
      IsUnit S ∧
      S ^ k = T ∧
      T ≠ 1 := by
  let T : Module.End ℂ (Fin 2 → ℂ) :=
    { toFun := fun v => ![8 * v 0 + v 1, 8 * v 1]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }
  let S : Module.End ℂ (Fin 2 → ℂ) :=
    { toFun := fun v => ![2 * v 0 + (12 : ℂ)⁻¹ * v 1, 2 * v 1]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }
  have h_cube : S ^ 3 = T := by
    ext v i
    fin_cases i <;> simp [pow_succ, S, T] <;> ring
  have hT_inv : IsUnit T := by
    let Tinv : Module.End ℂ (Fin 2 → ℂ) :=
      { toFun := fun v => ![(8 : ℂ)⁻¹ * v 0 - (64 : ℂ)⁻¹ * v 1, (8 : ℂ)⁻¹ * v 1]
        map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }
    refine IsUnit.of_mul_eq_one Tinv ?_
    ext v i
    fin_cases i
    · simp [T, Tinv]; ring
    · simp [T, Tinv]
  have hS_inv : IsUnit S := isUnit_of_pow_eq_isUnit S T 3 (by norm_num) hT_inv h_cube
  have hT_ne : T ≠ 1 := by
    intro h
    have := congr_fun (congr_arg (fun f : Module.End ℂ (Fin 2 → ℂ) => f ![1, 0]) h) 0
    norm_num [T] at this
  exact ⟨T, S, 3, hT_inv, by norm_num, hS_inv, h_cube, hT_ne⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.exists_invertible_pow_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_invertible_pow_eq

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.exists_invertible_pow_eq_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_invertible_pow_eq_witness

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3
