-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 2 - Finite-Dimensional Vector Spaces - Chapter 1
# Target: Propositions 1–5: Elementary Characterizations of Linear Independence
# Markdown Proof: [[Proof of Elementary Characterizations of Linear Independence]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 2A
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from `𝔽 ∈ {ℝ, ℂ}` to an arbitrary field `[Field 𝔽]` and vector space
  `[AddCommGroup V] [Module 𝔽 V]`. Additional Lean-only technical typeclasses:
  `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1

open BigOperators

variable {𝔽 : Type*} [Field 𝔽]
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

section Proposition1

/--
Proposition 1: A finite list `v : Fin m → V` is linearly independent if and only if
every vector in its span admits a unique representation as a linear combination of `v`.
-/
theorem proposition_1_unique_repr_iff_linear_independent
    {m : ℕ}
    (v : Fin m → V) :
    LinearIndependent 𝔽 v ↔
      ∀ x ∈ Submodule.span 𝔽 (Set.range v),
        ∃! a : Fin m → 𝔽, ∑ i : Fin m, a i • v i = x := by
  constructor
  · intro h_li x hx
    -- Existence of a linear combination follows from membership in the span.
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    rcases hx with ⟨a, ha⟩
    refine ⟨a, ha, ?_⟩
    intro b hb
    -- Subtract the two representations to obtain a trivial linear combination.
    have h_diff : ∑ i : Fin m, (b i - a i) • v i = 0 := by
      calc
        ∑ i : Fin m, (b i - a i) • v i
            = ∑ i : Fin m, (b i • v i - a i • v i) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              exact sub_smul (b i) (a i) (v i)
        _ = (∑ i : Fin m, b i • v i) - ∑ i : Fin m, a i • v i := by
              rw [Finset.sum_sub_distrib]
        _ = x - x := by rw [hb, ha]
        _ = 0 := sub_self x
    have h_zero : ∀ i : Fin m, b i - a i = 0 :=
      (Fintype.linearIndependent_iff.mp h_li) (fun i => b i - a i) h_diff
    funext i
    exact sub_eq_zero.mp (h_zero i)
  · intro h_uniq
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have h_zero_mem : (0 : V) ∈ Submodule.span 𝔽 (Set.range v) := Submodule.zero_mem _
    rcases h_uniq 0 h_zero_mem with ⟨c, _, hc_uniq⟩
    have h_a_eq : a = c := hc_uniq a ha
    have h_0_eq : (0 : Fin m → 𝔽) = c := hc_uniq 0 (by simp)
    have h_eq : a = 0 := h_a_eq.trans h_0_eq.symm
    intro i
    exact congrFun h_eq i

end Proposition1

section Proposition2

/--
Proposition 2 (Length-One List): A single vector `v₁` forms a linearly independent
list of length 1 if and only if `v₁ ≠ 0`.
-/
theorem proposition_2_singleton_iff_ne_zero
    (v₁ : V) :
    LinearIndependent 𝔽 ![v₁] ↔ v₁ ≠ 0 := by
  constructor
  · intro h_li h_zero
    have h_comb : ∑ i : Fin 1, (1 : 𝔽) • (![v₁] i) = 0 := by
      simp [h_zero]
    have h_one_eq_zero : (1 : 𝔽) = 0 :=
      (Fintype.linearIndependent_iff.mp h_li) (fun _ => (1 : 𝔽)) h_comb 0
    exact one_ne_zero h_one_eq_zero
  · intro h_ne
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have h_smul : a 0 • v₁ = 0 := by
      simpa using ha
    have h_a0 : a 0 = 0 := by
      rcases smul_eq_zero.mp h_smul with h | h
      · exact h
      · exact False.elim (h_ne h)
    intro i
    fin_cases i
    exact h_a0

/--
Proposition 2 (Length-Two List): A pair of vectors `v₁, v₂` is linearly independent
if and only if neither vector is a scalar multiple of the other.
-/
theorem proposition_2_pair_iff_not_scalar_multiple
    (v₁ v₂ : V) :
    LinearIndependent 𝔽 ![v₁, v₂] ↔
      ¬ ((∃ c : 𝔽, v₁ = c • v₂) ∨ (∃ c : 𝔽, v₂ = c • v₁)) := by
  constructor
  · intro h_li h_dep
    rcases h_dep with ⟨c, h_eq⟩ | ⟨c, h_eq⟩
    · have h_comb : ∑ i : Fin 2, (![-1, c] i) • (![v₁, v₂] i) = 0 := by
        simp [Fin.sum_univ_two, h_eq]
      have h_neg_one : (-1 : 𝔽) = 0 := by
        simpa using (Fintype.linearIndependent_iff.mp h_li) ![-1, c] h_comb 0
      exact neg_ne_zero.mpr one_ne_zero h_neg_one
    · have h_comb : ∑ i : Fin 2, (![c, -1] i) • (![v₁, v₂] i) = 0 := by
        simp [Fin.sum_univ_two, h_eq]
      have h_neg_one : (-1 : 𝔽) = 0 := by
        simpa using (Fintype.linearIndependent_iff.mp h_li) ![c, -1] h_comb 1
      exact neg_ne_zero.mpr one_ne_zero h_neg_one
  · intro h_not_mult
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have h_sum : a 0 • v₁ + a 1 • v₂ = 0 := by
      simpa [Fin.sum_univ_two] using ha
    by_cases h0 : a 0 = 0
    · by_cases h1 : a 1 = 0
      · intro i
        fin_cases i
        · exact h0
        · exact h1
      · exfalso
        apply h_not_mult
        right
        refine ⟨-(a 1)⁻¹ * a 0, ?_⟩
        have h_eq : a 1 • v₂ = -(a 0 • v₁) := eq_neg_of_add_eq_zero_right h_sum
        calc
          v₂ = (a 1)⁻¹ • (a 1 • v₂) := by rw [inv_smul_smul₀ h1]
          _ = (a 1)⁻¹ • (-(a 0 • v₁)) := by rw [h_eq]
          _ = (-(a 1)⁻¹ * a 0) • v₁ := by
                rw [smul_neg, ← mul_smul, neg_mul, neg_smul]
    · exfalso
      apply h_not_mult
      left
      refine ⟨-(a 0)⁻¹ * a 1, ?_⟩
      have h_eq : a 0 • v₁ = -(a 1 • v₂) := eq_neg_of_add_eq_zero_left h_sum
      calc
        v₁ = (a 0)⁻¹ • (a 0 • v₁) := by rw [inv_smul_smul₀ h0]
        _ = (a 0)⁻¹ • (-(a 1 • v₂)) := by rw [h_eq]
        _ = (-(a 0)⁻¹ * a 1) • v₂ := by
              rw [smul_neg, ← mul_smul, neg_mul, neg_smul]

end Proposition2

section Proposition3

/--
Proposition 3 (Sublist Heredity): Every sublist of a linearly independent list
obtained via a strictly increasing index map is linearly independent.
-/
theorem proposition_3_sublist_linear_independent
    {m r : ℕ}
    (v : Fin m → V)
    (ι : Fin r → Fin m)
    (h_mono : StrictMono ι)
    (h_li : LinearIndependent 𝔽 v) :
    LinearIndependent 𝔽 (v ∘ ι) :=
  h_li.comp ι h_mono.injective

/--
Proposition 3 (Zero Vector Consequence): Any finite list containing the zero vector
is linearly dependent.
-/
theorem proposition_3_mem_zero_not_linear_independent
    {m : ℕ}
    (v : Fin m → V)
    (h_zero : ∃ p : Fin m, v p = 0) :
    ¬ LinearIndependent 𝔽 v := by
  intro h_li
  rcases h_zero with ⟨p, hp⟩
  have h_sub : LinearIndependent 𝔽 (v ∘ fun _ : Fin 1 => p) := by
    refine proposition_3_sublist_linear_independent v (fun _ : Fin 1 => p) ?_ h_li
    intro a b hab
    fin_cases a
    fin_cases b
    exact False.elim (Nat.lt_irrefl 0 hab)
  have h_singleton : LinearIndependent 𝔽 ![v p] := by
    convert h_sub using 1
    funext i
    fin_cases i
    rfl
  exact (proposition_2_singleton_iff_ne_zero (𝔽 := 𝔽) (v p)).mp h_singleton hp

/--
Proposition 3 (Repeated Vector Consequence): Any finite list containing a repeated
vector is linearly dependent.
-/
theorem proposition_3_repeated_not_linear_independent
    {m : ℕ}
    (v : Fin m → V)
    (h_rep : ∃ p q : Fin m, p < q ∧ v p = v q) :
    ¬ LinearIndependent 𝔽 v := by
  intro h_li
  rcases h_rep with ⟨p, q, hpq, hv⟩
  have h_mono : StrictMono ![p, q] := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact False.elim (Nat.lt_irrefl 0 hab)
    · exact hpq
    · exact False.elim (Nat.not_lt_zero 1 hab)
    · exact False.elim (Nat.lt_irrefl 1 hab)
  have h_sub : LinearIndependent 𝔽 (v ∘ ![p, q]) :=
    proposition_3_sublist_linear_independent v ![p, q] h_mono h_li
  have h_pair : LinearIndependent 𝔽 ![v p, v q] := by
    convert h_sub using 1
    funext i
    fin_cases i <;> rfl
  have h_not_mult := (proposition_2_pair_iff_not_scalar_multiple (𝔽 := 𝔽) (v p) (v q)).mp h_pair
  apply h_not_mult
  left
  refine ⟨1, ?_⟩
  simp [hv]

end Proposition3

section Proposition4

/--
Proposition 4: Scaling each vector in a finite list by a nonzero scalar preserves
linear independence and linear dependence.
-/
theorem proposition_4_nonzero_scale_iff_linear_independent
    {m : ℕ}
    (v : Fin m → V)
    (lam : Fin m → 𝔽)
    (h_nz : ∀ i : Fin m, lam i ≠ 0) :
    LinearIndependent 𝔽 v ↔ LinearIndependent 𝔽 (fun i => lam i • v i) := by
  have h_forward :
      ∀ (u : Fin m → V) (c : Fin m → 𝔽),
        (∀ i : Fin m, c i ≠ 0) →
        LinearIndependent 𝔽 u →
        LinearIndependent 𝔽 (fun i => c i • u i) := by
    intro u c hc hu
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have h_rew : ∑ i : Fin m, (a i * c i) • u i = 0 := by
      calc
        ∑ i : Fin m, (a i * c i) • u i
            = ∑ i : Fin m, a i • (c i • u i) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              exact mul_smul (a i) (c i) (u i)
        _ = 0 := ha
    have h_prod_zero : ∀ i : Fin m, a i * c i = 0 :=
      (Fintype.linearIndependent_iff.mp hu) (fun i => a i * c i) h_rew
    intro i
    exact (mul_eq_zero.mp (h_prod_zero i)).resolve_right (hc i)
  constructor
  · exact h_forward v lam h_nz
  · intro h_scaled
    have h_inv_nz : ∀ i : Fin m, (lam i)⁻¹ ≠ 0 :=
      fun i => inv_ne_zero (h_nz i)
    have h_back : LinearIndependent 𝔽 (fun i => (lam i)⁻¹ • (lam i • v i)) :=
      h_forward (fun i => lam i • v i) (fun i => (lam i)⁻¹) h_inv_nz h_scaled
    convert h_back using 1
    funext i
    exact (inv_smul_smul₀ (h_nz i) (v i)).symm

end Proposition4

section Proposition5

/--
Proposition 5: Given a linearly independent list `v : Fin m → V` and a vector `w : V`,
the extended list `Fin.snoc v w` is linearly independent if and only if `w` does not
belong to the span of `v`.
-/
theorem proposition_5_extend_iff_not_mem_span
    {m : ℕ}
    (v : Fin m → V)
    (w : V)
    (h_li : LinearIndependent 𝔽 v) :
    LinearIndependent 𝔽 (Fin.snoc v w) ↔ w ∉ Submodule.span 𝔽 (Set.range v) := by
  constructor
  · intro h_ext h_mem
    rw [Submodule.mem_span_range_iff_exists_fun] at h_mem
    rcases h_mem with ⟨a, ha⟩
    have h_comb :
        ∑ i : Fin (m + 1),
          (Fin.snoc (α := fun _ => 𝔽) a (-1 : 𝔽) i) • (Fin.snoc (α := fun _ => V) v w i) = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last, ha]
    have h_last : (-1 : 𝔽) = 0 := by
      have h_all := (Fintype.linearIndependent_iff.mp h_ext) (Fin.snoc a (-1 : 𝔽)) h_comb
      simpa [Fin.snoc_last] using h_all (Fin.last m)
    exact neg_ne_zero.mpr one_ne_zero h_last
  · intro h_not_mem
    rw [Fintype.linearIndependent_iff]
    intro a ha
    rw [Fin.sum_univ_castSucc] at ha
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at ha
    have h_b_zero : a (Fin.last m) = 0 := by
      by_contra h_b_ne
      apply h_not_mem
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun i => -(a (Fin.last m))⁻¹ * a i.castSucc, ?_⟩
      have h_bw : a (Fin.last m) • w = -(∑ i : Fin m, a i.castSucc • v i) :=
        eq_neg_of_add_eq_zero_right ha
      calc
        ∑ i : Fin m, (-(a (Fin.last m))⁻¹ * a i.castSucc) • v i
            = (a (Fin.last m))⁻¹ • (-(∑ i : Fin m, a i.castSucc • v i)) := by
              rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl ?_
              intro i _
              rw [neg_mul, neg_smul, mul_smul]
        _ = (a (Fin.last m))⁻¹ • (a (Fin.last m) • w) := by rw [← h_bw]
        _ = w := inv_smul_smul₀ h_b_ne w
    have h_sum_zero : ∑ i : Fin m, a i.castSucc • v i = 0 := by
      simpa [h_b_zero] using ha
    have h_init_zero : ∀ i : Fin m, a i.castSucc = 0 :=
      (Fintype.linearIndependent_iff.mp h_li) (fun i => a i.castSucc) h_sum_zero
    intro i
    refine Fin.lastCases ?_ ?_ i
    · exact h_b_zero
    · exact h_init_zero

end Proposition5

section Witnesses

/--
Certifies non-vacuity and non-degeneracy of Propositions 1–5 on `ℝ²` using
`v₁ = (1, 0)`, `v₂ = (0, 1)`, `w = (1, 1)`, and nonzero scalars `λ₁ = 2`, `λ₂ = -1`.
-/
lemma elementary_linear_independence_witness :
    let v : Fin 2 → (Fin 2 → ℝ) := ![![1, 0], ![0, 1]]
    let lam : Fin 2 → ℝ := ![2, -1]
    let w : Fin 2 → ℝ := ![1, 1]
    LinearIndependent ℝ v ∧
      (∀ i : Fin 2, lam i ≠ 0) ∧
      v 0 ≠ 0 ∧
      w ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro a ha i
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.zero_apply, mul_one, mul_zero,
      add_zero, zero_add] at h0 h1
    fin_cases i
    · exact h0
    · exact h1
  · intro i
    fin_cases i <;> norm_num
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · intro h
    have h0 := congrFun h 0
    norm_num at h0

end Witnesses

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.proposition_1_unique_repr_iff_linear_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_1_unique_repr_iff_linear_independent

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.proposition_2_singleton_iff_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_2_singleton_iff_ne_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.proposition_2_pair_iff_not_scalar_multiple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_2_pair_iff_not_scalar_multiple

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.proposition_3_sublist_linear_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_3_sublist_linear_independent

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.proposition_3_mem_zero_not_linear_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_3_mem_zero_not_linear_independent

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.proposition_3_repeated_not_linear_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_3_repeated_not_linear_independent

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.proposition_4_nonzero_scale_iff_linear_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_4_nonzero_scale_iff_linear_independent

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.proposition_5_extend_iff_not_mem_span' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_5_extend_iff_not_mem_span

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.elementary_linear_independence_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms elementary_linear_independence_witness

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1
