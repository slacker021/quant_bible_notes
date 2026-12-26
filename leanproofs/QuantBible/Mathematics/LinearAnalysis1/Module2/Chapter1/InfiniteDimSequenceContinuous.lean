import Mathlib

/-!
# Proof of Infinite-Dimensionality of Sequence and Continuous Function Spaces

This file formalizes the two propositions from LA1 Module 2, Chapter 1:
1. **Proposition 1:** For any field `𝔽`, `ℕ → 𝔽` is infinite-dimensional over `𝔽`.
2. **Proposition 2:** The space `C([0, 1], ℝ)` of continuous real-valued functions on `[0, 1]`
   is a real subspace of `Set.Icc (0 : ℝ) 1 → ℝ` and is infinite-dimensional over `ℝ`.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.InfiniteDimSequenceContinuous

section Proposition1

variable {F : Type*} [Field F]

/-- The `k`-th standard unit sequence in `ℕ → F`. -/
def stdSeq (k : ℕ) : ℕ → F :=
  fun j => if j = k then 1 else 0

/-- For every `m : ℕ`, the first `m` standard unit sequences are linearly independent over `F`. -/
theorem linearIndependent_stdSeq (m : ℕ) :
    LinearIndependent F (fun k : Fin m => stdSeq (F := F) k.val) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  have h_eval := congrFun ha j.val
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, stdSeq] at h_eval
  rw [Finset.sum_eq_single j] at h_eval
  · simpa using h_eval
  · intro k _ hkj
    have hne : j.val ≠ k.val := fun h => hkj (Fin.ext h.symm)
    simp [hne]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- **Proposition 1:** The sequence space `ℕ → F` is infinite-dimensional over `F`. -/
theorem not_finite_seqSpace : ¬ Module.Finite F (ℕ → F) := by
  intro hfin
  have hli := linearIndependent_stdSeq (F := F) (Module.finrank F (ℕ → F) + 1)
  have hcard := hli.fintype_card_le_finrank
  simp at hcard

end Proposition1

section Proposition2

/-- The unit interval `[0, 1]` as a subtype of `ℝ`. -/
abbrev UnitInterval : Type := Set.Icc (0 : ℝ) 1

/-- The `k`-th monomial `x ↦ x^k` as a continuous function on `[0, 1]`. -/
def monomial (k : ℕ) : C(UnitInterval, ℝ) :=
  ⟨fun x => (x : ℝ) ^ k, continuous_subtypeVal.pow k⟩

/-- Limit of a polynomial `c₀ + ∑ r ∈ range s, c(r+1) * x^(r+1)` as `x → 0⁺` is `c₀`. -/
private lemma tendsto_poly_right_zero (s : ℕ) (c : ℕ → ℝ) :
    Filter.Tendsto (fun x : ℝ => c 0 + ∑ r ∈ Finset.range s, c (r + 1) * x ^ (r + 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (c 0)) := by
  have hcont : Continuous
      (fun x : ℝ => c 0 + ∑ r ∈ Finset.range s, c (r + 1) * x ^ (r + 1)) := by
    continuity
  have h := hcont.tendsto 0
  have h0 : c 0 + ∑ r ∈ Finset.range s, c (r + 1) * (0 : ℝ) ^ (r + 1) = c 0 := by
    simp
  rw [h0] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- A linear combination of monomials vanishing on `[0, 1]` has all coefficients zero. -/
private lemma monomial_coeffs_zero (m : ℕ) (a : ℕ → ℝ)
    (h : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → ∑ k ∈ Finset.range m, a k * x ^ k = 0) :
    ∀ j, j < m → a j = 0 := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hjm
    have hsplit : ∀ x : ℝ, x ∈ Set.Ioi (0 : ℝ) → x ≤ 1 →
        a j + ∑ r ∈ Finset.range (m - (j + 1)), a (j + 1 + r) * x ^ (r + 1) = 0 := by
      intro x hxpos hxle
      have hmem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hxpos, hxle⟩
      have hzero := h x hmem
      have hdrop : ∑ k ∈ Finset.range m, a k * x ^ k =
          ∑ k ∈ Finset.Ico j m, a k * x ^ k := by
        rw [← Finset.sum_range_add_sum_Ico _ (le_of_lt hjm)]
        have hprev : ∑ k ∈ Finset.range j, a k * x ^ k = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          rw [Finset.mem_range] at hk
          rw [ih k hk (lt_trans hk hjm), zero_mul]
        rw [hprev, zero_add]
      rw [hdrop] at hzero
      have hshift : ∑ k ∈ Finset.Ico j m, a k * x ^ k =
          x ^ j * (a j + ∑ r ∈ Finset.range (m - (j + 1)), a (j + 1 + r) * x ^ (r + 1)) := by
        have hIco : Finset.Ico j m = insert j (Finset.Ico (j + 1) m) := by
          ext k
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        rw [hIco, Finset.sum_insert (by simp)]
        rw [mul_add]
        congr 1
        · ring
        · rw [Finset.mul_sum]
          rw [Finset.sum_Ico_eq_sum_range]
          apply Finset.sum_congr rfl
          intro r _
          rw [show j + 1 + r = j + (r + 1) by omega, pow_add]
          ring
      rw [hshift] at hzero
      have hpow_ne : x ^ j ≠ 0 := pow_ne_zero j (ne_of_gt hxpos)
      exact (mul_eq_zero.mp hzero).resolve_left hpow_ne
    have hlim_poly := tendsto_poly_right_zero (m - (j + 1)) (fun r => a (j + r))
    have hlim_zero : Filter.Tendsto
        (fun x : ℝ => a (j + 0) + ∑ r ∈ Finset.range (m - (j + 1)), a (j + (r + 1)) * x ^ (r + 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      apply Filter.Tendsto.congr' _ tendsto_const_nhds
      have hmem : Set.Ioc (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
        rw [mem_nhdsWithin]
        refine ⟨Set.Iio 1, isOpen_Iio, by norm_num, ?_⟩
        intro x hx
        exact ⟨hx.2, le_of_lt hx.1⟩
      filter_upwards [hmem] with x hx
      have := hsplit x hx.1 hx.2
      simp only [add_zero]
      have hsum_eq : ∑ r ∈ Finset.range (m - (j + 1)), a (j + (r + 1)) * x ^ (r + 1) =
          ∑ r ∈ Finset.range (m - (j + 1)), a (j + 1 + r) * x ^ (r + 1) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [show j + (r + 1) = j + 1 + r by omega]
      rw [hsum_eq]
      exact this.symm
    have heq := tendsto_nhds_unique hlim_poly hlim_zero
    simpa using heq

/-- For every `m : ℕ`, the first `m` monomials are linearly independent in `C([0, 1], ℝ)`. -/
theorem linearIndependent_monomial (m : ℕ) :
    LinearIndependent ℝ (fun k : Fin m => monomial k.val) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  let b : ℕ → ℝ := fun k => if hk : k < m then a ⟨k, hk⟩ else 0
  have hvanish : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → ∑ k ∈ Finset.range m, b k * x ^ k = 0 := by
    intro x hx
    have h_eval := congrArg (fun f : C(UnitInterval, ℝ) => f ⟨x, hx⟩) ha
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
      smul_eq_mul, zero_apply, monomial, ContinuousMap.coe_mk] at h_eval
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [b] using h_eval
  have hb := monomial_coeffs_zero m b hvanish j.val j.isLt
  simpa [b, j.isLt] using hb

/-- **Proposition 2:** The space `C([0, 1], ℝ)` is infinite-dimensional over `ℝ`. -/
theorem not_finite_continuousMap_Icc : ¬ Module.Finite ℝ C(UnitInterval, ℝ) := by
  intro hfin
  have hli := linearIndependent_monomial (Module.finrank ℝ C(UnitInterval, ℝ) + 1)
  have hcard := hli.fintype_card_le_finrank
  simp at hcard

end Proposition2

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.InfiniteDimSequenceContinuous
