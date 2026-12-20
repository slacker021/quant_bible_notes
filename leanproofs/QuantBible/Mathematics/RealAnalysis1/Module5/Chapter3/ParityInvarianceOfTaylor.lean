-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation, Chapter 3 - Mean Value Theorems
# Target: Parity Invariance of Taylor Expansions
# Markdown Proof: [[Proof of the Parity Invariance of Taylor Expansions]]
# Primary Source: Standard Real Analysis (Module 5, Ch. 3, Parity Invariance of Taylor Expansions)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The Lean formulation uses `iteratedDeriv m f 0` directly for the `m`-th derivative at `0`,
  and expresses the degree-`n` Taylor polynomial at `x₀ = 0` as
  `∑ m ∈ Finset.range (n + 1), (iteratedDeriv m f 0 / (m.factorial : ℝ)) * x ^ m`.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3

-- Zone 3: Supporting Definitions
/-- The degree-`n` Taylor (Maclaurin) polynomial of `f : ℝ → ℝ` centered at `x₀ = 0`. -/
noncomputable def maclaurinPoly (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), (iteratedDeriv m f 0 / (m.factorial : ℝ)) * x ^ m

-- Zone 4: Helper Lemmas
/-- For any `f : ℝ → ℝ` and `m : ℕ`, if `f (-x) = f x` on `(-r, r)` with `r > 0`,
then every odd-order iterated derivative at `0` vanishes. -/
lemma iteratedDeriv_odd_eq_zero_of_even
    (f : ℝ → ℝ) (r : ℝ) (hr : 0 < r)
    (heven : ∀ x ∈ Set.Ioo (-r) r, f (-x) = f x)
    (m : ℕ) (hm : Odd m) :
    iteratedDeriv m f 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith, hr⟩
  have hev : (fun x => f (-x)) =ᶠ[nhds (0 : ℝ)] f := by
    filter_upwards [isOpen_Ioo.mem_nhds h0] with x hx
    exact heven x hx
  have h1 : iteratedDeriv m (fun x => f (-x)) 0 = iteratedDeriv m f 0 := by
    exact hev.iteratedDeriv_eq m
  have h2 : iteratedDeriv m (fun x => f (-x)) 0 = (-1 : ℝ) ^ m * iteratedDeriv m f 0 := by
    simpa [neg_zero] using iteratedDeriv_comp_neg m f (0 : ℝ)
  have hneg : (-1 : ℝ) ^ m = -1 := hm.neg_one_pow
  rw [h2, hneg] at h1
  linarith

/-- For any `f : ℝ → ℝ` and `m : ℕ`, if `f (-x) = -f x` on `(-r, r)` with `r > 0`,
then every even-order iterated derivative at `0` vanishes. -/
lemma iteratedDeriv_even_eq_zero_of_odd
    (f : ℝ → ℝ) (r : ℝ) (hr : 0 < r)
    (hodd : ∀ x ∈ Set.Ioo (-r) r, f (-x) = -f x)
    (m : ℕ) (hm : Even m) :
    iteratedDeriv m f 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith, hr⟩
  have hev : (fun x => f (-x)) =ᶠ[nhds (0 : ℝ)] fun x => -f x := by
    filter_upwards [isOpen_Ioo.mem_nhds h0] with x hx
    exact hodd x hx
  have h1 : iteratedDeriv m (fun x => f (-x)) 0 = iteratedDeriv m (fun x => -f x) 0 := by
    exact hev.iteratedDeriv_eq m
  have h2 : iteratedDeriv m (fun x => f (-x)) 0 = (-1 : ℝ) ^ m * iteratedDeriv m f 0 := by
    simpa [neg_zero] using iteratedDeriv_comp_neg m f (0 : ℝ)
  have h3 : iteratedDeriv m (fun x => -f x) 0 = -iteratedDeriv m f 0 :=
    iteratedDeriv_neg m f (0 : ℝ)
  have hpos : (-1 : ℝ) ^ m = 1 := hm.neg_one_pow
  rw [h2, hpos, one_mul, h3] at h1
  linarith

-- Zone 5: Primary Target Theorems (Proposition 1 and Proposition 2)
/--
**Parity Invariance of Taylor Expansions — Proposition 1 (Even Functions).**
Let `r > 0`, `n ≥ 1`, and `f : ℝ → ℝ`. If `f (-x) = f x` for all `x ∈ (-r, r)`, then
every odd-order derivative `iteratedDeriv (2 * k + 1) f 0` vanishes, and the degree-`n`
Maclaurin polynomial contains exclusively even powers of `x`:
`maclaurinPoly f n x = ∑ k ∈ Finset.range (n / 2 + 1),`
`  (iteratedDeriv (2 * k) f 0 / ((2 * k).factorial : ℝ)) * x ^ (2 * k)`.
-/
theorem parity_invariance_taylor_even
    (f : ℝ → ℝ) (r : ℝ) (hr : 0 < r) (n : ℕ) (_hn : 1 ≤ n)
    (heven : ∀ x ∈ Set.Ioo (-r) r, f (-x) = f x) :
    (∀ k : ℕ, 2 * k + 1 ≤ n → iteratedDeriv (2 * k + 1) f 0 = 0) ∧
    (∀ x : ℝ,
      maclaurinPoly f n x =
        ∑ k ∈ Finset.range (n / 2 + 1),
          (iteratedDeriv (2 * k) f 0 / ((2 * k).factorial : ℝ)) * x ^ (2 * k)) := by
  have hzero : ∀ m : ℕ, Odd m → iteratedDeriv m f 0 = 0 :=
    iteratedDeriv_odd_eq_zero_of_even f r hr heven
  refine ⟨fun k _ => hzero (2 * k + 1) ⟨k, rfl⟩, fun x => ?_⟩
  unfold maclaurinPoly
  symm
  refine Finset.sum_bij_ne_zero (fun k _ _ => 2 * k) ?_ ?_ ?_ ?_
  · intro k hk _
    rw [Finset.mem_range] at hk ⊢
    omega
  · intro k₁ _ _ k₂ _ _ h
    omega
  · intro m hm hne
    have hmod : m % 2 = 0 := by
      by_contra h
      have hodd : Odd m := ⟨m / 2, by omega⟩
      exact hne (by rw [hzero m hodd, zero_div, zero_mul])
    refine ⟨m / 2, ?_, ?_, by omega⟩
    · rw [Finset.mem_range] at hm ⊢
      omega
    · rwa [show 2 * (m / 2) = m by omega]
  · intro k _ _
    rfl

/--
**Parity Invariance of Taylor Expansions — Proposition 2 (Odd Functions).**
Let `r > 0`, `n ≥ 1`, and `f : ℝ → ℝ`. If `f (-x) = -f x` for all `x ∈ (-r, r)`, then
every even-order derivative `iteratedDeriv (2 * k) f 0` vanishes, and the degree-`n`
Maclaurin polynomial contains exclusively odd powers of `x`:
`maclaurinPoly f n x = ∑ k ∈ Finset.range ((n - 1) / 2 + 1),`
`  (iteratedDeriv (2 * k + 1) f 0 / ((2 * k + 1).factorial : ℝ)) * x ^ (2 * k + 1)`.
-/
theorem parity_invariance_taylor_odd
    (f : ℝ → ℝ) (r : ℝ) (hr : 0 < r) (n : ℕ) (hn : 1 ≤ n)
    (hodd : ∀ x ∈ Set.Ioo (-r) r, f (-x) = -f x) :
    (∀ k : ℕ, 2 * k ≤ n → iteratedDeriv (2 * k) f 0 = 0) ∧
    (∀ x : ℝ,
      maclaurinPoly f n x =
        ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
          (iteratedDeriv (2 * k + 1) f 0 / ((2 * k + 1).factorial : ℝ)) * x ^ (2 * k + 1)) := by
  have hzero : ∀ m : ℕ, Even m → iteratedDeriv m f 0 = 0 :=
    iteratedDeriv_even_eq_zero_of_odd f r hr hodd
  refine ⟨fun k _ => hzero (2 * k) ⟨k, by ring⟩, fun x => ?_⟩
  unfold maclaurinPoly
  symm
  refine Finset.sum_bij_ne_zero (fun k _ _ => 2 * k + 1) ?_ ?_ ?_ ?_
  · intro k hk _
    rw [Finset.mem_range] at hk ⊢
    omega
  · intro k₁ _ _ k₂ _ _ h
    omega
  · intro m hm hne
    have hmod : m % 2 = 1 := by
      by_contra h
      have heven : Even m := ⟨m / 2, by omega⟩
      exact hne (by rw [hzero m heven, zero_div, zero_mul])
    refine ⟨(m - 1) / 2, ?_, ?_, by omega⟩
    · rw [Finset.mem_range] at hm ⊢
      omega
    · rwa [show 2 * ((m - 1) / 2) + 1 = m by omega]
  · intro k _ _
    rfl

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the premises of `parity_invariance_taylor_even` and
`parity_invariance_taylor_odd` are jointly satisfiable on `(-1, 1)` with `n = 2`
using the non-constant functions `fun x => x ^ 2` (even) and `id` (odd).
-/
lemma parity_invariance_taylor_witness :
    (∃ (f : ℝ → ℝ) (r : ℝ) (n : ℕ),
      0 < r ∧ 1 ≤ n ∧
      (∀ x ∈ Set.Ioo (-r) r, f (-x) = f x) ∧
      f 0 ≠ f (r / 2)) ∧
    (∃ (g : ℝ → ℝ) (r : ℝ) (n : ℕ),
      0 < r ∧ 1 ≤ n ∧
      (∀ x ∈ Set.Ioo (-r) r, g (-x) = -g x) ∧
      g 0 ≠ g (r / 2)) := by
  refine ⟨⟨fun x => x ^ 2, 1, 2, by norm_num, by norm_num, fun x _ => by ring, by norm_num⟩,
    ⟨id, 1, 2, by norm_num, by norm_num, fun x _ => rfl, by norm_num⟩⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem, helper lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.parity_invariance_taylor_even' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms parity_invariance_taylor_even

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.parity_invariance_taylor_odd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms parity_invariance_taylor_odd

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.parity_invariance_taylor_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms parity_invariance_taylor_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3
