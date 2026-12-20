-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation, Chapter 3 - Mean Value Theorems
# Target: Uniqueness of Asymptotic Polynomials
# Markdown Proof: [[Proof of the Uniqueness of Asymptotic Polynomials]]
# Primary Source: Standard Real Analysis (Module 5, Ch. 3, Uniqueness of Asymptotic Polynomials)
# Signature Fidelity Note: Mirrors the Markdown statement block for a subset `E ⊆ ℝ` with
  accumulation point `x₀` (`AccPt x₀ (Filter.principal E)`), proving uniqueness of the
  coefficients of a degree-`≤ n` asymptotic polynomial (Theorem 1) and identification with
  the Taylor coefficients when the Peano remainder property holds (Theorem 2).
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

open scoped BigOperators Topology

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3

-- Zone 3: Supporting Definitions
/--
A polynomial of degree at most `n` centered at `x₀` with coefficient function `c : ℕ → ℝ`:
`asympPoly c n x₀ x = ∑ k ∈ Finset.range (n + 1), c k * (x - x₀)^k`.
-/
def asympPoly (c : ℕ → ℝ) (n : ℕ) (x₀ x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), c k * (x - x₀) ^ k

-- Zone 4: Helper Lemmas
private lemma asympPoly_sub (c d : ℕ → ℝ) (n : ℕ) (x₀ x : ℝ) :
    asympPoly c n x₀ x - asympPoly d n x₀ x =
      asympPoly (fun k => c k - d k) n x₀ x := by
  unfold asympPoly
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma asympPoly_div_pow_eq (a : ℕ → ℝ) (n m : ℕ) (x₀ x : ℝ)
    (hm : m ≤ n) (hzero : ∀ k < m, a k = 0) (hx : x ≠ x₀) :
    asympPoly a n x₀ x / (x - x₀) ^ m =
      a m + ∑ k ∈ Finset.Ico (m + 1) (n + 1), a k * (x - x₀) ^ (k - m) := by
  have hsub_ne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
  have hpow_ne : (x - x₀) ^ m ≠ 0 := pow_ne_zero m hsub_ne
  unfold asympPoly
  have hsplit : Finset.range (n + 1) =
      Finset.range m ∪ (Finset.Ico m (n + 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_union]
  · have hlow : ∑ k ∈ Finset.range m, a k * (x - x₀) ^ k = 0 :=
      Finset.sum_eq_zero fun k hk => by simp [hzero k (Finset.mem_range.mp hk)]
    rw [hlow, zero_add]
    have hfirst : Finset.Ico m (n + 1) = insert m (Finset.Ico (m + 1) (n + 1)) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hfirst, Finset.sum_insert (by simp)]
    rw [add_div, mul_div_cancel_right₀ _ hpow_ne]
    congr 1
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← div_eq_mul_inv]
    have hkm : m ≤ k := by
      have := (Finset.mem_Ico.mp hk).1
      omega
    have hpow_split : (x - x₀) ^ k = (x - x₀) ^ (k - m) * (x - x₀) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hkm]
    rw [hpow_split, mul_div_assoc, mul_div_cancel_right₀ _ hpow_ne]
  · rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := Finset.mem_range.mp hk1
    have h2 := (Finset.mem_Ico.mp hk2).1
    omega

private lemma tendsto_asympPoly_div_pow (a : ℕ → ℝ) (n m : ℕ) (E : Set ℝ) (x₀ : ℝ)
    (hm : m ≤ n) (hzero : ∀ k < m, a k = 0) :
    Filter.Tendsto
      (fun x => asympPoly a n x₀ x / (x - x₀) ^ m)
      (nhdsWithin x₀ (E \ {x₀}))
      (nhds (a m)) := by
  let l := nhdsWithin x₀ (E \ {x₀})
  have hcongr : (fun x => asympPoly a n x₀ x / (x - x₀) ^ m) =ᶠ[l]
      (fun x => a m + ∑ k ∈ Finset.Ico (m + 1) (n + 1), a k * (x - x₀) ^ (k - m)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact asympPoly_div_pow_eq a n m x₀ x hm hzero hx.2
  rw [Filter.tendsto_congr' hcongr]
  have hsum : Filter.Tendsto
      (fun x => ∑ k ∈ Finset.Ico (m + 1) (n + 1), a k * (x - x₀) ^ (k - m))
      l (nhds 0) := by
    have hterm : ∀ k ∈ Finset.Ico (m + 1) (n + 1),
        Filter.Tendsto (fun x => a k * (x - x₀) ^ (k - m)) l (nhds 0) := by
      intro k hk
      have hpos : 0 < k - m := by
        have := (Finset.mem_Ico.mp hk).1
        omega
      have hsub : Filter.Tendsto (fun x : ℝ => x - x₀) l (nhds 0) := by
        simpa [sub_self] using
          ((Filter.tendsto_id (x := nhds x₀)).mono_left
            (nhdsWithin_le_nhds (s := E \ {x₀}) (a := x₀))).sub_const x₀
      have hpow : Filter.Tendsto (fun x : ℝ => (x - x₀) ^ (k - m)) l (nhds 0) := by
        simpa [zero_pow (Nat.ne_of_gt hpos)] using hsub.pow (k - m)
      simpa [mul_zero] using hpow.const_mul (a k)
    have hsum_gen : ∀ s : Finset ℕ,
        (∀ k ∈ s, Filter.Tendsto (fun x => a k * (x - x₀) ^ (k - m)) l (nhds 0)) →
        Filter.Tendsto (fun x => ∑ k ∈ s, a k * (x - x₀) ^ (k - m)) l (nhds 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp [tendsto_const_nhds]
      | insert j s hj ih =>
        intro hs
        simp_rw [Finset.sum_insert hj]
        have h1 := hs j (Finset.mem_insert_self j s)
        have h2 := ih fun k hk => hs k (Finset.mem_insert_of_mem hk)
        simpa [add_zero] using h1.add h2
    exact hsum_gen _ hterm
  simpa [add_zero] using hsum.const_add (a m)

private lemma tendsto_div_pow_zero_of_isLittleO (g : ℝ → ℝ) (n m : ℕ) (E : Set ℝ) (x₀ : ℝ)
    (hm : m ≤ n)
    (ho : g =o[nhdsWithin x₀ (E \ {x₀})] (fun x => (x - x₀) ^ n)) :
    Filter.Tendsto
      (fun x => g x / (x - x₀) ^ m)
      (nhdsWithin x₀ (E \ {x₀}))
      (nhds 0) := by
  let l := nhdsWithin x₀ (E \ {x₀})
  have htend_n : Filter.Tendsto (fun x => g x / (x - x₀) ^ n) l (nhds 0) :=
    ho.tendsto_div_nhds_zero
  by_cases hlt : m < n
  · have hcongr : (fun x => g x / (x - x₀) ^ m) =ᶠ[l]
        (fun x => (g x / (x - x₀) ^ n) * (x - x₀) ^ (n - m)) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hsub_ne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx.2
      have hpow_n : (x - x₀) ^ n = (x - x₀) ^ (n - m) * (x - x₀) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hm]
      rw [hpow_n]
      field_simp [hsub_ne]
    rw [Filter.tendsto_congr' hcongr]
    have hsub : Filter.Tendsto (fun x : ℝ => x - x₀) l (nhds 0) := by
      simpa [sub_self] using
        ((Filter.tendsto_id (x := nhds x₀)).mono_left
          (nhdsWithin_le_nhds (s := E \ {x₀}) (a := x₀))).sub_const x₀
    have hpow : Filter.Tendsto (fun x : ℝ => (x - x₀) ^ (n - m)) l (nhds 0) := by
      simpa [zero_pow (Nat.ne_of_gt (Nat.sub_pos_of_lt hlt))] using hsub.pow (n - m)
    simpa [mul_zero] using htend_n.mul hpow
  · have hmeq : m = n := Nat.le_antisymm hm (Nat.not_lt.mp hlt)
    subst hmeq
    exact htend_n

-- Zone 5: Primary Theorem Declarations and Proofs
/--
**Uniqueness of Asymptotic Polynomials (Theorem 1):**
Let `E ⊆ ℝ` have `x₀` as an accumulation point. If two polynomials of degree at most `n`
centered at `x₀`, with coefficients `c` and `d`, both approximate `f` up to
`o((x - x₀)^n)` as `E \ {x₀} ∋ x → x₀`, then `c k = d k` for all `k ≤ n`.
-/
theorem uniqueness_of_asymptotic_polynomials
    (f : ℝ → ℝ) (E : Set ℝ) (x₀ : ℝ) (n : ℕ) (c d : ℕ → ℝ)
    (hacc : AccPt x₀ (Filter.principal E))
    (hc : (fun x => f x - asympPoly c n x₀ x) =o[nhdsWithin x₀ (E \ {x₀})]
      (fun x => (x - x₀) ^ n))
    (hd : (fun x => f x - asympPoly d n x₀ x) =o[nhdsWithin x₀ (E \ {x₀})]
      (fun x => (x - x₀) ^ n)) :
    ∀ k ≤ n, c k = d k := by
  let l := nhdsWithin x₀ (E \ {x₀})
  have hne : Filter.NeBot l := by
    rw [accPt_principal_iff_clusterPt] at hacc
    exact hacc.neBot
  let a : ℕ → ℝ := fun k => c k - d k
  have hR_eq : (fun x => asympPoly a n x₀ x) =
      (fun x => (f x - asympPoly d n x₀ x) - (f x - asympPoly c n x₀ x)) := by
    funext x
    rw [← asympPoly_sub]
    ring
  have hR_o : (fun x => asympPoly a n x₀ x) =o[l] (fun x => (x - x₀) ^ n) := by
    rw [hR_eq]
    exact hd.sub hc
  intro k hk
  by_contra hne_cd
  have hex : ∃ j, j ≤ n ∧ a j ≠ 0 := ⟨k, hk, sub_ne_zero.mpr hne_cd⟩
  classical
  let m := Nat.find hex
  have hm_spec : m ≤ n ∧ a m ≠ 0 := Nat.find_spec hex
  have hzero : ∀ j < m, a j = 0 := by
    intro j hj
    by_contra hj_ne
    exact Nat.find_min hex hj ⟨Nat.le_trans (Nat.le_of_lt hj) hm_spec.1, hj_ne⟩
  have hlim1 : Filter.Tendsto (fun x => asympPoly a n x₀ x / (x - x₀) ^ m) l (nhds (a m)) :=
    tendsto_asympPoly_div_pow a n m E x₀ hm_spec.1 hzero
  have hlim2 : Filter.Tendsto (fun x => asympPoly a n x₀ x / (x - x₀) ^ m) l (nhds 0) :=
    tendsto_div_pow_zero_of_isLittleO (fun x => asympPoly a n x₀ x) n m E x₀ hm_spec.1 hR_o
  exact hm_spec.2 (tendsto_nhds_unique hlim1 hlim2)

/--
**Identification with Taylor Coefficients (Theorem 2):**
If the `n`-th order Taylor polynomial `T_n` of `f` at `x₀` satisfies the Peano remainder
condition `f(x) - T_n(x) = o((x - x₀)^n)` as `E \ {x₀} ∋ x → x₀`, then any polynomial of
degree at most `n` satisfying the same asymptotic condition must have coefficients
`c k = iteratedDeriv k f x₀ / k!` for all `k ≤ n`.
-/
theorem asymptotic_polynomial_eq_taylor_coeffs
    (f : ℝ → ℝ) (E : Set ℝ) (x₀ : ℝ) (n : ℕ) (c : ℕ → ℝ)
    (hacc : AccPt x₀ (Filter.principal E))
    (hc : (fun x => f x - asympPoly c n x₀ x) =o[nhdsWithin x₀ (E \ {x₀})]
      (fun x => (x - x₀) ^ n))
    (htaylor : (fun x =>
      f x - asympPoly (fun k => iteratedDeriv k f x₀ / (Nat.factorial k : ℝ)) n x₀ x)
      =o[nhdsWithin x₀ (E \ {x₀})] (fun x => (x - x₀) ^ n)) :
    ∀ k ≤ n, c k = iteratedDeriv k f x₀ / (Nat.factorial k : ℝ) :=
  uniqueness_of_asymptotic_polynomials f E x₀ n c
    (fun k => iteratedDeriv k f x₀ / (Nat.factorial k : ℝ)) hacc hc htaylor

-- Zone 6: Non-Vacuity Witness
/--
Concrete witness showing the hypotheses of `uniqueness_of_asymptotic_polynomials` are
simultaneously satisfiable: `E = Set.univ`, `x₀ = 0`, `n = 1`, `f = id`, `c = d = (0, 1, 0, ...)`.
-/
example :
    ∃ (f : ℝ → ℝ) (E : Set ℝ) (x₀ : ℝ) (n : ℕ) (c d : ℕ → ℝ),
      AccPt x₀ (Filter.principal E) ∧
      ((fun x => f x - asympPoly c n x₀ x) =o[nhdsWithin x₀ (E \ {x₀})]
        (fun x => (x - x₀) ^ n)) ∧
      ((fun x => f x - asympPoly d n x₀ x) =o[nhdsWithin x₀ (E \ {x₀})]
        (fun x => (x - x₀) ^ n)) ∧
      (∀ k ≤ n, c k = d k) := by
  let c : ℕ → ℝ := fun k => if k = 1 then 1 else 0
  have hacc : AccPt (0 : ℝ) (Filter.principal Set.univ) := by
    rw [accPt_principal_iff_clusterPt]
    have hgt : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsGT_neBot 0
    have hsub : Set.Ioi (0 : ℝ) ⊆ Set.univ \ {0} := fun x hx => ⟨Set.mem_univ _, ne_of_gt hx⟩
    exact ClusterPt.mono hgt (Filter.principal_mono.mpr hsub)
  have hzero : ∀ x : ℝ, id x - asympPoly c 1 0 x = 0 := by
    intro x
    simp [asympPoly, c]
  have ho : (fun x : ℝ => id x - asympPoly c 1 0 x) =o[nhdsWithin (0 : ℝ) (Set.univ \ {0})]
      (fun x : ℝ => (x - 0) ^ 1) := by
    rw [show (fun x : ℝ => id x - asympPoly c 1 0 x) = fun _ => 0 from funext hzero]
    exact Asymptotics.isLittleO_zero _ _
  refine ⟨id, Set.univ, 0, 1, c, c, hacc, ho, ho, ?_⟩
  exact uniqueness_of_asymptotic_polynomials id Set.univ 0 1 c c hacc ho ho

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.uniqueness_of_asymptotic_polynomials' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniqueness_of_asymptotic_polynomials

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.asymptotic_polynomial_eq_taylor_coeffs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms asymptotic_polynomial_eq_taylor_coeffs

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3
