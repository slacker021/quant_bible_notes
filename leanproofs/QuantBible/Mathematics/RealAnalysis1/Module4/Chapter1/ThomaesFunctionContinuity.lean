-- Zone 1: Targeted Imports (Granular Mathlib imports only)
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Volume: Real Analysis 1
# Chapter: Module 4 - Continuity, Chapter 1
# Target: Proposition 1 and Proposition 2: Continuity and Discontinuity of Thomae's Function
# Markdown Proof: [[Proof that Thomae's Function is Dense-Irrational Continuous]]
# Primary Source: J. Thomae, *Einleitung in die Theorie der bestimmten Integrale*, 1875, §20;
  W. Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Chapter 4, Example 4.10
  (ISBN: 978-0070542358).
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
Defines Thomae's function (the popcorn function) `R : ℝ → ℝ`, mapping each rational real number
`x = q` (represented in lowest terms with denominator `q.den ≥ 1`) to `1 / q.den`, and mapping
each irrational real number to `0`.

**Reference:** J. Thomae, *Einleitung in die Theorie der bestimmten Integrale*, 1875, §20;
W. Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Chapter 4, Example 4.10
(ISBN: 978-0070542358).
-/
noncomputable def thomae (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ q : ℚ, (q : ℝ) = x then 1 / ((Classical.choose h).den : ℝ) else 0

/--
Verifies that `thomae` evaluates to the reciprocal of the reduced denominator at every rational
argument.
-/
lemma thomae_rat (q : ℚ) : thomae (q : ℝ) = 1 / (q.den : ℝ) := by
  classical
  unfold thomae
  have h_ex : ∃ r : ℚ, (r : ℝ) = (q : ℝ) := ⟨q, rfl⟩
  rw [dite_eq_left h_ex]
  have h_eq : Classical.choose h_ex = q := Rat.cast_injective (Classical.choose_spec h_ex)
  rw [h_eq]

/--
Verifies that `thomae` vanishes at every irrational argument.
-/
lemma thomae_irrational {x : ℝ} (hx : Irrational x) : thomae x = 0 := by
  classical
  unfold thomae
  have h_not_ex : ¬ ∃ q : ℚ, (q : ℝ) = x := hx
  rw [dite_eq_right h_not_ex]

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes that a rational number in `(0, 1)` admits a natural-number numerator `p` satisfying
`1 ≤ p`, `p < q.den`, and `(p : ℝ) / (q.den : ℝ) = (q : ℝ)`.
-/
private lemma rat_mem_Ioo_nat_repr (q : ℚ) (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ p : ℕ, 1 ≤ p ∧ p < q.den ∧ (p : ℝ) / (q.den : ℝ) = (q : ℝ) := by
  have h_den_pos_nat : 0 < q.den := q.den_pos
  have h_den_pos_real : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast h_den_pos_nat
  have h_den_ne : (q.den : ℝ) ≠ 0 := ne_of_gt h_den_pos_real
  have h_cast : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  have h_num_pos_real : (0 : ℝ) < (q.num : ℝ) := by
    have h_gt : (0 : ℝ) < (q.num : ℝ) / (q.den : ℝ) := h_cast ▸ hq.1
    exact (div_pos_iff_of_pos_right h_den_pos_real).mp h_gt
  have h_num_lt_den_real : (q.num : ℝ) < (q.den : ℝ) := by
    have h_lt : (q.num : ℝ) / (q.den : ℝ) < 1 := h_cast ▸ hq.2
    exact (div_lt_one h_den_pos_real).mp h_lt
  have h_num_pos_int : (0 : ℤ) < q.num := by exact_mod_cast h_num_pos_real
  have h_num_lt_den_int : q.num < (q.den : ℤ) := by exact_mod_cast h_num_lt_den_real
  refine ⟨q.num.toNat, ?_, ?_, ?_⟩
  · omega
  · omega
  · have h_toNat : ((q.num.toNat : ℤ) : ℝ) = (q.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (le_of_lt h_num_pos_int)
    have h_toNat' : (q.num.toNat : ℝ) = (q.num : ℝ) := by exact_mod_cast h_toNat
    calc
      (q.num.toNat : ℝ) / (q.den : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by rw [h_toNat']
      _ = (q : ℝ) := h_cast.symm

-- Zone 5: Primary Target Theorems

section Proposition1

/--
Proposition 1: At every rational point `a ∈ (0, 1)`, Thomae's function fails the `ε-δ`
continuity criterion on the domain `(0, 1)`.
-/
theorem thomae_discontinuous_at_rational
    (a : ℝ)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hrat : ∃ q : ℚ, (q : ℝ) = a) :
    ¬ (∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, |x - a| < δ → |thomae x - thomae a| < ε) := by
  intro h_cont
  -- Milestone 1: Extract the rational representation and compute R(a) = 1 / q₀.
  obtain ⟨q₀, hq₀⟩ := hrat
  have h_q₀_pos : (0 : ℝ) < (q₀.den : ℝ) := by exact_mod_cast q₀.den_pos
  have h_q₀_ne : (q₀.den : ℝ) ≠ 0 := ne_of_gt h_q₀_pos
  have h_Ra : thomae a = 1 / (q₀.den : ℝ) := by
    rw [← hq₀, thomae_rat]
  -- Milestone 2: Fix the positive error tolerance ε₀ = 1 / (2 q₀).
  have h_eps0_pos : (0 : ℝ) < 1 / (2 * (q₀.den : ℝ)) := by positivity
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := h_cont (1 / (2 * (q₀.den : ℝ))) h_eps0_pos
  -- Milestone 3: Constrain the neighborhood radius δ' = min(δ, a, 1 - a) inside (0, 1).
  let δ' : ℝ := min δ (min a (1 - a))
  have h_δ'_pos : 0 < δ' := by
    exact lt_min hδ_pos (lt_min ha.1 (by linarith [ha.2]))
  have h_δ'_le_δ : δ' ≤ δ := min_le_left _ _
  have h_δ'_le_a : δ' ≤ a := le_trans (min_le_right _ _) (min_le_left _ _)
  have h_δ'_le_one_sub_a : δ' ≤ 1 - a := le_trans (min_le_right _ _) (min_le_right _ _)
  -- Milestone 4: By density of irrationals, choose ξ ∈ (a - δ', a + δ') \ ℚ.
  obtain ⟨ξ, hξ_irr, hξ_gt, hξ_lt⟩ := exists_irrational_btwn (by linarith : a - δ' < a + δ')
  have hξ_mem : ξ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hξ_dist : |ξ - a| < δ := by
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  -- Milestone 5: Evaluate |R(ξ) - R(a)| = 1 / q₀ and contradict |R(ξ) - R(a)| < 1 / (2 q₀).
  have h_bound : |thomae ξ - thomae a| < 1 / (2 * (q₀.den : ℝ)) :=
    hδ_prop ξ hξ_mem hξ_dist
  have h_Rξ : thomae ξ = 0 := thomae_irrational hξ_irr
  have h_diff : |thomae ξ - thomae a| = 1 / (q₀.den : ℝ) := by
    rw [h_Rξ, h_Ra, zero_sub, abs_neg, abs_of_pos (by positivity)]
  rw [h_diff] at h_bound
  have h_contra : (1 : ℝ) / (2 * (q₀.den : ℝ)) < 1 / (q₀.den : ℝ) := by
    field_simp [h_q₀_ne]
    norm_num
  linarith

end Proposition1

section Proposition2

/--
Proposition 2: At every irrational point `a ∈ (0, 1)`, Thomae's function satisfies the `ε-δ`
continuity criterion on the domain `(0, 1)`.
-/
theorem thomae_continuous_at_irrational
    (a : ℝ)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hirr : Irrational a) :
    ∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, |x - a| < δ → |thomae x - thomae a| < ε := by
  have h_Ra : thomae a = 0 := thomae_irrational hirr
  intro ε hε_pos
  -- Milestone 1: By the Archimedean property, choose N > max(1/ε, 1) so N ≥ 2 and 1/N < ε.
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max (1 / ε) 1)
  have h_one_lt_N_real : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
  have h_N_ge_two : 2 ≤ N := by
    have h_one_lt_N : 1 < N := by exact_mod_cast h_one_lt_N_real
    omega
  have h_N_pos_real : (0 : ℝ) < (N : ℝ) := by linarith
  have h_inv_eps_lt_N : 1 / ε < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
  have h_inv_N_lt_eps : 1 / (N : ℝ) < ε := by
    have h_mul : 1 < ε * (N : ℝ) := by
      have := (div_lt_iff₀ hε_pos).mp h_inv_eps_lt_N
      linarith
    exact (div_lt_iff₀ h_N_pos_real).mpr (by linarith)
  -- Milestone 2: Construct the finite non-empty set S_N of rationals p/q ∈ (0, 1) with q ≤ N.
  let pairs : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 N).product (Finset.Icc 1 N)).filter (fun pq => pq.1 < pq.2)
  let S_N : Finset ℝ := pairs.image (fun pq => (pq.1 : ℝ) / (pq.2 : ℝ))
  have h_half_mem_SN : ((1 : ℝ) / (2 : ℝ)) ∈ S_N := by
    refine Finset.mem_image.mpr ⟨(1, 2), ?_, by norm_num⟩
    refine Finset.mem_filter.mpr ⟨?_, by norm_num⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have h_SN_nonempty : S_N.Nonempty := ⟨(1 : ℝ) / (2 : ℝ), h_half_mem_SN⟩
  -- Milestone 3: Define δ₁ = min_{y ∈ S_N} |y - a| > 0 and δ₂ = min(a, 1 - a) > 0.
  let δ₁ : ℝ := S_N.inf' h_SN_nonempty (fun y => |y - a|)
  have h_δ₁_pos : 0 < δ₁ := by
    refine (Finset.lt_inf'_iff h_SN_nonempty).mpr ?_
    intro y hy
    obtain ⟨pq, _, rfl⟩ := Finset.mem_image.mp hy
    have h_ne : (pq.1 : ℝ) / (pq.2 : ℝ) ≠ a := by
      have h_eq_rat : ((((pq.1 : ℚ) / (pq.2 : ℚ) : ℚ) : ℝ)) = (pq.1 : ℝ) / (pq.2 : ℝ) := by
        push_cast
        rfl
      rw [← h_eq_rat]
      exact (hirr.ne_rat ((pq.1 : ℚ) / (pq.2 : ℚ))).symm
    exact abs_pos.mpr (sub_ne_zero.mpr h_ne)
  let δ₂ : ℝ := min a (1 - a)
  have h_δ₂_pos : 0 < δ₂ := lt_min ha.1 (by linarith [ha.2])
  let δ : ℝ := min δ₁ δ₂
  have h_δ_pos : 0 < δ := lt_min h_δ₁_pos h_δ₂_pos
  have h_δ_le_δ₁ : δ ≤ δ₁ := min_le_left _ _
  -- Milestone 4: Verify |R(x) - R(a)| < ε for all x ∈ (0, 1) with |x - a| < δ.
  refine ⟨δ, h_δ_pos, ?_⟩
  intro x hx_mem hx_dist
  by_cases h_x_rat : ∃ q : ℚ, (q : ℝ) = x
  · obtain ⟨q, hq⟩ := h_x_rat
    have h_q_den_gt_N : N < q.den := by
      by_contra h_not_gt
      have h_q_den_le_N : q.den ≤ N := Nat.le_of_not_lt h_not_gt
      have hq_mem : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := hq.symm ▸ hx_mem
      obtain ⟨p, hp_ge_one, hp_lt_den, hp_eq⟩ := rat_mem_Ioo_nat_repr q hq_mem
      have h_x_in_SN : x ∈ S_N := by
        refine Finset.mem_image.mpr ⟨(p, q.den), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨?_, hp_lt_den⟩
          exact Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨hp_ge_one, le_trans (le_of_lt hp_lt_den) h_q_den_le_N⟩,
             Finset.mem_Icc.mpr ⟨q.den_pos, h_q_den_le_N⟩⟩
        · exact hp_eq.trans hq
      have h_δ₁_le_dist : δ₁ ≤ |x - a| := Finset.inf'_le (fun y => |y - a|) h_x_in_SN
      linarith
    have h_q_den_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
    have h_N_lt_q_den_real : (N : ℝ) < (q.den : ℝ) := by exact_mod_cast h_q_den_gt_N
    have h_Rx : thomae x = 1 / (q.den : ℝ) := by rw [← hq, thomae_rat]
    have h_inv_q_lt_inv_N : 1 / (q.den : ℝ) < 1 / (N : ℝ) :=
      one_div_lt_one_div_of_lt h_N_pos_real h_N_lt_q_den_real
    calc
      |thomae x - thomae a| = |1 / (q.den : ℝ) - 0| := by rw [h_Rx, h_Ra]
      _ = 1 / (q.den : ℝ) := by rw [sub_zero, abs_of_pos (by positivity)]
      _ < 1 / (N : ℝ) := h_inv_q_lt_inv_N
      _ < ε := h_inv_N_lt_eps
  · have h_x_irr : Irrational x := h_x_rat
    have h_Rx : thomae x = 0 := thomae_irrational h_x_irr
    calc
      |thomae x - thomae a| = |0 - 0| := by rw [h_Rx, h_Ra]
      _ = 0 := by norm_num
      _ < ε := hε_pos

end Proposition2

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemmas
/--
Certifies that the premises of `thomae_discontinuous_at_rational` are jointly satisfiable
by `a = 1 / 2 ∈ (0, 1)`, that the domain `(0, 1)` is non-empty, and that `thomae` is
non-constant on `(0, 1)` (witnessed by `1 / 2` and `√2 / 2`).
-/
lemma thomae_discontinuous_at_rational_witness :
    ∃ a : ℝ,
      a ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∃ q : ℚ, (q : ℝ) = a) ∧
      (Set.Ioo (0 : ℝ) 1).Nonempty ∧
      (∃ x₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ x₂ ∈ Set.Ioo (0 : ℝ) 1, thomae x₁ ≠ thomae x₂) := by
  have h_half_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have h_half_rat : ∃ q : ℚ, (q : ℝ) = (1 / 2 : ℝ) := ⟨1 / 2, by norm_num⟩
  have h_sqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h_sqrt2_lt_two : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have h_sqrt2_half_mem : Real.sqrt 2 / 2 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith, by linarith⟩
  have h_sqrt2_half_irr : Irrational (Real.sqrt 2 / 2) :=
    irrational_sqrt_two.div_natCast (by norm_num : (2 : ℕ) ≠ 0)
  have h_ne : thomae (1 / 2 : ℝ) ≠ thomae (Real.sqrt 2 / 2) := by
    rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, thomae_rat,
        thomae_irrational h_sqrt2_half_irr]
    norm_num
  exact ⟨1 / 2, h_half_mem, h_half_rat, ⟨1 / 2, h_half_mem⟩,
    ⟨1 / 2, h_half_mem, Real.sqrt 2 / 2, h_sqrt2_half_mem, h_ne⟩⟩

/--
Certifies that the premises of `thomae_continuous_at_irrational` are jointly satisfiable
by `a = √2 / 2 ∈ (0, 1)`, that the domain `(0, 1)` is non-empty, and that `thomae` is
non-constant on `(0, 1)` (witnessed by `1 / 2` and `√2 / 2`).
-/
lemma thomae_continuous_at_irrational_witness :
    ∃ a : ℝ,
      a ∈ Set.Ioo (0 : ℝ) 1 ∧
      Irrational a ∧
      (Set.Ioo (0 : ℝ) 1).Nonempty ∧
      (∃ x₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ x₂ ∈ Set.Ioo (0 : ℝ) 1, thomae x₁ ≠ thomae x₂) := by
  have h_half_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have h_sqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h_sqrt2_lt_two : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have h_sqrt2_half_mem : Real.sqrt 2 / 2 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith, by linarith⟩
  have h_sqrt2_half_irr : Irrational (Real.sqrt 2 / 2) :=
    irrational_sqrt_two.div_natCast (by norm_num : (2 : ℕ) ≠ 0)
  have h_ne : thomae (1 / 2 : ℝ) ≠ thomae (Real.sqrt 2 / 2) := by
    rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, thomae_rat,
        thomae_irrational h_sqrt2_half_irr]
    norm_num
  exact ⟨Real.sqrt 2 / 2, h_sqrt2_half_mem, h_sqrt2_half_irr, ⟨Real.sqrt 2 / 2, h_sqrt2_half_mem⟩,
    ⟨1 / 2, h_half_mem, Real.sqrt 2 / 2, h_sqrt2_half_mem, h_ne⟩⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.thomae_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms thomae_rat

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.thomae_irrational' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms thomae_irrational

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.thomae_discontinuous_at_rational' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms thomae_discontinuous_at_rational

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.thomae_continuous_at_irrational' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms thomae_continuous_at_irrational

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.thomae_discontinuous_at_rational_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms thomae_discontinuous_at_rational_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.thomae_continuous_at_irrational_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms thomae_continuous_at_irrational_witness

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1
