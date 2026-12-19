-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 2 - Limit of a Function
# Target: Base-Limit Definitions & General Properties of Limits over a Base (Parts 1–3)
# Markdown Proof: [[Proof of General Limit Properties]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 3, Section 3.2 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: This module defines and exports the canonical Chapter 2 filter-base
  limit vocabulary (`IsFilterBase`, `UltimatelyOverBase`, `TendstoOverBase`,
  `UltimatelyBoundedBase`, `IsInfinitesimalBase`) and formalizes all three parts of
  General Properties of Limits over a Base.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2

-- Zone 3: Canonical Base-Limit Definitions (Exported for Chapter 2)

/--
A family `B` of subsets of `X` is a **filter base** on `X` if:
1. `B` is nonempty;
2. every element of `B` is nonempty;
3. for any `B₁, B₂ ∈ B`, there exists `B₀ ∈ B` such that `B₀ ⊆ B₁ ∩ B₂`.
-/
def IsFilterBase {X : Type*} (B : Set (Set X)) : Prop :=
  B.Nonempty ∧
  (∀ s ∈ B, s.Nonempty) ∧
  (∀ s₁ ∈ B, ∀ s₂ ∈ B, ∃ s ∈ B, s ⊆ s₁ ∩ s₂)

/--
A predicate `P : X → Prop` holds **ultimately over the base** `B` if there exists `s ∈ B`
such that `P x` holds for all `x ∈ s`.
-/
def UltimatelyOverBase {X : Type*} (B : Set (Set X)) (P : X → Prop) : Prop :=
  ∃ s ∈ B, ∀ x ∈ s, P x

/--
A function `f : X → ℝ` **tends to** `A ∈ ℝ` **over the base** `B` (`lim_B f(x) = A`) if
for every `ε > 0`, `|f x - A| < ε` holds ultimately over `B`.
-/
def TendstoOverBase {X : Type*} (B : Set (Set X)) (f : X → ℝ) (A : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → UltimatelyOverBase B (fun x => |f x - A| < ε)

/--
A function `f : X → ℝ` is **ultimately bounded over the base** `B` if there exists `C > 0`
such that `|f x| ≤ C` holds ultimately over `B`.
-/
def UltimatelyBoundedBase {X : Type*} (B : Set (Set X)) (f : X → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ UltimatelyOverBase B (fun x => |f x| ≤ C)

/--
A function `α : X → ℝ` is **infinitesimal over the base** `B` if `α(x) → 0` over `B`.
-/
def IsInfinitesimalBase {X : Type*} (B : Set (Set X)) (α : X → ℝ) : Prop :=
  TendstoOverBase B α 0

-- Zone 5: Primary Target Theorems

section Theorem1

/--
Theorem 1: If `f(x) = c` ultimately over the base `B`, then `lim_B f(x) = c`.
-/
theorem theorem1_ultimately_constant_tendsto
    {X : Type*}
    (B : Set (Set X))
    (f : X → ℝ)
    (c : ℝ)
    (h_const : UltimatelyOverBase B (fun x => f x = c)) :
    TendstoOverBase B f c := by
  rcases h_const with ⟨B₀, hB₀, h_eq⟩
  intro ε hε
  refine ⟨B₀, hB₀, ?_⟩
  intro x hx
  calc
    |f x - c| = |c - c| := by rw [h_eq x hx]
    _ = 0 := by norm_num
    _ < ε := hε

end Theorem1

section Theorem2

/--
Theorem 2: If `f` possesses a finite limit `A ∈ ℝ` over the base `B`,
then `f` is ultimately bounded over `B`.
-/
theorem theorem2_tendsto_ultimately_bounded
    {X : Type*}
    (B : Set (Set X))
    (f : X → ℝ)
    (A : ℝ)
    (h_lim : TendstoOverBase B f A) :
    UltimatelyBoundedBase B f := by
  rcases h_lim 1 (by norm_num) with ⟨B₁, hB₁, h_bound⟩
  let C : ℝ := |A| + 1
  have hC_pos : 0 < C := by
    dsimp [C]
    have h_abs : 0 ≤ |A| := abs_nonneg A
    linarith
  refine ⟨C, hC_pos, B₁, hB₁, ?_⟩
  intro x hx
  have h_dist : |f x - A| < 1 := h_bound x hx
  have h_rev : |f x| - |A| ≤ |f x - A| := abs_sub_abs_le_abs_sub (f x) A
  dsimp [C]
  linarith

end Theorem2

section Theorem3

/--
Theorem 3: Uniqueness of limits over a filter base. If `B` is a filter base on `X`
and `f` converges to both `A₁` and `A₂` over `B`, then `A₁ = A₂`.
-/
theorem theorem3_limit_unique
    {X : Type*}
    (B : Set (Set X))
    (f : X → ℝ)
    (A₁ A₂ : ℝ)
    (hB : IsFilterBase B)
    (h_lim₁ : TendstoOverBase B f A₁)
    (h_lim₂ : TendstoOverBase B f A₂) :
    A₁ = A₂ := by
  by_contra h_ne
  have h_pos : 0 < |A₁ - A₂| := abs_pos.mpr (sub_ne_zero.mpr h_ne)
  let ε : ℝ := |A₁ - A₂| / 2
  have hε : 0 < ε := by
    dsimp [ε]
    linarith
  rcases h_lim₁ ε hε with ⟨B₁, hB₁, h₁⟩
  rcases h_lim₂ ε hε with ⟨B₂, hB₂, h₂⟩
  rcases hB.2.2 B₁ hB₁ B₂ hB₂ with ⟨B₀, hB₀, h_sub⟩
  rcases hB.2.1 B₀ hB₀ with ⟨x₀, hx₀⟩
  have hx₀₁ : x₀ ∈ B₁ := (h_sub hx₀).1
  have hx₀₂ : x₀ ∈ B₂ := (h_sub hx₀).2
  have h_d₁ : |f x₀ - A₁| < ε := h₁ x₀ hx₀₁
  have h_d₂ : |f x₀ - A₂| < ε := h₂ x₀ hx₀₂
  have h_tri : |A₁ - A₂| ≤ |f x₀ - A₁| + |f x₀ - A₂| := by
    calc
      |A₁ - A₂| = |(A₁ - f x₀) + (f x₀ - A₂)| := by
        congr 1
        linarith
      _ ≤ |A₁ - f x₀| + |f x₀ - A₂| := abs_add_le _ _
      _ = |f x₀ - A₁| + |f x₀ - A₂| := by rw [abs_sub_comm]
  have h_two_eps : 2 * ε = |A₁ - A₂| := by
    dsimp [ε]
    linarith
  linarith

end Theorem3

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the filter-base definitions and all three theorem premises are jointly
satisfiable by the tail filter base on `ℕ` and the ultimately constant function `f(n) = 1` (`n > 0`).
-/
lemma general_limit_properties_base_witness :
    ∃ (B : Set (Set ℕ)) (f : ℕ → ℝ) (c : ℝ),
      IsFilterBase B ∧
      UltimatelyOverBase B (fun n => f n = c) ∧
      TendstoOverBase B f c ∧
      UltimatelyBoundedBase B f := by
  let B : Set (Set ℕ) := {s | ∃ N : ℕ, ∀ n : ℕ, N < n → n ∈ s}
  let f : ℕ → ℝ := fun n => if n = 0 then 0 else 1
  have hB : IsFilterBase B := by
    refine ⟨⟨Set.univ, 0, fun _ _ => trivial⟩, ?_, ?_⟩
    · rintro s ⟨N, hN⟩
      exact ⟨N + 1, hN (N + 1) (Nat.lt_succ_self N)⟩
    · rintro s₁ ⟨N₁, hN₁⟩ s₂ ⟨N₂, hN₂⟩
      refine ⟨s₁ ∩ s₂, ⟨max N₁ N₂, fun n hn => ?_⟩, fun _ hx => hx⟩
      exact ⟨hN₁ n (lt_of_le_of_lt (le_max_left N₁ N₂) hn),
             hN₂ n (lt_of_le_of_lt (le_max_right N₁ N₂) hn)⟩
  have h_const : UltimatelyOverBase B (fun n => f n = 1) := by
    refine ⟨{n : ℕ | 0 < n}, ⟨0, fun n hn => hn⟩, ?_⟩
    intro n hn
    dsimp [f]
    simp [Nat.ne_of_gt hn]
  have h_lim : TendstoOverBase B f 1 := theorem1_ultimately_constant_tendsto B f 1 h_const
  have h_bdd : UltimatelyBoundedBase B f := theorem2_tendsto_ultimately_bounded B f 1 h_lim
  exact ⟨B, f, 1, hB, h_const, h_lim, h_bdd⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.theorem1_ultimately_constant_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms theorem1_ultimately_constant_tendsto

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.theorem2_tendsto_ultimately_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms theorem2_tendsto_ultimately_bounded

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.theorem3_limit_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms theorem3_limit_unique

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.general_limit_properties_base_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms general_limit_properties_base_witness

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2
