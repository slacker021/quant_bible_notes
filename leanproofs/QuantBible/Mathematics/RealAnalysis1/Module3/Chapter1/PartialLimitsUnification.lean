-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.InferiorAndSuperiorPartialLimits
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.InequalitiesInvolvingLimits
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.BasicPropertiesOfLimits
import Mathlib.Data.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 1 - Limit of a Sequence
# Target: Corollary: Unification of Partial Limits
# Markdown Proof: [[Proof of the Corollary of Partial Limits Proposition]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 3, Section 3.1 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Formalizes the finite real-limit cases of Corollaries 1–3
  using `limInfReal`, `limSupReal`, `IsPartialLimit`, `ConvergesTo`, and `squeeze_theorem`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1

-- Zone 3: Helper Lemmas

section Helpers

private lemma le_tailSup_self {x : ℕ → ℝ} {M : ℝ} (hM : ∀ n, x n ≤ M) (n : ℕ) :
    x n ≤ tailSup x n := by
  have hbdd : BddAbove (Set.range fun k => x (n + k)) :=
    ⟨M, by rintro _ ⟨k, rfl⟩; exact hM (n + k)⟩
  rw [tailSup]
  exact le_csSup hbdd ⟨0, by simp⟩

private lemma tailInf_le_self {x : ℕ → ℝ} {m : ℝ} (hm : ∀ n, m ≤ x n) (n : ℕ) :
    tailInf x n ≤ x n := by
  have hbdd : BddBelow (Set.range fun k => x (n + k)) :=
    ⟨m, by rintro _ ⟨k, rfl⟩; exact hm (n + k)⟩
  rw [tailInf]
  exact csInf_le hbdd ⟨0, by simp⟩

private lemma tailSup_conv {x : ℕ → ℝ} {m M : ℝ}
    (hm : ∀ n, m ≤ x n) (hM : ∀ n, x n ≤ M) :
    ConvergesTo (tailSup x) (limSupReal x) := by
  have hbdd : BddBelow (Set.range (tailSup x)) :=
    ⟨m, by rintro _ ⟨n, rfl⟩; exact le_trans (hm n) (le_tailSup_self hM n)⟩
  have hanti : Antitone (tailSup x) := by
    intro a b hab
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨k, rfl⟩
    have hbdd_a : BddAbove (Set.range fun j => x (a + j)) :=
      ⟨M, by rintro _ ⟨j, rfl⟩; exact hM (a + j)⟩
    exact le_csSup hbdd_a ⟨(b - a) + k, by dsimp only; congr 1; omega⟩
  intro ε hε
  have hlt : limSupReal x < limSupReal x + ε := by linarith
  rcases exists_lt_of_csInf_lt (Set.range_nonempty _) hlt with ⟨_, ⟨N, rfl⟩, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have h_le : limSupReal x ≤ tailSup x n := csInf_le hbdd ⟨n, rfl⟩
  have h_mono : tailSup x n ≤ tailSup x N := hanti (le_of_lt hn)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma tailInf_conv {x : ℕ → ℝ} {m M : ℝ}
    (hm : ∀ n, m ≤ x n) (hM : ∀ n, x n ≤ M) :
    ConvergesTo (tailInf x) (limInfReal x) := by
  have hbdd : BddAbove (Set.range (tailInf x)) :=
    ⟨M, by rintro _ ⟨n, rfl⟩; exact le_trans (tailInf_le_self hm n) (hM n)⟩
  have hmono : Monotone (tailInf x) := by
    intro a b hab
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨k, rfl⟩
    have hbdd_a : BddBelow (Set.range fun j => x (a + j)) :=
      ⟨m, by rintro _ ⟨j, rfl⟩; exact hm (a + j)⟩
    exact csInf_le hbdd_a ⟨(b - a) + k, by dsimp only; congr 1; omega⟩
  intro ε hε
  have hlt : limInfReal x - ε < limInfReal x := by linarith
  rcases exists_lt_of_lt_csSup (Set.range_nonempty _) hlt with ⟨_, ⟨N, rfl⟩, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have h_le : tailInf x n ≤ limInfReal x := le_csSup hbdd ⟨n, rfl⟩
  have h_m : tailInf x N ≤ tailInf x n := hmono (le_of_lt hn)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma subseq_convergesTo {x : ℕ → ℝ} {A : ℝ}
    (hx : ConvergesTo x A) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ConvergesTo (fun k => x (φ k)) A := by
  intro ε hε
  rcases hx ε hε with ⟨N, hN⟩
  refine ⟨N, fun k hk => hN (φ k) (lt_of_lt_of_le hk (hφ.id_le k))⟩

end Helpers

-- Zone 4: Primary Target Theorems

section PartialLimitsUnification

/-- Corollary 2 (Unification of Subsequential Limits): A real sequence `x` converges
to `A` if and only if every strictly increasing subsequence of `x` converges to `A`. -/
theorem convergence_iff_all_subsequences_converge
    (x : ℕ → ℝ) (A : ℝ) :
    ConvergesTo x A ↔ ∀ φ : ℕ → ℕ, StrictMono φ → ConvergesTo (fun k => x (φ k)) A := by
  constructor
  · intro hx φ hφ
    exact subseq_convergesTo hx hφ
  · intro hall
    exact hall id strictMono_id

/-- Corollary 1 (Convergence iff `liminf = limsup`): A bounded real sequence `x`
converges to `A : ℝ` if and only if `limInfReal x = A` and `limSupReal x = A`. -/
theorem convergence_iff_limInf_eq_limSup
    (x : ℕ → ℝ) (m M A : ℝ)
    (hm : ∀ n, m ≤ x n) (hM : ∀ n, x n ≤ M) :
    ConvergesTo x A ↔ limInfReal x = A ∧ limSupReal x = A := by
  constructor
  · intro hx
    have hinf_pl : IsPartialLimit x (limInfReal x) :=
      limInfReal_is_partial_limit x m M hm hM
    have hsup_pl : IsPartialLimit x (limSupReal x) :=
      limSupReal_is_partial_limit x m M hm hM
    rcases hinf_pl with ⟨φ₁, hφ₁, hconv₁⟩
    rcases hsup_pl with ⟨φ₂, hφ₂, hconv₂⟩
    have huniq₁ : limInfReal x = A :=
      part3_limit_unique (fun k => x (φ₁ k)) (limInfReal x) A hconv₁ (subseq_convergesTo hx hφ₁)
    have huniq₂ : limSupReal x = A :=
      part3_limit_unique (fun k => x (φ₂ k)) (limSupReal x) A hconv₂ (subseq_convergesTo hx hφ₂)
    exact ⟨huniq₁, huniq₂⟩
  · rintro ⟨hinf, hsup⟩
    have hi : ConvergesTo (tailInf x) A := by
      rw [← hinf]
      exact tailInf_conv hm hM
    have hs : ConvergesTo (tailSup x) A := by
      rw [← hsup]
      exact tailSup_conv hm hM
    exact squeeze_theorem (tailInf x) x (tailSup x) A 0
      (fun n _ => ⟨tailInf_le_self hm n, le_tailSup_self hM n⟩) hi hs

/-- Corollary 3 (Bolzano-Weierstrass from finite `limsup`): Every bounded real sequence
has a convergent subsequence, obtained directly from `limSupReal_is_partial_limit`. -/
theorem bolzano_weierstrass_from_limSup
    (x : ℕ → ℝ) (m M : ℝ)
    (hm : ∀ n, m ≤ x n) (hM : ∀ n, x n ≤ M) :
    ∃ A : ℝ, IsPartialLimit x A :=
  ⟨limSupReal x, limSupReal_is_partial_limit x m M hm hM⟩

end PartialLimitsUnification

-- Zone 5: Non-Vacuity Witness Lemma

/-- Non-vacuity witness using the constant sequence `x n = 3`. -/
lemma partial_limits_unification_witness :
    ∃ (x : ℕ → ℝ) (m M A : ℝ),
      (∀ n, m ≤ x n) ∧ (∀ n, x n ≤ M) ∧
      ConvergesTo x A ∧
      limInfReal x = A ∧
      limSupReal x = A ∧
      IsPartialLimit x A := by
  let x : ℕ → ℝ := fun _ => 3
  have hm : ∀ n, (3 : ℝ) ≤ x n := fun _ => le_refl 3
  have hM : ∀ n, x n ≤ (3 : ℝ) := fun _ => le_refl 3
  have hconv : ConvergesTo x 3 := by
    intro ε hε
    exact ⟨0, fun _ _ => by dsimp [x]; simp [hε]⟩
  have heq := (convergence_iff_limInf_eq_limSup x 3 3 3 hm hM).mp hconv
  have hbw : IsPartialLimit x 3 := by
    rw [← heq.2]
    exact limSupReal_is_partial_limit x 3 3 hm hM
  exact ⟨x, 3, 3, 3, hm, hM, hconv, heq.1, heq.2, hbw⟩

-- Zone 6: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.convergence_iff_limInf_eq_limSup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms convergence_iff_limInf_eq_limSup

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.convergence_iff_all_subsequences_converge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms convergence_iff_all_subsequences_converge

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.bolzano_weierstrass_from_limSup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bolzano_weierstrass_from_limSup

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1
