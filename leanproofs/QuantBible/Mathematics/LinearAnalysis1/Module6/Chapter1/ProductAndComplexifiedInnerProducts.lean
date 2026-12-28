-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Linear Analysis 1
# Chapter: Module 6 - Inner Product Spaces / Chapter 1
# Target: Proposition: Product and Complexified Inner Products
# Markdown Proof: [[Proof of Product and Complexified Inner Products]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 6
  (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Part 1 formalizes the finite product inner product over `𝔽` with
  `[RCLike 𝔽]`, where the inner product axioms follow the Markdown convention of linearity in
  the first slot (`ip k (c • u) v = c * ip k u v`). Part 2 formalizes the complexified inner
  product on `V × V` for a real `InnerProductSpace ℝ V` with canonical real inner product.
  Additional Lean-only technical typeclasses: `[RCLike 𝔽]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace ℝ V]`, and `Fin m` indexing.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module6.Chapter1

open BigOperators

-- Zone 3: Novel Domain Definitions and Bridge Lemmas

/--
Defines the componentwise inner product on the finite Cartesian product
`∀ k : Fin m, V k` over a scalar field `𝔽` (`ℝ` or `ℂ`).

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 6,
ISBN: `978-3-031-41025-3`.
-/
def productInner {𝔽 : Type*} [AddCommMonoid 𝔽] {m : ℕ} {V : Fin m → Type*}
    (ip : ∀ k, V k → V k → 𝔽) (u v : ∀ k, V k) : 𝔽 :=
  ∑ k : Fin m, ip k (u k) (v k)

/--
Verifies that `productInner` collapses to the single factor inner product when `m = 1`.
-/
lemma product_inner_one_bridge {𝔽 : Type*} [AddCommMonoid 𝔽] {V : Fin 1 → Type*}
    (ip : ∀ k, V k → V k → 𝔽) (u v : ∀ k, V k) :
    productInner ip u v = ip 0 (u 0) (v 0) := by
  simp [productInner]

/--
Defines the complexified inner product on `V × V` (representing `u + i v`)
associated with a real inner product space `V`.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 6,
ISBN: `978-3-031-41025-3`.
-/
def complexifiedInner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (z₁ z₂ : V × V) : ℂ :=
  ⟨inner ℝ z₁.1 z₂.1 + inner ℝ z₁.2 z₂.2, inner ℝ z₁.2 z₂.1 - inner ℝ z₁.1 z₂.2⟩

/--
Verifies that `complexifiedInner` reduces to the real inner product under the
canonical embedding `u ↦ (u, 0)`.
-/
lemma complexified_inner_real_bridge {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v : V) :
    complexifiedInner (u, (0 : V)) (v, (0 : V)) = (inner ℝ u v : ℂ) := by
  apply Complex.ext
  · simp [complexifiedInner]
  · simp [complexifiedInner]

-- Zone 5: Primary Target Theorems

section Part1ProductInnerProduct

/--
Establishes that the componentwise sum `productInner ip` satisfies all five inner
product axioms (positivity, definiteness, additivity in the first slot, homogeneity
in the first slot, and conjugate symmetry) on the finite product `∀ k : Fin m, V k`.
-/
theorem product_inner_product
    {𝔽 : Type*} [RCLike 𝔽]
    {m : ℕ}
    {V : Fin m → Type*}
    [∀ k, AddCommGroup (V k)]
    [∀ k, Module 𝔽 (V k)]
    (ip : ∀ k, V k → V k → 𝔽)
    (h_pos_re : ∀ k (x : V k), 0 ≤ RCLike.re (ip k x x))
    (h_pos_im : ∀ k (x : V k), RCLike.im (ip k x x) = 0)
    (h_def : ∀ k (x : V k), ip k x x = 0 ↔ x = 0)
    (h_add : ∀ k (x y z : V k), ip k (x + y) z = ip k x z + ip k y z)
    (h_smul : ∀ k (c : 𝔽) (x y : V k), ip k (c • x) y = c * ip k x y)
    (h_conj : ∀ k (x y : V k), ip k x y = starRingEnd 𝔽 (ip k y x)) :
    (∀ v : ∀ k, V k, 0 ≤ RCLike.re (productInner ip v v) ∧ RCLike.im (productInner ip v v) = 0) ∧
    (∀ v : ∀ k, V k, productInner ip v v = 0 ↔ v = 0) ∧
    (∀ u v w : ∀ k, V k, productInner ip (u + v) w = productInner ip u w + productInner ip v w) ∧
    (∀ (c : 𝔽) (u v : ∀ k, V k), productInner ip (c • u) v = c * productInner ip u v) ∧
    (∀ u v : ∀ k, V k, productInner ip u v = starRingEnd 𝔽 (productInner ip v u)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Axiom 1: Positivity
    intro v
    constructor
    · rw [productInner, map_sum]
      exact Finset.sum_nonneg (fun k _ => h_pos_re k (v k))
    · rw [productInner, map_sum]
      exact Finset.sum_eq_zero (fun k _ => h_pos_im k (v k))
  · -- Axiom 2: Definiteness
    intro v
    constructor
    · intro h_sum
      have h_re_zero : ∑ k : Fin m, RCLike.re (ip k (v k) (v k)) = 0 := by
        have h_eq : RCLike.re (productInner ip v v) = 0 := by
          rw [h_sum, map_zero]
        rw [productInner, map_sum] at h_eq
        exact h_eq
      have h_term_re : ∀ k : Fin m, RCLike.re (ip k (v k) (v k)) = 0 := by
        intro k
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h_pos_re j (v j))).mp h_re_zero k
          (Finset.mem_univ k)
      funext k
      have h_ip_zero : ip k (v k) (v k) = 0 := by
        apply RCLike.ext
        · simpa using h_term_re k
        · simpa using h_pos_im k (v k)
      exact (h_def k (v k)).mp h_ip_zero
    · intro hv
      subst hv
      rw [productInner]
      exact Finset.sum_eq_zero (fun k _ => (h_def k 0).mpr rfl)
  · -- Axiom 3: Additivity in the first slot
    intro u v w
    calc
      productInner ip (u + v) w
          = ∑ k : Fin m, ip k (u k + v k) (w k) := rfl
      _ = ∑ k : Fin m, (ip k (u k) (w k) + ip k (v k) (w k)) := by
            refine Finset.sum_congr rfl (fun k _ => h_add k (u k) (v k) (w k))
      _ = ∑ k : Fin m, ip k (u k) (w k) + ∑ k : Fin m, ip k (v k) (w k) := by
            rw [Finset.sum_add_distrib]
      _ = productInner ip u w + productInner ip v w := rfl
  · -- Axiom 4: Homogeneity in the first slot
    intro c u v
    calc
      productInner ip (c • u) v
          = ∑ k : Fin m, ip k (c • u k) (v k) := rfl
      _ = ∑ k : Fin m, c * ip k (u k) (v k) := by
            refine Finset.sum_congr rfl (fun k _ => h_smul k c (u k) (v k))
      _ = c * ∑ k : Fin m, ip k (u k) (v k) := by
            rw [Finset.mul_sum]
      _ = c * productInner ip u v := rfl
  · -- Axiom 5: Conjugate symmetry
    intro u v
    calc
      productInner ip u v
          = ∑ k : Fin m, ip k (u k) (v k) := rfl
      _ = ∑ k : Fin m, starRingEnd 𝔽 (ip k (v k) (u k)) := by
            refine Finset.sum_congr rfl (fun k _ => h_conj k (u k) (v k))
      _ = starRingEnd 𝔽 (∑ k : Fin m, ip k (v k) (u k)) := by
            rw [map_sum]
      _ = starRingEnd 𝔽 (productInner ip v u) := rfl

end Part1ProductInnerProduct

section Part2ComplexifiedInnerProduct

/--
Establishes that `complexifiedInner` satisfies all five complex inner product axioms
on `V × V` (representing `V_ℂ = {u + i v : u, v ∈ V}`), extends the real inner product
under `u ↦ (u, 0)`, and satisfies `‖u + i v‖_ℂ² = ‖u‖² + ‖v‖²`.
-/
theorem complexified_inner_product
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    (∀ z : V × V, 0 ≤ (complexifiedInner z z).re ∧ (complexifiedInner z z).im = 0) ∧
    (∀ z : V × V, complexifiedInner z z = 0 ↔ z = 0) ∧
    (∀ z₁ z₂ z₃ : V × V,
      complexifiedInner (z₁ + z₂) z₃ = complexifiedInner z₁ z₃ + complexifiedInner z₂ z₃) ∧
    (∀ (c : ℂ) (z₁ z₂ : V × V),
      complexifiedInner (c.re • z₁.1 - c.im • z₁.2, c.re • z₁.2 + c.im • z₁.1) z₂ =
        c * complexifiedInner z₁ z₂) ∧
    (∀ z₁ z₂ : V × V, complexifiedInner z₁ z₂ = starRingEnd ℂ (complexifiedInner z₂ z₁)) ∧
    (∀ u v : V, complexifiedInner (u, (0 : V)) (v, (0 : V)) = (inner ℝ u v : ℂ)) ∧
    (∀ u v : V, (complexifiedInner (u, v) (u, v)).re = ‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Axiom 1: Positivity
    intro z
    constructor
    · simp only [complexifiedInner]
      exact add_nonneg real_inner_self_nonneg real_inner_self_nonneg
    · simp only [complexifiedInner]
      rw [real_inner_comm z.2 z.1, sub_self]
  · -- Axiom 2: Definiteness
    intro z
    constructor
    · intro hz
      have h_re : inner ℝ z.1 z.1 + inner ℝ z.2 z.2 = 0 := by
        simpa [complexifiedInner] using congrArg Complex.re hz
      have h1 : 0 ≤ inner ℝ z.1 z.1 := real_inner_self_nonneg
      have h2 : 0 ≤ inner ℝ z.2 z.2 := real_inner_self_nonneg
      have hz1 : inner ℝ z.1 z.1 = 0 := by linarith
      have hz2 : inner ℝ z.2 z.2 = 0 := by linarith
      exact Prod.ext (inner_self_eq_zero.mp hz1) (inner_self_eq_zero.mp hz2)
    · intro hz
      subst hz
      apply Complex.ext <;> simp [complexifiedInner]
  · -- Axiom 3: Additivity in the first slot
    intro z₁ z₂ z₃
    apply Complex.ext
    · simp only [complexifiedInner, Prod.fst_add, Prod.snd_add, inner_add_left, Complex.add_re]
      ring
    · simp only [complexifiedInner, Prod.fst_add, Prod.snd_add, inner_add_left, Complex.add_im]
      ring
  · -- Axiom 4: Homogeneity in the first slot
    intro c z₁ z₂
    apply Complex.ext
    · simp only [complexifiedInner, inner_sub_left, inner_add_left, inner_smul_left,
        RCLike.conj_to_real, Complex.mul_re]
      ring
    · simp only [complexifiedInner, inner_sub_left, inner_add_left, inner_smul_left,
        RCLike.conj_to_real, Complex.mul_im]
      ring
  · -- Axiom 5: Conjugate symmetry
    intro z₁ z₂
    apply Complex.ext
    · simp only [complexifiedInner, Complex.conj_re]
      rw [real_inner_comm z₂.1 z₁.1, real_inner_comm z₂.2 z₁.2]
    · simp only [complexifiedInner, Complex.conj_im]
      rw [real_inner_comm z₂.2 z₁.1, real_inner_comm z₂.1 z₁.2]
      ring
  · -- Extension of the real inner product
    intro u v
    exact complexified_inner_real_bridge u v
  · -- Induced squared norm formula
    intro u v
    simp only [complexifiedInner, real_inner_self_eq_norm_sq]

end Part2ComplexifiedInnerProduct

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the hypotheses of both parts are simultaneously satisfied by explicit
non-degenerate models: `m = 2` with `V_1 = V_2 = ℝ` for Part 1, and `V = ℝ` for Part 2.
-/
lemma product_and_complexified_witness :
    productInner (m := 2) (V := fun _ => ℝ) (fun _ x y => x * y) ![1, 0] ![1, 1] = (1 : ℝ) ∧
    complexifiedInner ((1 : ℝ), (1 : ℝ)) ((1 : ℝ), (-1 : ℝ)) = ⟨0, 2⟩ ∧
    (complexifiedInner ((1 : ℝ), (1 : ℝ)) ((1 : ℝ), (1 : ℝ))).re = (2 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [productInner, Fin.sum_univ_two]
  · apply Complex.ext
    · simp [complexifiedInner]
    · simp [complexifiedInner]
      norm_num
  · simp [complexifiedInner]
    norm_num

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.LinearAnalysis1.Module6.Chapter1.product_inner_one_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms product_inner_one_bridge

/--
info: 'QuantBible.LinearAnalysis1.Module6.Chapter1.complexified_inner_real_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complexified_inner_real_bridge

/--
info: 'QuantBible.LinearAnalysis1.Module6.Chapter1.product_inner_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms product_inner_product

/--
info: 'QuantBible.LinearAnalysis1.Module6.Chapter1.complexified_inner_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complexified_inner_product

/--
info: 'QuantBible.LinearAnalysis1.Module6.Chapter1.product_and_complexified_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms product_and_complexified_witness

end QuantBible.LinearAnalysis1.Module6.Chapter1
