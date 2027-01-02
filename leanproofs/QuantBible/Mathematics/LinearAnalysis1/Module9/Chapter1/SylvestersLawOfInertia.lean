-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Subsingleton
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 9 - Multilinearity and Determinants / Chapter 1
# Target: Theorem: Sylvester's Law of Inertia for Real Quadratic Forms
# Markdown Proof: [[Proof of Sylvesters Law of Inertia for Real Quadratic Forms]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., Chapter 10
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The vector space `V` is formalized with `[AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]`
  and two bases `e f : Module.Basis (Fin n) ℝ V` with `0 < n` diagonalizing the symmetric
  bilinear form `ρ : LinearMap.BilinForm ℝ V`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1

open scoped BigOperators

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- (None required; uses Mathlib's `LinearMap.BilinForm`, `Module.Basis`, and `Module.finrank`.)

-- Zone 4: Private Algebraic Helper Lemmas
/--
For any finite family of scalars `d : Fin n → ℝ`, the counts of positive, negative,
and zero entries sum to `n`.
-/
private lemma card_pos_neg_zero {n : ℕ} (d : Fin n → ℝ) :
    (Finset.univ.filter (fun j : Fin n => 0 < d j)).card +
      (Finset.univ.filter (fun j : Fin n => d j < 0)).card +
      (Finset.univ.filter (fun j : Fin n => d j = 0)).card = n := by
  have hdisj1 : Disjoint (Finset.univ.filter (fun j : Fin n => 0 < d j))
      (Finset.univ.filter (fun j : Fin n => d j < 0)) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2; linarith
  have hdisj2 : Disjoint (Finset.univ.filter (fun j : Fin n => 0 < d j) ∪
      Finset.univ.filter (fun j : Fin n => d j < 0))
      (Finset.univ.filter (fun j : Fin n => d j = 0)) := by
    rw [Finset.disjoint_left]
    intro j hj h0
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj h0
    rcases hj with h | h <;> linarith
  rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2]
  have hunion : (Finset.univ.filter (fun j : Fin n => 0 < d j) ∪
      Finset.univ.filter (fun j : Fin n => d j < 0)) ∪
      Finset.univ.filter (fun j : Fin n => d j = 0) = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy 0 (d j) with h | h | h
    · left; left; exact h
    · right; exact h.symm
    · left; right; exact h
  rw [hunion, Finset.card_univ, Fintype.card_fin]

/--
The `finrank` of the span of a subset of a basis equals the cardinality of the index subset.
-/
private lemma finrank_span_basis_subset {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n)) :
    Module.finrank ℝ (Submodule.span ℝ (b '' (S : Set (Fin n)))) = S.card := by
  have hli : LinearIndependent ℝ (fun i : S => b i.val) :=
    b.linearIndependent.comp Subtype.val Subtype.val_injective
  have hrange : Set.range (fun i : S => b i.val) = b '' (S : Set (Fin n)) := by
    ext v
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, Subtype.exists, exists_prop]
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe]

/--
Evaluates a diagonal bilinear form on a linear combination of basis vectors.
-/
private lemma bilin_diag_sum {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} (ρ : LinearMap.BilinForm ℝ V) (b : Module.Basis (Fin n) ℝ V) (d : Fin n → ℝ)
    (hdiag : ∀ j k : Fin n, ρ (b j) (b k) = if j = k then d j else 0)
    (S : Finset (Fin n)) (x : Fin n → ℝ) :
    ρ (∑ j ∈ S, x j • b j) (∑ k ∈ S, x k • b k) = ∑ j ∈ S, d j * (x j) ^ 2 := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [map_smul, smul_eq_mul, map_sum, LinearMap.sum_apply]
  have hinner : ∑ j ∈ S, ρ (x j • b j) (b k) = x k * d k := by
    calc
      ∑ j ∈ S, ρ (x j • b j) (b k)
          = ∑ j ∈ S, x j * (if j = k then d j else 0) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hdiag]
      _ = ∑ j ∈ S, if j = k then x j * d j else 0 := by
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      _ = x k * d k := by
            simp [hk]
  rw [hinner]
  ring

/--
Every vector in the span of `b '' S` is a linear combination `∑ j ∈ S, x j • b j`.
-/
private lemma mem_span_basis_subset_exists {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n)) {v : V}
    (hv : v ∈ Submodule.span ℝ (b '' (S : Set (Fin n)))) :
    ∃ x : Fin n → ℝ, v = ∑ j ∈ S, x j • b j := by
  rw [Finsupp.mem_span_image_iff_linearCombination] at hv
  rcases hv with ⟨l, hl_supp, hl_eq⟩
  refine ⟨fun j => l j, ?_⟩
  rw [← hl_eq, Finsupp.linearCombination_apply]
  exact Finsupp.sum_of_support_subset l (by
    intro j hj
    exact Finset.mem_coe.mp (hl_supp hj)) (fun i a => a • b i) (fun _ _ => zero_smul ℝ _)

/--
Inequality direction of Sylvester's Law: the positive count for `e` is at most
the positive count for `f`.
-/
private lemma pos_card_le {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} (ρ : LinearMap.BilinForm ℝ V)
    (e f : Module.Basis (Fin n) ℝ V) (lam mu : Fin n → ℝ)
    (he : ∀ j k : Fin n, ρ (e j) (e k) = if j = k then lam j else 0)
    (hf : ∀ j k : Fin n, ρ (f j) (f k) = if j = k then mu j else 0) :
    (Finset.univ.filter (fun j : Fin n => 0 < lam j)).card ≤
      (Finset.univ.filter (fun k : Fin n => 0 < mu k)).card := by
  let Pe : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => 0 < lam j)
  let Pf : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => 0 < mu k)
  let NZe : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => mu k ≤ 0)
  let VePos : Submodule ℝ V := Submodule.span ℝ (e '' (Pe : Set (Fin n)))
  let VfNonpos : Submodule ℝ V := Submodule.span ℝ (f '' (NZe : Set (Fin n)))
  have hpos : ∀ v ∈ VePos, v ≠ 0 → 0 < ρ v v := by
    intro v hv hne
    rcases mem_span_basis_subset_exists e Pe hv with ⟨x, rfl⟩
    rw [bilin_diag_sum ρ e lam he Pe x]
    have hex : ∃ j ∈ Pe, x j ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (Finset.sum_eq_zero fun j hj => by simp [h j hj])
    rcases hex with ⟨j₀, hj₀, hxj₀⟩
    have hj₀_pos : 0 < lam j₀ := (Finset.mem_filter.mp hj₀).2
    have hterm_pos : 0 < lam j₀ * (x j₀) ^ 2 := by positivity
    calc
      0 < lam j₀ * (x j₀) ^ 2 := hterm_pos
      _ ≤ ∑ j ∈ Pe, lam j * (x j) ^ 2 :=
        Finset.single_le_sum (f := fun j => lam j * (x j) ^ 2) (fun j hj => by
          have hj_pos : 0 < lam j := (Finset.mem_filter.mp hj).2
          positivity) hj₀
  have hnonpos : ∀ v ∈ VfNonpos, ρ v v ≤ 0 := by
    intro v hv
    rcases mem_span_basis_subset_exists f NZe hv with ⟨y, rfl⟩
    rw [bilin_diag_sum ρ f mu hf NZe y]
    refine Finset.sum_nonpos fun k hk => ?_
    have hk_le : mu k ≤ 0 := (Finset.mem_filter.mp hk).2
    exact mul_nonpos_of_nonpos_of_nonneg hk_le (sq_nonneg _)
  have hinf : VePos ⊓ VfNonpos = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    by_contra hne
    have h1 : 0 < ρ v v := hpos v hv.1 hne
    have h2 : ρ v v ≤ 0 := hnonpos v hv.2
    linarith
  have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq VePos VfNonpos
  rw [hinf, finrank_bot, add_zero] at hdim_sum
  have hdim_le : Module.finrank ℝ (VePos ⊔ VfNonpos : Submodule ℝ V) ≤ Module.finrank ℝ V :=
    Submodule.finrank_le (VePos ⊔ VfNonpos)
  have hdim_V : Module.finrank ℝ V = n := by
    rw [Module.finrank_eq_card_basis e, Fintype.card_fin]
  have hdim_Ve : Module.finrank ℝ VePos = Pe.card := finrank_span_basis_subset e Pe
  have hdim_Vf : Module.finrank ℝ VfNonpos = NZe.card := finrank_span_basis_subset f NZe
  have hpart_f : Pf.card + NZe.card = n := by
    have hdisj : Disjoint Pf NZe := by
      rw [Finset.disjoint_filter]
      intro k _ h1 h2; linarith
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : Pf ∪ NZe = Finset.univ := by
      ext k
      simp only [Pf, NZe, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge 0 (mu k)
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  change Pe.card ≤ Pf.card
  omega

-- Zone 5: Primary Target Theorem
/--
Sylvester's Law of Inertia for Real Quadratic Forms: if a symmetric bilinear form `ρ` on a
finite-dimensional nonzero real vector space `V` is diagonalized by two bases `e` and `f`
with diagonal entries `lam` and `mu`, then the numbers of positive, negative, and zero
diagonal entries agree.
-/
theorem sylvesters_law_of_inertia
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} (_h_pos : 0 < n) (ρ : LinearMap.BilinForm ℝ V) (_hρ : ρ.IsSymm)
    (e f : Module.Basis (Fin n) ℝ V) (lam mu : Fin n → ℝ)
    (he : ∀ j k : Fin n, ρ (e j) (e k) = if j = k then lam j else 0)
    (hf : ∀ j k : Fin n, ρ (f j) (f k) = if j = k then mu j else 0) :
    (Finset.univ.filter (fun j : Fin n => 0 < lam j)).card =
        (Finset.univ.filter (fun k : Fin n => 0 < mu k)).card ∧
      (Finset.univ.filter (fun j : Fin n => lam j < 0)).card =
        (Finset.univ.filter (fun k : Fin n => mu k < 0)).card ∧
      (Finset.univ.filter (fun j : Fin n => lam j = 0)).card =
        (Finset.univ.filter (fun k : Fin n => mu k = 0)).card := by
  have hpos_eq :
      (Finset.univ.filter (fun j : Fin n => 0 < lam j)).card =
        (Finset.univ.filter (fun k : Fin n => 0 < mu k)).card :=
    le_antisymm (pos_card_le ρ e f lam mu he hf) (pos_card_le ρ f e mu lam hf he)
  have he_neg : ∀ j k : Fin n, (-ρ) (e j) (e k) = if j = k then -lam j else 0 := by
    intro j k
    simp only [LinearMap.neg_apply, he]
    split_ifs <;> simp
  have hf_neg : ∀ j k : Fin n, (-ρ) (f j) (f k) = if j = k then -mu j else 0 := by
    intro j k
    simp only [LinearMap.neg_apply, hf]
    split_ifs <;> simp
  have hneg_eq :
      (Finset.univ.filter (fun j : Fin n => lam j < 0)).card =
        (Finset.univ.filter (fun k : Fin n => mu k < 0)).card := by
    have h := le_antisymm
      (pos_card_le (-ρ) e f (fun j => -lam j) (fun k => -mu k) he_neg hf_neg)
      (pos_card_le (-ρ) f e (fun k => -mu k) (fun j => -lam j) hf_neg he_neg)
    have hlam : Finset.univ.filter (fun j : Fin n => 0 < -lam j) =
        Finset.univ.filter (fun j : Fin n => lam j < 0) := by
      ext j; simp
    have hmu : Finset.univ.filter (fun k : Fin n => 0 < -mu k) =
        Finset.univ.filter (fun k : Fin n => mu k < 0) := by
      ext k; simp
    rwa [hlam, hmu] at h
  have hpart_e := card_pos_neg_zero lam
  have hpart_f := card_pos_neg_zero mu
  refine ⟨hpos_eq, hneg_eq, ?_⟩
  omega

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the premises and conclusion of `sylvesters_law_of_inertia` are jointly
satisfiable over `ℝ` for `n = 2` via `ρ₀((x₀, x₁), (y₀, y₁)) = x₀ y₀ - x₁ y₁` with the
standard basis `((1, 0), (0, 1))` giving `(1, -1)` and the basis `((2, 1), (1, 2))`
giving `(3, -3)`, both having inertia `(1, 1, 0)`.
-/
lemma sylvesters_law_of_inertia_witness :
    ∃ (ρ : LinearMap.BilinForm ℝ (Fin 2 → ℝ)) (e f : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ))
      (lam mu : Fin 2 → ℝ),
      ρ.IsSymm ∧
      (∀ j k : Fin 2, ρ (e j) (e k) = if j = k then lam j else 0) ∧
      (∀ j k : Fin 2, ρ (f j) (f k) = if j = k then mu j else 0) ∧
      (Finset.univ.filter (fun j : Fin 2 => 0 < lam j)).card = 1 ∧
      (Finset.univ.filter (fun j : Fin 2 => lam j < 0)).card = 1 ∧
      (Finset.univ.filter (fun j : Fin 2 => lam j = 0)).card = 0 := by
  let ρ₀ : LinearMap.BilinForm ℝ (Fin 2 → ℝ) :=
    LinearMap.mk₂ ℝ (fun x y => x 0 * y 0 - x 1 * y 1)
      (fun x x' y => by simp only [Pi.add_apply]; ring)
      (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun x y y' => by simp only [Pi.add_apply]; ring)
      (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  have hsymm : ρ₀.IsSymm :=
    ⟨fun x y => by change x 0 * y 0 - x 1 * y 1 = y 0 * x 0 - y 1 * x 1; ring⟩
  let e₀ : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
  let g : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearEquiv.ofLinearMap
      (LinearMap.pi fun i => match i with
        | 0 => 2 • LinearMap.proj 0 + LinearMap.proj 1
        | 1 => LinearMap.proj 0 + 2 • LinearMap.proj 1)
      (LinearMap.pi fun i => match i with
        | 0 => (2 / 3 : ℝ) • LinearMap.proj 0 + (-1 / 3 : ℝ) • LinearMap.proj 1
        | 1 => (-1 / 3 : ℝ) • LinearMap.proj 0 + (2 / 3 : ℝ) • LinearMap.proj 1)
      (by ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num)
      (by ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num)
  let f₀ : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := e₀.map g
  let lam₀ : Fin 2 → ℝ := fun i => match i with | 0 => 1 | 1 => -1
  let mu₀ : Fin 2 → ℝ := fun i => match i with | 0 => 3 | 1 => -3
  have he₀ : ∀ j k : Fin 2, ρ₀ (e₀ j) (e₀ k) = if j = k then lam₀ j else 0 := by
    intro j k
    fin_cases j <;> fin_cases k <;> simp [ρ₀, e₀, lam₀]
  have hf₀ : ∀ j k : Fin 2, ρ₀ (f₀ j) (f₀ k) = if j = k then mu₀ j else 0 := by
    intro j k
    fin_cases j <;> fin_cases k <;> simp [ρ₀, f₀, e₀, g, mu₀] <;> norm_num
  have hpos : (Finset.univ.filter (fun j : Fin 2 => 0 < lam₀ j)).card = 1 := by
    have : Finset.univ.filter (fun j : Fin 2 => 0 < lam₀ j) = {0} := by
      ext j; fin_cases j <;> simp [lam₀]
    rw [this, Finset.card_singleton]
  have hneg : (Finset.univ.filter (fun j : Fin 2 => lam₀ j < 0)).card = 1 := by
    have : Finset.univ.filter (fun j : Fin 2 => lam₀ j < 0) = {1} := by
      ext j; fin_cases j <;> simp [lam₀]
    rw [this, Finset.card_singleton]
  have hzero : (Finset.univ.filter (fun j : Fin 2 => lam₀ j = 0)).card = 0 := by
    have : Finset.univ.filter (fun j : Fin 2 => lam₀ j = 0) = ∅ := by
      ext j; fin_cases j <;> simp [lam₀]
    rw [this, Finset.card_empty]
  exact ⟨ρ₀, e₀, f₀, lam₀, mu₀, hsymm, he₀, hf₀, hpos, hneg, hzero⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.sylvesters_law_of_inertia' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sylvesters_law_of_inertia

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.sylvesters_law_of_inertia_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sylvesters_law_of_inertia_witness

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1
