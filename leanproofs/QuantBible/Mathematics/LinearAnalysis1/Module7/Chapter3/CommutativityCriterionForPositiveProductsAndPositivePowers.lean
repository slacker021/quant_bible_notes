-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7, Chapter 3 - Positive Operators
# Target: Proposition: Commutativity Criterion for Positive Products and Positive Powers
# Markdown Proof: [[Proof of Commutativity Criterion for Positive Products and Positive Powers]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 7, Positive Operators
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, and `[FiniteDimensional 𝕜 V]`, which unify the real and
  complex finite-dimensional inner product space cases.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3

open scoped InnerProductSpace

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that every real eigenvalue of a positive operator is nonnegative.
-/
private lemma positive_eig_nonneg
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {R : V →ₗ[𝕜] V} (hR : R.IsPositive)
    {v : V} {μ : ℝ} (hv : v ≠ 0) (heig : R v = (μ : 𝕜) • v) :
    0 ≤ μ := by
  have h_pos : 0 ≤ RCLike.re (⟪R v, v⟫_𝕜) := hR.2 v
  rw [heig, inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K] at h_pos
  have h_re : RCLike.re ((μ : 𝕜) * (‖v‖ : 𝕜) ^ 2) = μ * ‖v‖ ^ 2 := by
    rw [show (μ : 𝕜) * (‖v‖ : 𝕜) ^ 2 = ((μ * ‖v‖ ^ 2 : ℝ) : 𝕜) by push_cast; ring]
    exact RCLike.ofReal_re (μ * ‖v‖ ^ 2)
  rw [h_re] at h_pos
  have h_norm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  nlinarith

/--
Shows that the product of two commuting symmetric operators is symmetric.
-/
private lemma isSymmetric_mul_of_commute
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {S T : V →ₗ[𝕜] V}
    (hS : S.IsSymmetric) (hT : T.IsSymmetric) (hcomm : S * T = T * S) :
    (S * T).IsSymmetric := by
  intro x y
  calc
    ⟪(S * T) x, y⟫_𝕜 = ⟪S (T x), y⟫_𝕜 := rfl
    _ = ⟪T x, S y⟫_𝕜 := hS (T x) y
    _ = ⟪x, T (S y)⟫_𝕜 := hT x (S y)
    _ = ⟪x, (T * S) y⟫_𝕜 := rfl
    _ = ⟪x, (S * T) y⟫_𝕜 := by rw [← hcomm]

/--
Shows that two eigenvectors of a symmetric operator corresponding to distinct
real eigenvalues are orthogonal.
-/
private lemma eigvec_orthogonal_of_ne
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {S : V →ₗ[𝕜] V} (hS : S.IsSymmetric)
    {u v : V} {α β : ℝ}
    (hu : S u = (α : 𝕜) • u) (hv : S v = (β : 𝕜) • v) (hαβ : α ≠ β) :
    ⟪u, v⟫_𝕜 = 0 := by
  have h_eq : (α : 𝕜) * ⟪u, v⟫_𝕜 = (β : 𝕜) * ⟪u, v⟫_𝕜 := by
    calc
      (α : 𝕜) * ⟪u, v⟫_𝕜 = ⟪(α : 𝕜) • u, v⟫_𝕜 := by
        rw [inner_smul_left, RCLike.conj_ofReal]
      _ = ⟪S u, v⟫_𝕜 := by rw [hu]
      _ = ⟪u, S v⟫_𝕜 := hS u v
      _ = ⟪u, (β : 𝕜) • v⟫_𝕜 := by rw [hv]
      _ = (β : 𝕜) * ⟪u, v⟫_𝕜 := by rw [inner_smul_right]
  have h_diff : (((α - β : ℝ) : 𝕜)) * ⟪u, v⟫_𝕜 = 0 := by
    push_cast
    linear_combination h_eq
  rcases mul_eq_zero.mp h_diff with h_sub | h_inner
  · exfalso
    have : α - β = 0 := RCLike.ofReal_eq_zero.mp h_sub
    exact hαβ (sub_eq_zero.mp this)
  · exact h_inner

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the commutativity criterion for positive products: if `S` and `T` are
positive operators on a finite-dimensional inner product space over `ℝ` or `ℂ`,
then `S * T` is positive if and only if `S * T = T * S`.
-/
theorem commutativity_criterion_for_positive_products
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (S T : V →ₗ[𝕜] V)
    (hS : S.IsPositive)
    (hT : T.IsPositive) :
    (S * T).IsPositive ↔ S * T = T * S := by
  constructor
  · -- Forward direction: `S * T` positive implies `S * T = T * S`.
    intro hST
    ext x
    apply ext_inner_right 𝕜
    intro y
    calc
      ⟪(S * T) x, y⟫_𝕜 = ⟪x, (S * T) y⟫_𝕜 := hST.1 x y
      _ = ⟪x, S (T y)⟫_𝕜 := rfl
      _ = ⟪S x, T y⟫_𝕜 := (hS.1 x (T y)).symm
      _ = ⟪T (S x), y⟫_𝕜 := (hT.1 (S x) y).symm
      _ = ⟪(T * S) x, y⟫_𝕜 := rfl
  · -- Reverse direction: `S * T = T * S` implies `S * T` positive.
    intro hcomm
    refine ⟨isSymmetric_mul_of_commute hS.1 hT.1 hcomm, ?_⟩
    intro v
    classical
    let hn : Module.finrank 𝕜 V = Module.finrank 𝕜 V := rfl
    let e : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V :=
      hS.1.eigenvectorBasis hn
    let μ : Fin (Module.finrank 𝕜 V) → ℝ :=
      hS.1.eigenvalues hn
    let Λ : Finset ℝ := Finset.univ.image μ
    -- Milestone 1: Group the eigenbasis expansion of `v` by distinct eigenvalues of `S`.
    let w : ℝ → V := fun α =>
      ∑ i ∈ Finset.univ.filter (fun i => μ i = α), ⟪e i, v⟫_𝕜 • e i
    have hv_eq : v = ∑ α ∈ Λ, w α := by
      have h_sum_e : v = ∑ i : Fin (Module.finrank 𝕜 V), ⟪e i, v⟫_𝕜 • e i := by
        simpa [OrthonormalBasis.repr_apply_apply] using (e.sum_repr' v).symm
      rw [h_sum_e]
      exact (Finset.sum_fiberwise_of_maps_to (g := μ)
        (fun i _ => Finset.mem_image_of_mem μ (Finset.mem_univ i))
        (fun i => ⟪e i, v⟫_𝕜 • e i)).symm
    -- Milestone 2: Each grouped component `w α` is an eigenvector (or zero) for `S`.
    have hw_eig : ∀ α, S (w α) = (α : 𝕜) • w α := by
      intro α
      simp only [w, map_sum, map_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hμi : μ i = α := (Finset.mem_filter.mp hi).2
      rw [hS.1.apply_eigenvectorBasis hn i]
      change ⟪e i, v⟫_𝕜 • (μ i : 𝕜) • e i = (α : 𝕜) • ⟪e i, v⟫_𝕜 • e i
      rw [hμi, smul_comm]
    -- Milestone 3: Commutativity implies `S (T (w α)) = α • T (w α)`.
    have hSTw_eig : ∀ α, S (T (w α)) = (α : 𝕜) • T (w α) := by
      intro α
      calc
        S (T (w α)) = (S * T) (w α) := rfl
        _ = (T * S) (w α) := by rw [hcomm]
        _ = T (S (w α)) := rfl
        _ = T ((α : 𝕜) • w α) := by rw [hw_eig α]
        _ = (α : 𝕜) • T (w α) := by rw [map_smul]
    -- Milestone 4: Expand `⟪S (T v), v⟫` using orthogonality of distinct eigenspaces.
    have h_inner_eq : ⟪(S * T) v, v⟫_𝕜 = ∑ α ∈ Λ, (α : 𝕜) * ⟪T (w α), w α⟫_𝕜 := by
      calc
        ⟪(S * T) v, v⟫_𝕜 = ⟪S (T (∑ α ∈ Λ, w α)), ∑ β ∈ Λ, w β⟫_𝕜 := by
          rw [hv_eq]; rfl
        _ = ⟪∑ α ∈ Λ, S (T (w α)), ∑ β ∈ Λ, w β⟫_𝕜 := by
          simp only [map_sum]
        _ = ∑ α ∈ Λ, ∑ β ∈ Λ, ⟪S (T (w α)), w β⟫_𝕜 := by
          rw [sum_inner]
          refine Finset.sum_congr rfl ?_
          intro α _
          rw [inner_sum]
        _ = ∑ α ∈ Λ, ⟪S (T (w α)), w α⟫_𝕜 := by
          refine Finset.sum_congr rfl ?_
          intro α hα
          refine Finset.sum_eq_single α ?_ ?_
          · intro β _ hβα
            rw [hSTw_eig α, inner_smul_left, RCLike.conj_ofReal]
            have hTw_eig : S (T (w α)) = (α : 𝕜) • T (w α) := hSTw_eig α
            have h_inner_zero : ⟪T (w α), w β⟫_𝕜 = 0 := by
              have hTw : S (T (w α)) = (α : 𝕜) • T (w α) := hTw_eig
              exact eigvec_orthogonal_of_ne hS.1 hTw (hw_eig β) hβα.symm
            rw [h_inner_zero, mul_zero]
          · intro h_not
            exact absurd hα h_not
        _ = ∑ α ∈ Λ, (α : 𝕜) * ⟪T (w α), w α⟫_𝕜 := by
          refine Finset.sum_congr rfl ?_
          intro α _
          rw [hSTw_eig α, inner_smul_left, RCLike.conj_ofReal]
    -- Milestone 5: Take the real part and verify every summand is nonnegative.
    rw [h_inner_eq, map_sum]
    refine Finset.sum_nonneg ?_
    intro α hα
    rcases Finset.mem_image.mp hα with ⟨i, _, rfl⟩
    have h_μi_nonneg : 0 ≤ μ i :=
      positive_eig_nonneg hS (e.orthonormal.ne_zero i) (hS.1.apply_eigenvectorBasis hn i)
    have h_re_term :
        RCLike.re ((μ i : 𝕜) * ⟪T (w (μ i)), w (μ i)⟫_𝕜)
          = μ i * RCLike.re (⟪T (w (μ i)), w (μ i)⟫_𝕜) := by
      simp [RCLike.mul_re]
    rw [h_re_term]
    exact mul_nonneg h_μi_nonneg (hT.2 (w (μ i)))

/--
Establishes that every positive integer power `T ^ k` (`1 ≤ k`) of a positive
operator `T` on a finite-dimensional inner product space over `ℝ` or `ℂ` is positive.
-/
theorem positivity_of_positive_integer_powers
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (hT : T.IsPositive)
    (k : ℕ)
    (hk : 1 ≤ k) :
    (T ^ k).IsPositive := by
  induction k, hk using Nat.le_induction with
  | base =>
    simpa only [pow_one] using hT
  | succ m hm ih =>
    have h_comm : T * T ^ m = T ^ m * T := by
      rw [← pow_succ', ← pow_succ]
    have h_prod : (T * T ^ m).IsPositive :=
      (commutativity_criterion_for_positive_products T (T ^ m) hT ih).mpr h_comm
    simpa only [pow_succ'] using h_prod

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `commutativity_criterion_for_positive_products` and
`positivity_of_positive_integer_powers` are jointly satisfiable by distinct positive
diagonal operators on `ℝ²` (`EuclideanSpace ℝ (Fin 2)`).
-/
lemma commutativity_criterion_witness :
    ∃ (S T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      S.IsPositive ∧
      T.IsPositive ∧
      S * T = T * S ∧
      S ≠ T ∧
      (∀ k : ℕ, 1 ≤ k → (T ^ k).IsPositive) := by
  let S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![2 * x 0, x 1]
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp [mul_left_comm] }
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![3 * x 0, 4 * x 1]
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp [mul_left_comm] }
  have hS_pos : S.IsPositive := by
    refine ⟨?_, ?_⟩
    · intro x y
      simp [S, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      ring
    · intro x
      simp [S, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hT_pos : T.IsPositive := by
    refine ⟨?_, ?_⟩
    · intro x y
      simp [T, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      ring
    · intro x
      simp [T, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hcomm : S * T = T * S := by
    ext x i
    fin_cases i <;> simp [S, T]
    ring
  have hne : S ≠ T := by
    intro h
    have h0 : S (WithLp.toLp 2 ![1, 0]) 0 = T (WithLp.toLp 2 ![1, 0]) 0 := by rw [h]
    norm_num [S, T] at h0
  refine ⟨S, T, hS_pos, hT_pos, hcomm, hne, ?_⟩
  intro k hk
  exact positivity_of_positive_integer_powers T hT_pos k hk

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.commutativity_criterion_for_positive_products' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms commutativity_criterion_for_positive_products

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.positivity_of_positive_integer_powers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms positivity_of_positive_integer_powers

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.commutativity_criterion_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms commutativity_criterion_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3
