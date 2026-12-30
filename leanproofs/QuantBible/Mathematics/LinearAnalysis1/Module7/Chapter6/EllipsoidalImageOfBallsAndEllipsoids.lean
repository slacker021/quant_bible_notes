-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.SingularValueDecompositionForLinearMaps

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 6 (Consequences of Singular Value Decomposition)
# Target: Proposition: Ellipsoidal Image of Balls and Ellipsoids under Invertible Operators
# Markdown Proof: [[Proof of Ellipsoidal Image of Balls and Ellipsoids under Invertible Operators.md]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 7E (Consequences of Singular Value Decomposition)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 over an
  arbitrary scalar field `𝕜` satisfying `[RCLike 𝕜]` (covering both `ℝ` and `ℂ`).
  Additional Lean-only technical typeclasses: `[NormedAddCommGroup V]`, `[InnerProductSpace 𝕜 V]`,
  `[FiniteDimensional 𝕜 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6

open QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5

-- Zone 3: Novel Domain Definitions and Bridge Lemmas

/--
Defines the open ellipsoid in a finite-dimensional inner product space `V` with
principal axes `s k • f k` determined by an orthonormal basis `f : OrthonormalBasis (Fin n) 𝕜 V`
and strictly positive semi-axis lengths `s : Fin n → ℝ`.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 7E.
-/
def Ellipsoid
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {n : ℕ}
    (f : OrthonormalBasis (Fin n) 𝕜 V)
    (s : Fin n → ℝ) : Set V :=
  {v : V | ∑ k : Fin n, ‖inner 𝕜 (f k) v‖ ^ 2 / (s k) ^ 2 < 1}

/--
Predicate asserting that a subset `E ⊆ V` is an open ellipsoid in `V`, meaning there
exist an orthonormal basis `f` of `V` indexed by `Fin (Module.finrank 𝕜 V)` and strictly
positive real semi-axes `s` such that `E = Ellipsoid f s`.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 7E.
-/
def IsEllipsoid
    (𝕜 : Type*) [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (E : Set V) : Prop :=
  ∃ (f : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V)
    (s : Fin (Module.finrank 𝕜 V) → ℝ),
    (∀ k, 0 < s k) ∧ E = Ellipsoid f s

/--
Verifies that `Ellipsoid` with all semi-axes equal to `1` coincides with the canonical
open unit ball `Metric.ball 0 1` by Parseval's identity.
-/
lemma ellipsoid_ones_eq_ball
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {n : ℕ}
    (f : OrthonormalBasis (Fin n) 𝕜 V) :
    Ellipsoid f (fun _ => (1 : ℝ)) = Metric.ball (0 : V) 1 := by
  ext v
  simp only [Ellipsoid, Set.mem_ofPred_eq, one_pow, div_one, Metric.mem_ball, dist_zero_right]
  have h_parseval : ∑ k : Fin n, ‖inner 𝕜 (f k) v‖ ^ 2 = ‖v‖ ^ 2 := by
    exact f.sum_sq_norm_inner_right v
  rw [h_parseval]
  constructor
  · intro h_sq
    nlinarith [norm_nonneg v]
  · intro h_lt
    nlinarith [norm_nonneg v]

-- Zone 4: Private Algebraic Helper Lemmas

/--
Shows that if `T` is expressed via an orthonormal family `e : Fin m → V` with
`T v = ∑ k, (s k : 𝕜) • (inner 𝕜 (e k) v • f k)` and `T` is injective, then
`m = Module.finrank 𝕜 V`.
-/
private lemma svd_count_eq_finrank
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (h_inj : Function.Injective T)
    (m : ℕ)
    (h_le : m ≤ Module.finrank 𝕜 V)
    (s : Fin m → ℝ)
    (e f : Fin m → V)
    (h_svd : ∀ v : V, T v = ∑ k : Fin m, (s k : 𝕜) • (inner 𝕜 (e k) v • f k)) :
    m = Module.finrank 𝕜 V := by
  by_contra h_ne
  have h_lt : m < Module.finrank 𝕜 V := lt_of_le_of_ne h_le h_ne
  let L : V →ₗ[𝕜] (Fin m → 𝕜) :=
    { toFun := fun v k => inner 𝕜 (e k) v
      map_add' := fun x y => by ext k; exact inner_add_right (e k) x y
      map_smul' := fun c x => by ext k; exact inner_smul_right (e k) x c }
  have h_rank_lt : Module.finrank 𝕜 (Fin m → 𝕜) < Module.finrank 𝕜 V := by
    simpa [Module.finrank_fin_fun] using h_lt
  have h_not_inj : ¬ Function.Injective L := by
    intro hL_inj
    have := LinearMap.finrank_le_finrank_of_injective hL_inj
    omega
  have h_exists_ne_zero : ∃ v : V, v ≠ 0 ∧ L v = 0 := by
    by_contra h_all
    push Not at h_all
    apply h_not_inj
    intro x y hxy
    have hsub : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    by_contra hne
    exact h_all (x - y) (sub_ne_zero.mpr hne) hsub
  rcases h_exists_ne_zero with ⟨v, hv_ne, hv_L⟩
  have hTv : T v = 0 := by
    rw [h_svd v]
    apply Finset.sum_eq_zero
    intro k _
    have hk : inner 𝕜 (e k) v = 0 := congr_fun hv_L k
    simp [hk]
  exact hv_ne (h_inj (by rw [hTv, map_zero]))

/--
Shows that for an operator `T` with full SVD representation
`T v = ∑ k, (s k : 𝕜) • (inner 𝕜 (e k) v • f k)` on orthonormal bases `e, f`
and strictly positive singular values `s`, the image of the open unit ball equals
`Ellipsoid f s`.
-/
private lemma image_ball_eq_ellipsoid_of_svd
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {n : ℕ}
    (T : V →ₗ[𝕜] V)
    (e f : OrthonormalBasis (Fin n) 𝕜 V)
    (s : Fin n → ℝ)
    (h_pos : ∀ k : Fin n, 0 < s k)
    (h_svd : ∀ v : V, T v = ∑ k : Fin n, (s k : 𝕜) • (inner 𝕜 (e k) v • f k)) :
    T '' Metric.ball (0 : V) 1 = Ellipsoid f s := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    simp only [Metric.mem_ball, dist_zero_right] at hv
    simp only [Ellipsoid, Set.mem_ofPred_eq]
    have h_inner : ∀ k : Fin n, inner 𝕜 (f k) (T v) = (s k : 𝕜) * inner 𝕜 (e k) v := by
      intro k
      rw [h_svd v, inner_sum]
      rw [Finset.sum_eq_single k]
      · simp [inner_smul_right, f.orthonormal.1 k]
      · intro j _ hjk
        have horth : inner 𝕜 (f k) (f j) = 0 := f.orthonormal.2 (Ne.symm hjk)
        simp [inner_smul_right, horth]
      · intro hk
        exact (hk (Finset.mem_univ k)).elim
    have h_term : ∀ k : Fin n,
        ‖inner 𝕜 (f k) (T v)‖ ^ 2 / (s k) ^ 2 = ‖inner 𝕜 (e k) v‖ ^ 2 := by
      intro k
      have hs_ne : s k ≠ 0 := ne_of_gt (h_pos k)
      rw [h_inner k, norm_mul, RCLike.norm_ofReal, abs_of_pos (h_pos k), mul_pow]
      field_simp [hs_ne]
    calc
      ∑ k : Fin n, ‖inner 𝕜 (f k) (T v)‖ ^ 2 / (s k) ^ 2
        = ∑ k : Fin n, ‖inner 𝕜 (e k) v‖ ^ 2 := Finset.sum_congr rfl fun k _ => h_term k
      _ = ‖v‖ ^ 2 := e.sum_sq_norm_inner_right v
      _ < 1 := by nlinarith [norm_nonneg v]
  · intro hw
    simp only [Ellipsoid, Set.mem_ofPred_eq] at hw
    let v : V := ∑ k : Fin n, (inner 𝕜 (f k) w / (s k : 𝕜)) • e k
    have hv_inner : ∀ k : Fin n, inner 𝕜 (e k) v = inner 𝕜 (f k) w / (s k : 𝕜) := by
      intro k
      simp only [v, inner_sum]
      rw [Finset.sum_eq_single k]
      · simp [inner_smul_right, e.orthonormal.1 k]
      · intro j _ hjk
        have horth : inner 𝕜 (e k) (e j) = 0 := e.orthonormal.2 (Ne.symm hjk)
        simp [inner_smul_right, horth]
      · intro hk
        exact (hk (Finset.mem_univ k)).elim
    have hv_ball : v ∈ Metric.ball (0 : V) 1 := by
      simp only [Metric.mem_ball, dist_zero_right]
      have h_sq : ‖v‖ ^ 2 < 1 := by
        calc
          ‖v‖ ^ 2 = ∑ k : Fin n, ‖inner 𝕜 (e k) v‖ ^ 2 := (e.sum_sq_norm_inner_right v).symm
          _ = ∑ k : Fin n, ‖inner 𝕜 (f k) w‖ ^ 2 / (s k) ^ 2 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hv_inner k, norm_div, RCLike.norm_ofReal, abs_of_pos (h_pos k), div_pow]
          _ < 1 := hw
      nlinarith [norm_nonneg v]
    have hTv : T v = w := by
      rw [h_svd v]
      have h_simp :
          ∑ k : Fin n, (s k : 𝕜) • (inner 𝕜 (e k) v • f k) =
          ∑ k : Fin n, inner 𝕜 (f k) w • f k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hs_ne : (s k : 𝕜) ≠ 0 := by exact_mod_cast ne_of_gt (h_pos k)
        rw [hv_inner k, smul_smul, mul_div_cancel₀ _ hs_ne]
      rw [h_simp]
      exact f.sum_repr' w
    exact ⟨v, hv_ball, hTv⟩

-- Zone 5: Primary Target Theorems

/--
Establishes that the image of the open unit ball under an invertible linear operator
`T : V →ₗ[𝕜] V` on a finite-dimensional inner product space `V` is an open ellipsoid.
-/
theorem ellipsoidal_image_of_unit_ball
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (h_bij : Function.Bijective T) :
    IsEllipsoid 𝕜 (T '' Metric.ball (0 : V) 1) := by
  classical
  -- Milestone 1: Obtain the Singular Value Decomposition of `T`.
  rcases singular_value_decomposition T with ⟨m, s, e, f, h_le, h_pos, he_orth, hf_orth, h_svd⟩
  -- Milestone 2: Injectivity forces `m = finrank 𝕜 V`.
  have h_eq : m = Module.finrank 𝕜 V :=
    svd_count_eq_finrank T h_bij.1 m h_le s e f h_svd
  subst h_eq
  -- Milestone 3: Handle the boundary case `finrank 𝕜 V = 0` and promote bases when `finrank 𝕜 V > 0`.
  by_cases h_zero : Module.finrank 𝕜 V = 0
  · have h_sub : Subsingleton V := Module.finrank_zero_iff.mp h_zero
    let eb : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V := stdOrthonormalBasis 𝕜 V
    refine ⟨eb, fun i => Fin.elim0 (h_zero ▸ i), fun i => Fin.elim0 (h_zero ▸ i), ?_⟩
    ext w
    have hw0 : w = 0 := Subsingleton.elim w 0
    subst hw0
    constructor
    · intro _
      simp [Ellipsoid, h_zero]
    · intro _
      exact ⟨0, Metric.mem_ball_self (by norm_num), map_zero T⟩
  · have : Nonempty (Fin (Module.finrank 𝕜 V)) :=
      ⟨⟨0, Nat.pos_of_ne_zero h_zero⟩⟩
    let eb : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V :=
      OrthonormalBasis.mk he_orth (by
        exact (LinearIndependent.span_eq_top_of_card_eq_finrank he_orth.linearIndependent
          (Fintype.card_fin _)).symm.le)
    let fb : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V :=
      OrthonormalBasis.mk hf_orth (by
        exact (LinearIndependent.span_eq_top_of_card_eq_finrank hf_orth.linearIndependent
          (Fintype.card_fin _)).symm.le)
    have h_svd_b : ∀ v : V, T v = ∑ k, (s k : 𝕜) • (inner 𝕜 (eb k) v • fb k) := by
      intro v
      simpa [eb, fb, OrthonormalBasis.coe_mk] using h_svd v
    -- Milestone 4: Identify `T '' Metric.ball 0 1` with `Ellipsoid fb s`.
    exact ⟨fb, s, h_pos, image_ball_eq_ellipsoid_of_svd T eb fb s h_pos h_svd_b⟩

/--
Establishes that the image of any open ellipsoid `E ⊆ V` under an invertible linear
operator `T : V →ₗ[𝕜] V` on a finite-dimensional inner product space `V` is again an
open ellipsoid.
-/
theorem ellipsoidal_image_of_ellipsoid
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (h_bij : Function.Bijective T)
    (E : Set V)
    (hE : IsEllipsoid 𝕜 E) :
    IsEllipsoid 𝕜 (T '' E) := by
  rcases hE with ⟨g, r, hr_pos, rfl⟩
  -- Milestone 1: Define the positive diagonal operator `S` mapping the unit ball onto `Ellipsoid g r`.
  let S : V →ₗ[𝕜] V :=
    { toFun := fun v => ∑ k, (r k : 𝕜) • (inner 𝕜 (g k) v • g k)
      map_add' := fun x y => by
        simp only [inner_add_right, add_smul, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [inner_smul_right, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_smul, smul_smul, smul_smul]
        congr 1
        ring }
  have hS_inj : Function.Injective S := by
    intro x y hxy
    have hsub : S (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have h_inner_zero : ∀ k, inner 𝕜 (g k) (x - y) = 0 := by
      intro k
      have hk : inner 𝕜 (g k) (S (x - y)) = 0 := by rw [hsub, inner_zero_right]
      simp only [S, LinearMap.coe_mk, AddHom.coe_mk, inner_sum] at hk
      rw [Finset.sum_eq_single k] at hk
      · simp [inner_smul_right, g.orthonormal.1 k] at hk
        exact hk.resolve_left (ne_of_gt (hr_pos k))
      · intro j _ hjk
        have horth : inner 𝕜 (g k) (g j) = 0 := g.orthonormal.2 (Ne.symm hjk)
        simp [inner_smul_right, horth]
      · intro hk_mem
        exact (hk_mem (Finset.mem_univ k)).elim
    have hxy_zero : x - y = 0 := by
      rw [← g.sum_repr' (x - y)]
      apply Finset.sum_eq_zero
      intro k _
      simp [h_inner_zero k]
    exact sub_eq_zero.mp hxy_zero
  have hS_bij : Function.Bijective S :=
    (LinearMap.injective_iff_surjective.mp hS_inj |> And.intro hS_inj)
  -- Milestone 2: Show `S '' Metric.ball 0 1 = Ellipsoid g r`.
  have hS_ball : S '' Metric.ball (0 : V) 1 = Ellipsoid g r :=
    image_ball_eq_ellipsoid_of_svd S g g r hr_pos (fun _ => rfl)
  -- Milestone 3: Compose `T` and `S` and apply the unit-ball theorem.
  have hTS_bij : Function.Bijective (T ∘ₗ S) := h_bij.comp hS_bij
  have h_img : T '' Ellipsoid g r = (T ∘ₗ S) '' Metric.ball (0 : V) 1 := by
    rw [← hS_ball, Set.image_image]
    rfl
  rw [h_img]
  exact ellipsoidal_image_of_unit_ball (T ∘ₗ S) hTS_bij

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that all premises of `ellipsoidal_image_of_unit_ball` are jointly satisfiable
on `EuclideanSpace ℝ (Fin 2)` using the invertible diagonal operator `(x₁, x₂) ↦ (2x₁, 3x₂)`.
-/
lemma ellipsoidal_image_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      Function.Bijective T ∧
      IsEllipsoid ℝ (T '' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (T '' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty ∧
      T ≠ LinearMap.id := by
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 (fun i => if i = 0 then (2 : ℝ) * x i else 3 * x i)
      map_add' := fun x y => by ext i; dsimp; split_ifs <;> ring
      map_smul' := fun c x => by ext i; dsimp; split_ifs <;> ring }
  have h_inj : Function.Injective T := by
    intro x y hxy
    ext i
    have hi := congr_fun (congr_arg WithLp.ofLp hxy) i
    dsimp [T] at hi
    fin_cases i <;> simpa using hi
  have h_bij : Function.Bijective T :=
    ⟨h_inj, LinearMap.injective_iff_surjective.mp h_inj⟩
  have h_ne_id : T ≠ LinearMap.id := by
    intro h
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i => if i = 0 then (1 : ℝ) else 0)
    have h0 := congr_fun (congr_arg WithLp.ofLp (LinearMap.congr_fun h e0)) 0
    simp [T, e0] at h0
  have h_ell : IsEllipsoid ℝ (T '' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ellipsoidal_image_of_unit_ball T h_bij
  have h_nonempty : (T '' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
    ⟨T 0, 0, Metric.mem_ball_self (by norm_num), rfl⟩
  exact ⟨T, h_bij, h_ell, h_nonempty, h_ne_id⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.ellipsoid_ones_eq_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ellipsoid_ones_eq_ball

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.ellipsoidal_image_of_unit_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ellipsoidal_image_of_unit_ball

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.ellipsoidal_image_of_ellipsoid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ellipsoidal_image_of_ellipsoid

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.ellipsoidal_image_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ellipsoidal_image_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6
