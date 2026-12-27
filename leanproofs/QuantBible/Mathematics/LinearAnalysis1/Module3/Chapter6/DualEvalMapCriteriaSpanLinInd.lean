-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Basic.Real.Basic
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.BoundaryCharacterizationsAnnihilator

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 6 - Duality
# Target: Proposition 1 & Proposition 2:
  Dual Evaluation-Map Criteria for Spanning and Linear Independence
# Markdown Proof: [[Proof of Dual Evaluation-Map Criteria for Spanning and Linear Independence]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Section 3F (Duality) (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized to any field `𝔽` (which includes `ℝ` and `ℂ`).
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`,
  `[Module 𝔽 V]`, `[FiniteDimensional 𝔽 V]`.
  The indexing `Fin m` handles both the boundary case `m = 0` and the general case `m ≥ 1`
  uniformly.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
Defines the evaluation map `Γ_V : V' → 𝔽^m` associated with a tuple of vectors
`v : Fin m → V`, sending a linear functional `φ` to `(φ(v_1), ..., φ(v_m))`.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 3F,
ISBN 978-3-031-41025-3.
-/
def dualEvalMapV
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {m : ℕ} (v : Fin m → V) :
    Module.Dual 𝔽 V →ₗ[𝔽] (Fin m → 𝔽) where
  toFun φ k := φ (v k)
  map_add' φ ψ := by
    funext k
    exact rfl
  map_smul' c φ := by
    funext k
    exact rfl

/--
Verifies that `dualEvalMapV` evaluates a functional `φ` pointwise at each vector `v k`.
-/
lemma dualEvalMapV_apply
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {m : ℕ} (v : Fin m → V) (φ : Module.Dual 𝔽 V) (k : Fin m) :
    dualEvalMapV v φ k = φ (v k) :=
  rfl

/--
Defines the evaluation map `Γ_{V'} : V → 𝔽^m` associated with a tuple of linear functionals
`φ : Fin m → V'`, sending a vector `x` to `(φ_1(x), ..., φ_m(x))`.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 3F,
ISBN 978-3-031-41025-3.
-/
def dualEvalMapDual
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {m : ℕ} (φ : Fin m → Module.Dual 𝔽 V) :
    V →ₗ[𝔽] (Fin m → 𝔽) where
  toFun x k := φ k x
  map_add' x y := by
    funext k
    exact map_add (φ k) x y
  map_smul' c x := by
    funext k
    exact map_smul (φ k) c x

/--
Verifies that `dualEvalMapDual` evaluates each functional `φ k` at the vector `x`.
-/
lemma dualEvalMapDual_apply
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {m : ℕ} (φ : Fin m → Module.Dual 𝔽 V) (x : V) (k : Fin m) :
    dualEvalMapDual φ x k = φ k x :=
  rfl

section Proposition1

/--
Identifies the null space of `dualEvalMapV v` with the dual annihilator of
`Submodule.span 𝔽 (Set.range v)`.
-/
theorem prop1_ker_dualEvalMapV
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {m : ℕ} (v : Fin m → V) :
    LinearMap.ker (dualEvalMapV v) = (Submodule.span 𝔽 (Set.range v)).dualAnnihilator := by
  ext φ
  constructor
  · intro h_ker
    rw [Submodule.mem_dualAnnihilator]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨k, rfl⟩
      have h_eq : dualEvalMapV v φ k = 0 := congr_fun h_ker k
      exact h_eq
    | zero => exact map_zero φ
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul a x _ hx => rw [map_smul, hx, smul_zero]
  · intro h_ann
    rw [LinearMap.mem_ker]
    funext k
    rw [dualEvalMapV_apply]
    exact (Submodule.mem_dualAnnihilator φ).mp h_ann (v k) (Submodule.subset_span ⟨k, rfl⟩)

/--
**Proposition 1(a):** A finite list `v : Fin m → V` spans a finite-dimensional vector space `V`
if and only if its dual evaluation map `dualEvalMapV v : V' → 𝔽^m` is injective.
-/
theorem prop1a_span_iff_injective
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    {m : ℕ} (v : Fin m → V) :
    Submodule.span 𝔽 (Set.range v) = ⊤ ↔ Function.Injective (dualEvalMapV (𝔽 := 𝔽) v) := by
  calc
    Submodule.span 𝔽 (Set.range v) = ⊤
        ↔ (Submodule.span 𝔽 (Set.range v)).dualAnnihilator = ⊥ :=
          (dual_annihilator_eq_bot_iff_eq_top (Submodule.span 𝔽 (Set.range v))).symm
    _ ↔ LinearMap.ker (dualEvalMapV (𝔽 := 𝔽) v) = ⊥ := by
          rw [prop1_ker_dualEvalMapV]
    _ ↔ Function.Injective (dualEvalMapV (𝔽 := 𝔽) v) :=
          LinearMap.ker_eq_bot

/--
**Proposition 1(b):** A finite list `v : Fin m → V` is linearly independent in a
finite-dimensional vector space `V` if and only if `dualEvalMapV v : V' → 𝔽^m` is surjective.
-/
theorem prop1b_linInd_iff_surjective
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    {m : ℕ} (v : Fin m → V) :
    LinearIndependent 𝔽 v ↔ Function.Surjective (dualEvalMapV (𝔽 := 𝔽) v) := by
  classical
  constructor
  · intro h_li c
    let U : Submodule 𝔽 V := Submodule.span 𝔽 (Set.range v)
    let bU : Module.Basis (Fin m) 𝔽 U := Module.Basis.span h_li
    let ψ : U →ₗ[𝔽] 𝔽 := bU.constr 𝔽 c
    obtain ⟨φ, hφ⟩ := ψ.exists_extend
    refine ⟨φ, ?_⟩
    funext k
    rw [dualEvalMapV_apply]
    have h_mem : v k ∈ U := Submodule.subset_span ⟨k, rfl⟩
    have h_ext : φ (v k) = ψ ⟨v k, h_mem⟩ := by
      have := congr_arg (fun f : U →ₗ[𝔽] 𝔽 => f ⟨v k, h_mem⟩) hφ
      exact this
    rw [h_ext]
    have h_bk : bU k = ⟨v k, h_mem⟩ :=
      Module.Basis.span_apply h_li k
    rw [← h_bk]
    exact Module.Basis.constr_basis bU 𝔽 c k
  · intro h_surj
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    obtain ⟨φ, hφ⟩ := h_surj (Pi.single j (1 : 𝔽))
    have h_eval : φ (∑ k : Fin m, a k • v k) = 0 := by
      rw [ha, map_zero]
    rw [map_sum] at h_eval
    have h_terms : ∀ k : Fin m,
        φ (a k • v k) = a k * (Pi.single (M := fun _ => 𝔽) j (1 : 𝔽) k) := by
      intro k
      rw [map_smul, smul_eq_mul]
      have hk : φ (v k) = (Pi.single (M := fun _ => 𝔽) j (1 : 𝔽) k) := congr_fun hφ k
      rw [hk]
    simp_rw [h_terms] at h_eval
    simpa [Pi.single_apply] using h_eval

/--
Non-vacuity and non-degeneracy witness for Proposition 1 using the standard basis of `ℝ^2`.
-/
lemma prop1_witness :
    ∃ (v : Fin 2 → (Fin 2 → ℝ)),
      Submodule.span ℝ (Set.range v) = ⊤ ∧
      LinearIndependent ℝ v ∧
      Function.Injective (dualEvalMapV (𝔽 := ℝ) v) ∧
      Function.Surjective (dualEvalMapV (𝔽 := ℝ) v) := by
  let v : Fin 2 → (Fin 2 → ℝ) := fun k => Pi.single k 1
  have h_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have := congr_fun ha j
    simpa [v, Pi.single_apply] using this
  have h_span : Submodule.span ℝ (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h_dim : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = Fintype.card (Fin 2) :=
      finrank_span_eq_card h_li
    rw [h_dim, Module.finrank_fin_fun]
    rfl
  exact ⟨v, h_span, h_li,
    (prop1a_span_iff_injective v).mp h_span,
    (prop1b_linInd_iff_surjective v).mp h_li⟩

end Proposition1

section Proposition2

/--
Identifies the null space of `dualEvalMapDual φ` with the intersection of the null spaces
of the functionals `φ k`.
-/
theorem prop2_ker_dualEvalMapDual
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {m : ℕ} (φ : Fin m → Module.Dual 𝔽 V) :
    LinearMap.ker (dualEvalMapDual φ) = ⨅ k : Fin m, LinearMap.ker (φ k) := by
  ext x
  simp [LinearMap.mem_ker, Submodule.mem_iInf, funext_iff, dualEvalMapDual_apply]

/--
**Proposition 2(a):** A finite list of functionals `φ : Fin m → V'` spans `V'`
if and only if `dualEvalMapDual φ : V → 𝔽^m` is injective.
-/
theorem prop2a_span_iff_injective
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    {m : ℕ} (φ : Fin m → Module.Dual 𝔽 V) :
    Submodule.span 𝔽 (Set.range φ) = ⊤ ↔ Function.Injective (dualEvalMapDual φ) := by
  have h_dual_eq :
      Submodule.span 𝔽 (Set.range φ) = (LinearMap.ker (dualEvalMapDual φ)).dualAnnihilator := by
    have h_le : Submodule.span 𝔽 (Set.range φ) ≤ (LinearMap.ker (dualEvalMapDual φ)).dualAnnihilator := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_dualAnnihilator]
      intro x hx
      exact congr_fun hx k
    apply le_antisymm h_le
    · have h_dim_le :
          Module.finrank 𝔽 (LinearMap.ker (dualEvalMapDual φ)).dualAnnihilator ≤
            Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range φ)) := by
        have h_ker_sum :
            Module.finrank 𝔽 (LinearMap.range (dualEvalMapDual φ)) +
              Module.finrank 𝔽 (LinearMap.ker (dualEvalMapDual φ)) =
              Module.finrank 𝔽 V :=
          LinearMap.finrank_range_add_finrank_ker (dualEvalMapDual φ)
        have h_ann_sum :
            Module.finrank 𝔽 (LinearMap.ker (dualEvalMapDual φ)) +
              Module.finrank 𝔽 (LinearMap.ker (dualEvalMapDual φ)).dualAnnihilator =
              Module.finrank 𝔽 V :=
          Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker (dualEvalMapDual φ))
        have h_range_eq_span :
            Module.finrank 𝔽 (LinearMap.range (dualEvalMapDual φ)) =
              Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range φ)) := by
          -- Both equal the finrank of the range of the transpose `dualEvalMapV` via `finrank_range`.
          have h_span_eq_range :
              LinearMap.range (LinearMap.dualMap (dualEvalMapDual φ)) =
                Submodule.span 𝔽 (Set.range φ) := by
            ext ψ
            constructor
            · rintro ⟨f, rfl⟩
              have h_decomp :
                  LinearMap.dualMap (dualEvalMapDual φ) f =
                    ∑ k : Fin m, f (Pi.single k 1) • φ k := by
                ext x
                simp only [LinearMap.dualMap_apply, LinearMap.coe_sum,
                  LinearMap.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                have hx : dualEvalMapDual φ x = ∑ k : Fin m, φ k x • Pi.single k 1 := by
                  funext j
                  simp [Finset.sum_apply, Pi.single_apply, dualEvalMapDual_apply]
                rw [hx, map_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [map_smul, smul_eq_mul, mul_comm]
              rw [h_decomp]
              exact Submodule.sum_mem _ fun k _ =>
                Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
            · intro hψ
              induction hψ using Submodule.span_induction with
              | mem χ hχ =>
                rcases hχ with ⟨k, rfl⟩
                refine ⟨LinearMap.proj k, ?_⟩
                ext x
                exact rfl
              | zero => exact ⟨0, map_zero _⟩
              | add χ₁ χ₂ _ _ h₁ h₂ =>
                rcases h₁ with ⟨f₁, rfl⟩
                rcases h₂ with ⟨f₂, rfl⟩
                exact ⟨f₁ + f₂, map_add _ f₁ f₂⟩
              | smul a χ _ h =>
                rcases h with ⟨f, rfl⟩
                exact ⟨a • f, map_smul _ a f⟩
          rw [← h_span_eq_range]
          have h_ker_dual :
              LinearMap.ker (LinearMap.dualMap (dualEvalMapDual φ)) =
                (LinearMap.range (dualEvalMapDual φ)).dualAnnihilator := by
            ext f
            simp [LinearMap.mem_ker, Submodule.mem_dualAnnihilator, LinearMap.ext_iff]
          have h_sum1 :=
            LinearMap.finrank_range_add_finrank_ker (LinearMap.dualMap (dualEvalMapDual φ))
          have h_sum2 :=
            Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (dualEvalMapDual φ))
          rw [h_ker_dual] at h_sum1
          have h_dual_dim :
              Module.finrank 𝔽 (Module.Dual 𝔽 (Fin m → 𝔽)) = Module.finrank 𝔽 (Fin m → 𝔽) :=
            Subspace.dual_finrank_eq
          omega
        omega
      exact (Submodule.eq_of_le_of_finrank_le h_le h_dim_le).symm.le
  rw [h_dual_eq]
  have h_ann_top :
      (LinearMap.ker (dualEvalMapDual φ)).dualAnnihilator = ⊤ ↔
        LinearMap.ker (dualEvalMapDual φ) = ⊥ := by
    have h_sum :=
      Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker (dualEvalMapDual φ))
    have h_dual_dim : Module.finrank 𝔽 (Module.Dual 𝔽 V) = Module.finrank 𝔽 V :=
      Subspace.dual_finrank_eq
    constructor
    · intro h_top
      rw [h_top, finrank_top, h_dual_dim] at h_sum
      exact Submodule.finrank_eq_zero.mp (by omega)
    · intro h_bot
      have h_eq : Module.finrank 𝔽 (LinearMap.ker (dualEvalMapDual φ)).dualAnnihilator =
          Module.finrank 𝔽 (Module.Dual 𝔽 V) := by
        have h_ker_zero : Module.finrank 𝔽 (LinearMap.ker (dualEvalMapDual φ)) = 0 := by
          rw [h_bot, finrank_bot]
        rw [h_ker_zero, zero_add] at h_sum
        exact h_sum.trans h_dual_dim.symm
      exact Submodule.eq_top_of_finrank_eq h_eq
  rw [h_ann_top, LinearMap.ker_eq_bot]

/--
**Proposition 2(b):** A finite list of functionals `φ : Fin m → V'` is linearly independent
if and only if `dualEvalMapDual φ : V → 𝔽^m` is surjective.
-/
theorem prop2b_linInd_iff_surjective
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    {m : ℕ} (φ : Fin m → Module.Dual 𝔽 V) :
    LinearIndependent 𝔽 φ ↔ Function.Surjective (dualEvalMapDual φ) := by
  classical
  constructor
  · intro h_li
    have h_span_eq_range :
        LinearMap.range (LinearMap.dualMap (dualEvalMapDual φ)) =
          Submodule.span 𝔽 (Set.range φ) := by
      ext ψ
      constructor
      · rintro ⟨f, rfl⟩
        have h_decomp :
            LinearMap.dualMap (dualEvalMapDual φ) f =
              ∑ k : Fin m, f (Pi.single k 1) • φ k := by
          ext x
          simp only [LinearMap.dualMap_apply, LinearMap.coe_sum,
            LinearMap.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          have hx : dualEvalMapDual φ x = ∑ k : Fin m, φ k x • Pi.single k 1 := by
            funext j
            simp [Finset.sum_apply, Pi.single_apply, dualEvalMapDual_apply]
          rw [hx, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_smul, smul_eq_mul, mul_comm]
        rw [h_decomp]
        exact Submodule.sum_mem _ fun k _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      · intro hψ
        induction hψ using Submodule.span_induction with
        | mem χ hχ =>
          rcases hχ with ⟨k, rfl⟩
          exact ⟨LinearMap.proj k, by ext x; rfl⟩
        | zero => exact ⟨0, map_zero _⟩
        | add χ₁ χ₂ _ _ h₁ h₂ =>
          rcases h₁ with ⟨f₁, rfl⟩
          rcases h₂ with ⟨f₂, rfl⟩
          exact ⟨f₁ + f₂, map_add _ f₁ f₂⟩
        | smul a χ _ h =>
          rcases h with ⟨f, rfl⟩
          exact ⟨a • f, map_smul _ a f⟩
    have h_ker_dual :
        LinearMap.ker (LinearMap.dualMap (dualEvalMapDual φ)) =
          (LinearMap.range (dualEvalMapDual φ)).dualAnnihilator := by
      ext f
      simp [LinearMap.mem_ker, Submodule.mem_dualAnnihilator, LinearMap.ext_iff]
    have h_sum1 :=
      LinearMap.finrank_range_add_finrank_ker (LinearMap.dualMap (dualEvalMapDual φ))
    have h_sum2 :=
      Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (dualEvalMapDual φ))
    rw [h_span_eq_range, h_ker_dual, finrank_span_eq_card h_li] at h_sum1
    have h_dual_dim :
        Module.finrank 𝔽 (Module.Dual 𝔽 (Fin m → 𝔽)) = Module.finrank 𝔽 (Fin m → 𝔽) :=
      Subspace.dual_finrank_eq
    have h_range_finrank :
        Module.finrank 𝔽 (LinearMap.range (dualEvalMapDual φ)) = Module.finrank 𝔽 (Fin m → 𝔽) := by
      rw [Module.finrank_fin_fun]
      simp only [Fintype.card_fin] at h_sum1
      omega
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq h_range_finrank
  · intro h_surj
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    obtain ⟨x, hx⟩ := h_surj (Pi.single j (1 : 𝔽))
    have h_eval : (∑ k : Fin m, a k • φ k) x = 0 := by
      rw [ha]
      rfl
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h_eval
    have h_terms : ∀ k : Fin m, a k * φ k x = a k * (Pi.single (M := fun _ => 𝔽) j (1 : 𝔽) k) := by
      intro k
      have hk : φ k x = (Pi.single (M := fun _ => 𝔽) j (1 : 𝔽) k) := congr_fun hx k
      rw [hk]
    simp_rw [h_terms] at h_eval
    simpa [Pi.single_apply] using h_eval

/--
Non-vacuity and non-degeneracy witness for Proposition 2 using the dual coordinate
functionals on `ℝ^2`.
-/
lemma prop2_witness :
    ∃ (φ : Fin 2 → Module.Dual ℝ (Fin 2 → ℝ)),
      Submodule.span ℝ (Set.range φ) = ⊤ ∧
      LinearIndependent ℝ φ ∧
      Function.Injective (dualEvalMapDual φ) ∧
      Function.Surjective (dualEvalMapDual φ) := by
  let φ : Fin 2 → Module.Dual ℝ (Fin 2 → ℝ) := fun k => LinearMap.proj k
  have h_inj : Function.Injective (dualEvalMapDual φ) := by
    intro x y hxy
    funext k
    exact congr_fun hxy k
  have h_surj : Function.Surjective (dualEvalMapDual φ) := by
    intro c
    exact ⟨c, rfl⟩
  exact ⟨φ,
    (prop2a_span_iff_injective φ).mpr h_inj,
    (prop2b_linInd_iff_surjective φ).mpr h_surj,
    h_inj,
    h_surj⟩

end Proposition2

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dualEvalMapV_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dualEvalMapV_apply

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dualEvalMapDual_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dualEvalMapDual_apply

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.prop1_ker_dualEvalMapV' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prop1_ker_dualEvalMapV

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.prop1a_span_iff_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prop1a_span_iff_injective

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.prop1b_linInd_iff_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prop1b_linInd_iff_surjective

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.prop1_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prop1_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.prop2_ker_dualEvalMapDual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prop2_ker_dualEvalMapDual

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.prop2a_span_iff_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prop2a_span_iff_injective

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.prop2b_linInd_iff_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prop2b_linInd_iff_surjective

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.prop2_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prop2_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6
