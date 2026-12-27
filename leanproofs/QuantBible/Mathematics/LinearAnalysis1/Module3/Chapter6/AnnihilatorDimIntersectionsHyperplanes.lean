-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Basic.Real.Basic

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings / Chapter 6
# Target: Annihilator and Dimension of Finite Intersections of Hyperplanes
# Markdown Proof: [[Proof of Annihilator and Dimension of Finite Intersections of Hyperplanes]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 3F
  (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`,
  `[FiniteDimensional 𝔽 V]`. We work over a general field `𝔽` (covering both `ℝ` and `ℂ`),
  with finite families indexed by `Fin m`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

-- Zone 4: Private Algebraic Helper Lemmas
/--
For any finite family of linear functionals `φ : Fin m → Module.Dual 𝔽 V`, the dual
coannihilator of `span (range φ)` coincides with the intersection of the kernels `⋂ k, ker (φ k)`.
-/
private lemma dual_coannihilator_span_eq_iInf_ker
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {m : ℕ}
    (φ : Fin m → Module.Dual 𝔽 V) :
    (Submodule.span 𝔽 (Set.range φ)).dualCoannihilator =
      ⨅ k : Fin m, LinearMap.ker (φ k) := by
  ext v
  simp only [Submodule.mem_dualCoannihilator, Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro h_co k
    exact h_co (φ k) (Submodule.subset_span (Set.mem_range_self k))
  · intro h_ker ψ hψ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ
    · rintro _ ⟨k, rfl⟩
      exact h_ker k
    · exact LinearMap.zero_apply v
    · intro x y _ _ hx hy
      rw [LinearMap.add_apply, hx, hy, add_zero]
    · intro a x _ hx
      rw [LinearMap.smul_apply, hx, smul_zero]

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Proposition 1: For any finite family of linear functionals `φ₁, …, φ_m` on a
finite-dimensional vector space `V` over a field `𝔽`, writing `N := ⋂ k, ker (φ k)`,
the three subsets
1. `span {φ₁, …, φ_m}`,
2. `N.dualAnnihilator`, and
3. `{ψ ∈ V' | N ≤ ker ψ}`
are equal.
-/
theorem annihilator_iInf_ker_eq_span
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    {m : ℕ}
    (φ : Fin m → Module.Dual 𝔽 V) :
    let N : Submodule 𝔽 V := ⨅ k : Fin m, LinearMap.ker (φ k)
    N.dualAnnihilator = Submodule.span 𝔽 (Set.range φ) ∧
      (N.dualAnnihilator : Set (Module.Dual 𝔽 V)) =
        {ψ : Module.Dual 𝔽 V | N ≤ LinearMap.ker ψ} := by
  dsimp only
  set N : Submodule 𝔽 V := ⨅ k : Fin m, LinearMap.ker (φ k)
  set A : Submodule 𝔽 (Module.Dual 𝔽 V) := Submodule.span 𝔽 (Set.range φ)
  -- Milestone 1: Identify `N` as the dual coannihilator of `A = span (range φ)`.
  have h_coann : A.dualCoannihilator = N := by
    exact dual_coannihilator_span_eq_iInf_ker φ
  -- Milestone 2: Recover `A` via double-annihilator recovery on finite-dimensional `V`.
  have h_eq_span : N.dualAnnihilator = A := by
    calc
      N.dualAnnihilator
          = A.dualCoannihilator.dualAnnihilator := by rw [h_coann]
      _ = A := Subspace.dualCoannihilator_dualAnnihilator_eq
  -- Milestone 3: Express `N.dualAnnihilator` as `{ψ ∈ V' | N ≤ ker ψ}`.
  have h_eq_set :
      (N.dualAnnihilator : Set (Module.Dual 𝔽 V)) =
        {ψ : Module.Dual 𝔽 V | N ≤ LinearMap.ker ψ} := by
    ext ψ
    simp only [SetLike.mem_coe, Submodule.mem_dualAnnihilator, Set.mem_ofPred_eq,
      IsMemLE.le_iff_mem_imp_mem, LinearMap.mem_ker]
  exact ⟨h_eq_span, h_eq_set⟩

/--
Proposition 2: If `φ₁, …, φ_m` is a linearly independent finite family of linear functionals
on a finite-dimensional vector space `V` over a field `𝔽`, then
`dim (⋂ k, ker (φ k)) + m = dim V` and `dim (⋂ k, ker (φ k)) = dim V - m`.
-/
theorem finrank_iInf_ker_eq_sub
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    {m : ℕ}
    (φ : Fin m → Module.Dual 𝔽 V)
    (h_indep : LinearIndependent 𝔽 φ) :
    let N : Submodule 𝔽 V := ⨅ k : Fin m, LinearMap.ker (φ k)
    Module.finrank 𝔽 N + m = Module.finrank 𝔽 V ∧
      Module.finrank 𝔽 N = Module.finrank 𝔽 V - m := by
  dsimp only
  set N : Submodule 𝔽 V := ⨅ k : Fin m, LinearMap.ker (φ k)
  -- Milestone 1: Apply Proposition 1 to identify `N.dualAnnihilator` with `span (range φ)`.
  have h_ann : N.dualAnnihilator = Submodule.span 𝔽 (Set.range φ) :=
    (annihilator_iInf_ker_eq_span φ).1
  -- Milestone 2: Linear independence gives `dim (span (range φ)) = m`.
  have h_dim_ann : Module.finrank 𝔽 N.dualAnnihilator = m := by
    calc
      Module.finrank 𝔽 N.dualAnnihilator
          = Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range φ)) := by rw [h_ann]
      _ = Fintype.card (Fin m) := finrank_span_eq_card h_indep
      _ = m := Fintype.card_fin m
  -- Milestone 3: Apply the annihilator dimension formula `dim N + dim N⁰ = dim V`.
  have h_sum :
      Module.finrank 𝔽 N + Module.finrank 𝔽 N.dualAnnihilator = Module.finrank 𝔽 V :=
    Subspace.finrank_add_finrank_dualAnnihilator_eq N
  have h_add : Module.finrank 𝔽 N + m = Module.finrank 𝔽 V := by
    omega
  have h_sub : Module.finrank 𝔽 N = Module.finrank 𝔽 V - m := by
    omega
  exact ⟨h_add, h_sub⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies non-vacuity and non-degeneracy using `V = ℝ³` (`Fin 3 → ℝ`) with `m = 2` and the
coordinate projections `φ₀(x) = x₀`, `φ₁(x) = x₁`, which are linearly independent and whose
common kernel has dimension `3 - 2 = 1`.
-/
lemma annihilator_dim_intersections_hyperplanes_witness :
    ∃ (φ : Fin 2 → Module.Dual ℝ (Fin 3 → ℝ)),
      LinearIndependent ℝ φ ∧
      let N : Submodule ℝ (Fin 3 → ℝ) := ⨅ k : Fin 2, LinearMap.ker (φ k)
      N.dualAnnihilator = Submodule.span ℝ (Set.range φ) ∧
      Module.finrank ℝ N = 1 := by
  let φ : Fin 2 → Module.Dual ℝ (Fin 3 → ℝ) :=
    ![LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0,
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1]
  have h_indep : LinearIndependent ℝ φ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    · have h0 := LinearMap.congr_fun hc ![1, 0, 0]
      simp only [Fin.sum_univ_two, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.zero_apply, φ, Matrix.cons_val_zero, Matrix.cons_val_one,
        LinearMap.proj_apply, smul_eq_mul, mul_one, mul_zero, add_zero,
        Fin.isValue] at h0
      exact h0
    · have h1 := LinearMap.congr_fun hc ![0, 1, 0]
      simp only [Fin.sum_univ_two, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.zero_apply, φ, Matrix.cons_val_zero, Matrix.cons_val_one,
        LinearMap.proj_apply, smul_eq_mul, mul_one, mul_zero, zero_add,
        Fin.isValue] at h1
      exact h1
  refine ⟨φ, h_indep, ?_, ?_⟩
  · exact (annihilator_iInf_ker_eq_span φ).1
  · have h_sub := (finrank_iInf_ker_eq_sub φ h_indep).2
    have h_dim_V : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by
      simp
    omega

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.annihilator_iInf_ker_eq_span' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms annihilator_iInf_ker_eq_span

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.finrank_iInf_ker_eq_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finrank_iInf_ker_eq_sub

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.annihilator_dim_intersections_hyperplanes_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms annihilator_dim_intersections_hyperplanes_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6
