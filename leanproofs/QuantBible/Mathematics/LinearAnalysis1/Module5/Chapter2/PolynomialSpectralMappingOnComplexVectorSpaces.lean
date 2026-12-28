-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Volume: Linear Analysis 1
# Chapter: Module 5, Chapter 2 — The Minimal Polynomial
# Target: Theorem: Polynomial Spectral Mapping on Complex Vector Spaces
# Markdown Proof: [[Proof of Polynomial Spectral Mapping on Complex Vector Spaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 5
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The spectrum `σ(T)` is represented as `{λ : ℂ | Module.End.HasEigenvalue T λ}` and
  operator polynomial evaluation `p(T)` as `Polynomial.aeval T p`.
  Additional Lean-only technical typeclasses: `[AddCommGroup V]`, `[Module ℂ V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter2

-- Zone 4: Private Algebraic Helper Lemmas
/--
If `v` is an eigenvector of `T` with eigenvalue `μ`, then for every polynomial `p`,
`(p(T)) v = p(μ) • v`.
-/
private lemma aeval_apply_of_apply_eq_smul
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (μ : ℂ) (v : V) (hv : T v = μ • v)
    (p : Polynomial ℂ) :
    Polynomial.aeval T p v = Polynomial.eval μ p • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, Polynomial.eval_add, add_smul, hp, hq]
  | monomial n a =>
    have h_pow : (T ^ n) v = (μ ^ n) • v := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, mul_apply_eq_comp, hv, map_smul, ih, smul_smul, pow_succ, mul_comm]
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, mul_apply_eq_comp,
      h_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self, smul_smul]

/--
If `q` is a nonzero complex polynomial and `(q(T)) v = 0` for some nonzero vector `v`,
then `q` has a root `μ : ℂ` that is an eigenvalue of `T`.
-/
private lemma exists_eigenvalue_of_aeval_apply_eq_zero
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (v : V) (hv : v ≠ 0) :
    ∀ (n : ℕ) (q : Polynomial ℂ),
      q.natDegree ≤ n → q ≠ 0 → Polynomial.aeval T q v = 0 →
      ∃ μ : ℂ, Polynomial.eval μ q = 0 ∧ Module.End.HasEigenvalue T μ := by
  intro n
  induction n with
  | zero =>
    intro q hdeg hq hqv
    have hdeg0 : q.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc : q.coeff 0 ≠ 0 := by
      intro h0
      apply hq
      rw [hqC, h0, map_zero]
    rw [hqC, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      one_apply_eq_self] at hqv
    exact False.elim (hv ((smul_eq_zero.mp hqv).resolve_left hc))
  | succ k ih =>
    intro q hdeg hq hqv
    by_cases hdeg0 : q.natDegree = 0
    · exact ih q (by omega) hq hqv
    · have h_deg_ne_zero : q.degree ≠ 0 := by
        intro h0
        apply hdeg0
        rw [Polynomial.eq_C_of_degree_eq_zero h0, Polynomial.natDegree_C]
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q h_deg_ne_zero
      have h_dvd : Polynomial.X - Polynomial.C r ∣ q := Polynomial.dvd_iff_isRoot.mpr hr
      obtain ⟨q₁, hq_eq⟩ := h_dvd
      have hq₁_ne : q₁ ≠ 0 := by
        intro h0
        apply hq
        rw [hq_eq, h0, mul_zero]
      have h_factor_ne : Polynomial.X - Polynomial.C r ≠ 0 := Polynomial.X_sub_C_ne_zero r
      have hq₁_deg : q₁.natDegree ≤ k := by
        have h_sum : q.natDegree = (Polynomial.X - Polynomial.C r).natDegree + q₁.natDegree := by
          rw [hq_eq, Polynomial.natDegree_mul h_factor_ne hq₁_ne]
        rw [Polynomial.natDegree_X_sub_C] at h_sum
        omega
      let w : V := Polynomial.aeval T q₁ v
      by_cases hw : w = 0
      · obtain ⟨μ, hμ_root, hμ_eig⟩ := ih q₁ hq₁_deg hq₁_ne hw
        refine ⟨μ, ?_, hμ_eig⟩
        rw [hq_eq, Polynomial.eval_mul, hμ_root, mul_zero]
      · refine ⟨r, hr, ?_⟩
        rw [Module.End.hasEigenvalue_iff]
        have h_sub : (T - algebraMap ℂ (Module.End ℂ V) r) w = 0 := by
          have h_eq_aeval : T - algebraMap ℂ (Module.End ℂ V) r =
              Polynomial.aeval T (Polynomial.X - Polynomial.C r) := by
            simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
          rw [h_eq_aeval]
          change (Polynomial.aeval T (Polynomial.X - Polynomial.C r))
            ((Polynomial.aeval T q₁) v) = 0
          rw [← mul_apply_eq_comp, ← map_mul, ← hq_eq, hqv]
        have h_mem : w ∈ Module.End.eigenspace T r := by
          rw [Module.End.mem_eigenspace_iff]
          have h_eq : T w - r • w = 0 := by
            simpa [Algebra.algebraMap_eq_smul_one] using h_sub
          exact sub_eq_zero.mp h_eq
        exact fun hbot => hw (by rw [hbot] at h_mem; exact h_mem)

-- Zone 5: Primary Target Theorem
/--
**Polynomial Spectral Mapping Theorem on Complex Vector Spaces**:
For a complex linear operator `T` on a complex vector space `V` and a complex polynomial `p`,
if either `V` is finite-dimensional or `p` is nonconstant (`1 ≤ p.natDegree`), then
`σ(p(T)) = p(σ(T))`.
-/
theorem polynomial_spectral_mapping_complex
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (p : Polynomial ℂ)
    (h : FiniteDimensional ℂ V ∨ 1 ≤ p.natDegree) :
    {α : ℂ | Module.End.HasEigenvalue (Polynomial.aeval T p) α} =
    (fun μ : ℂ => Polynomial.eval μ p) '' {μ : ℂ | Module.End.HasEigenvalue T μ} := by
  ext α
  constructor
  · -- Forward inclusion: σ(p(T)) ⊆ p(σ(T))
    intro hα
    rw [Set.mem_ofPred_eq, Module.End.hasEigenvalue_iff] at hα
    have h_exists_v : ∃ v ∈ Module.End.eigenspace (Polynomial.aeval T p) α, v ≠ 0 := by
      by_contra h_none
      push Not at h_none
      apply hα
      ext v
      simp only [Submodule.mem_bot]
      exact ⟨fun hv => h_none v hv, fun hv => hv ▸ Submodule.zero_mem _⟩
    obtain ⟨v, hv_mem, hv_ne⟩ := h_exists_v
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    let q : Polynomial ℂ := p - Polynomial.C α
    have hqv : Polynomial.aeval T q v = 0 := by
      simp only [q, map_sub, Polynomial.aeval_C, LinearMap.sub_apply,
        Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self, hv_mem,
        sub_self]
    by_cases hdeg : p.natDegree = 0
    · -- Case 1: p is constant, so V is finite-dimensional
      have hfd : FiniteDimensional ℂ V := h.resolve_right (by omega)
      have : FiniteDimensional ℂ V := hfd
      have : Nontrivial V := ⟨⟨v, 0, hv_ne⟩⟩
      have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
      have hα_eq : α = p.coeff 0 := by
        have h_smul : (p.coeff 0 - α) • v = 0 := by
          have hq_eq : q = Polynomial.C (p.coeff 0) - Polynomial.C α := by
            change p - Polynomial.C α = Polynomial.C (p.coeff 0) - Polynomial.C α
            rw [← hpC]
          rw [hq_eq, ← map_sub, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
            LinearMap.smul_apply, one_apply_eq_self] at hqv
          exact hqv
        exact (sub_eq_zero.mp ((smul_eq_zero.mp h_smul).resolve_right hv_ne)).symm
      obtain ⟨μ, hμ_eig⟩ := Module.End.exists_eigenvalue T
      exact ⟨μ, hμ_eig, by dsimp only; rw [hpC, Polynomial.eval_C, hα_eq]⟩
    · -- Case 2: p is nonconstant, so q = p - C α is nonconstant (hence nonzero)
      have hq_ne : q ≠ 0 := by
        intro h0
        have hp_eq : p = Polynomial.C α := sub_eq_zero.mp h0
        apply hdeg
        rw [hp_eq, Polynomial.natDegree_C]
      obtain ⟨μ, hμ_root, hμ_eig⟩ :=
        exists_eigenvalue_of_aeval_apply_eq_zero T v hv_ne q.natDegree q le_rfl hq_ne hqv
      have h_eval : Polynomial.eval μ p = α := by
        have : Polynomial.eval μ p - α = 0 := by
          simpa [q, Polynomial.eval_sub, Polynomial.eval_C] using hμ_root
        exact sub_eq_zero.mp this
      exact ⟨μ, hμ_eig, h_eval⟩
  · -- Reverse inclusion: p(σ(T)) ⊆ σ(p(T))
    rintro ⟨μ, hμ, rfl⟩
    rw [Set.mem_ofPred_eq, Module.End.hasEigenvalue_iff] at hμ ⊢
    have h_exists_v : ∃ v ∈ Module.End.eigenspace T μ, v ≠ 0 := by
      by_contra h_none
      push Not at h_none
      apply hμ
      ext v
      simp only [Submodule.mem_bot]
      exact ⟨fun hv => h_none v hv, fun hv => hv ▸ Submodule.zero_mem _⟩
    obtain ⟨v, hv_mem, hv_ne⟩ := h_exists_v
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    have hv_p : v ∈ Module.End.eigenspace (Polynomial.aeval T p) (Polynomial.eval μ p) := by
      rw [Module.End.mem_eigenspace_iff]
      exact aeval_apply_of_apply_eq_smul T μ v hv_mem p
    exact fun hbot => hv_ne (by rw [hbot] at hv_p; exact hv_p)

-- Zone 6: Non-Degenerate Witness Lemma
/--
Explicit non-degenerate witness on `V = ℂ²` with `T(z₀, z₁) = (z₀, 2z₁)` and `p(z) = z²`,
satisfying all hypotheses of `polynomial_spectral_mapping_complex`.
-/
lemma polynomial_spectral_mapping_complex_witness :
    let T : Module.End ℂ (Fin 2 → ℂ) :=
      { toFun := fun z i => if i = 0 then z 0 else 2 * z 1
        map_add' := fun x y => by ext i; fin_cases i <;> simp [mul_add]
        map_smul' := fun c x => by ext i; fin_cases i <;> simp [mul_left_comm] }
    let p : Polynomial ℂ := Polynomial.X ^ 2
    (FiniteDimensional ℂ (Fin 2 → ℂ) ∨ 1 ≤ p.natDegree) ∧
    Module.End.HasEigenvalue T 1 ∧
    Module.End.HasEigenvalue T 2 ∧
    Module.End.HasEigenvalue (Polynomial.aeval T p) 1 ∧
    Module.End.HasEigenvalue (Polynomial.aeval T p) 4 := by
  intro T p
  have h1 : Module.End.HasEigenvalue T 1 := by
    rw [Module.End.hasEigenvalue_iff]
    let e0 : Fin 2 → ℂ := fun i => if i = 0 then 1 else 0
    have he0_ne : e0 ≠ 0 := by
      intro h0
      have := congr_fun h0 0
      simp [e0] at this
    have he0_mem : e0 ∈ Module.End.eigenspace T 1 := by
      rw [Module.End.mem_eigenspace_iff]
      ext i; fin_cases i <;> simp [T, e0]
    exact fun hbot => he0_ne (by rw [hbot] at he0_mem; exact he0_mem)
  have h2 : Module.End.HasEigenvalue T 2 := by
    rw [Module.End.hasEigenvalue_iff]
    let e1 : Fin 2 → ℂ := fun i => if i = 1 then 1 else 0
    have he1_ne : e1 ≠ 0 := by
      intro h0
      have := congr_fun h0 1
      simp [e1] at this
    have he1_mem : e1 ∈ Module.End.eigenspace T 2 := by
      rw [Module.End.mem_eigenspace_iff]
      ext i; fin_cases i <;> simp [T, e1]
    exact fun hbot => he1_ne (by rw [hbot] at he1_mem; exact he1_mem)
  have h_hyp : FiniteDimensional ℂ (Fin 2 → ℂ) ∨ 1 ≤ p.natDegree :=
    Or.inl inferInstance
  have h_map := polynomial_spectral_mapping_complex T p h_hyp
  have h1_p : Module.End.HasEigenvalue (Polynomial.aeval T p) 1 := by
    change 1 ∈ {α : ℂ | Module.End.HasEigenvalue (Polynomial.aeval T p) α}
    rw [h_map]
    exact ⟨1, h1, by norm_num [p]⟩
  have h4_p : Module.End.HasEigenvalue (Polynomial.aeval T p) 4 := by
    change 4 ∈ {α : ℂ | Module.End.HasEigenvalue (Polynomial.aeval T p) α}
    rw [h_map]
    exact ⟨2, h2, by norm_num [p]⟩
  exact ⟨h_hyp, h1, h2, h1_p, h4_p⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.polynomial_spectral_mapping_complex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polynomial_spectral_mapping_complex

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.polynomial_spectral_mapping_complex_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polynomial_spectral_mapping_complex_witness

end QuantBible.LinearAnalysis1.Module5.Chapter2
