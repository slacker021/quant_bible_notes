-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8 - Operators on Complex Vector Spaces, Chapter 1
# Target: Theorem: Restriction of Shifted Operators to Generalized Eigenspaces
# Markdown Proof: [[Proof of Restriction of Shifted Operators to Generalized Eigenspaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, 8.21
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: The Markdown statement restricts the scalar field to
  `F ∈ {ℝ, ℂ}`. This formalization states the result over an arbitrary field `𝔽`
  with `[Field 𝔽]`, which strictly generalizes both `ℝ` and `ℂ`. The generalized
  eigenspace `G(λ, T)` is represented by Mathlib's canonical
  `Module.End.maxGenEigenspace T lam`. The finite-dimensionality assumption is
  encoded by `[FiniteDimensional 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1

-- Zone 4: Private Algebraic Helper Lemmas

/--
Verifies that for every scalar `μ`, the maximal generalized eigenspace `G(λ, T)` is
invariant under the shifted operator `T - μ • 1`.
-/
lemma shifted_mapsTo_maxGenEigenspace
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (T : Module.End 𝔽 V) (lam mu : 𝔽) :
    ∀ v ∈ T.maxGenEigenspace lam, (T - mu • (1 : Module.End 𝔽 V)) v ∈ T.maxGenEigenspace lam := by
  intro v hv
  -- Because `T - μ • 1` commutes with `(T - λ • 1)^k`, it preserves each kernel.
  rw [Module.End.mem_maxGenEigenspace] at hv ⊢
  obtain ⟨k, hk⟩ := hv
  refine ⟨k, ?_⟩
  have h_comm : Commute (T - lam • (1 : Module.End 𝔽 V)) (T - mu • (1 : Module.End 𝔽 V)) := by
    have h1 : Commute T T := Commute.refl T
    have h2 : Commute T (mu • (1 : Module.End 𝔽 V)) :=
      (Commute.one_right T).smul_right mu
    have h3 : Commute (lam • (1 : Module.End 𝔽 V)) T :=
      (Commute.one_left T).smul_left lam
    have h4 : Commute (lam • (1 : Module.End 𝔽 V)) (mu • (1 : Module.End 𝔽 V)) :=
      ((Commute.one_right (1 : Module.End 𝔽 V)).smul_left lam).smul_right mu
    exact (h1.sub_right h2).sub_left (h3.sub_right h4)
  have h_pow_comm :
      ((T - lam • (1 : Module.End 𝔽 V)) ^ k) * (T - mu • (1 : Module.End 𝔽 V)) =
      (T - mu • (1 : Module.End 𝔽 V)) * ((T - lam • (1 : Module.End 𝔽 V)) ^ k) :=
    h_comm.pow_left k
  calc
    ((T - lam • (1 : Module.End 𝔽 V)) ^ k) ((T - mu • (1 : Module.End 𝔽 V)) v)
        = (((T - lam • (1 : Module.End 𝔽 V)) ^ k) * (T - mu • (1 : Module.End 𝔽 V))) v := rfl
    _ = ((T - mu • (1 : Module.End 𝔽 V)) * ((T - lam • (1 : Module.End 𝔽 V)) ^ k)) v := by
        rw [h_pow_comm]
    _ = (T - mu • (1 : Module.End 𝔽 V)) (((T - lam • (1 : Module.End 𝔽 V)) ^ k) v) := rfl
    _ = (T - mu • (1 : Module.End 𝔽 V)) 0 := by rw [hk]
    _ = 0 := map_zero _

/--
Relates powers of the restricted shifted operator `N = (T - λ • 1)|_{G(λ, T)}` to powers
of `T - λ • 1` on the ambient space `V`.
-/
private lemma restrict_pow_coe
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (T : Module.End 𝔽 V) (lam : 𝔽)
    (h_inv : ∀ v ∈ T.maxGenEigenspace lam,
      (T - lam • (1 : Module.End 𝔽 V)) v ∈ T.maxGenEigenspace lam)
    (k : ℕ) (v : T.maxGenEigenspace lam) :
    ((((T - lam • (1 : Module.End 𝔽 V)).restrict h_inv) ^ k) v : V) =
      ((T - lam • (1 : Module.End 𝔽 V)) ^ k) (v : V) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    calc
      ((((T - lam • (1 : Module.End 𝔽 V)).restrict h_inv) ^ (k + 1)) v : V)
          = (((T - lam • (1 : Module.End 𝔽 V)).restrict h_inv)
              ((((T - lam • (1 : Module.End 𝔽 V)).restrict h_inv) ^ k) v) : V) := by
          rw [pow_succ']; rfl
      _ = (T - lam • (1 : Module.End 𝔽 V))
            ((((T - lam • (1 : Module.End 𝔽 V)).restrict h_inv) ^ k) v : V) := rfl
      _ = (T - lam • (1 : Module.End 𝔽 V)) (((T - lam • (1 : Module.End 𝔽 V)) ^ k) (v : V)) := by
          rw [ih]
      _ = ((T - lam • (1 : Module.End 𝔽 V)) ^ (k + 1)) (v : V) := by
          rw [pow_succ']; rfl

-- Zone 5: Primary Target Theorems

section Part1

/--
Part 1: The restriction of `T - λ • 1` to the generalized eigenspace `G(λ, T)` is
nilpotent and satisfies `N ^ (dim G(λ, T)) = 0`.
-/
theorem restriction_shifted_nilpotent
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (T : Module.End 𝔽 V) (lam : 𝔽) :
    let h_inv := shifted_mapsTo_maxGenEigenspace T lam lam
    let N : Module.End 𝔽 (T.maxGenEigenspace lam) := (T - lam • 1).restrict h_inv
    IsNilpotent N ∧ N ^ (Module.finrank 𝔽 (T.maxGenEigenspace lam)) = 0 := by
  intro h_inv N
  -- Milestone 1: Every vector in `G(λ, T)` is annihilated by some power of `N`.
  have h_ptwise : ∀ v : T.maxGenEigenspace lam, ∃ k : ℕ, (N ^ k) v = 0 := by
    intro v
    have hv := v.property
    rw [Module.End.mem_maxGenEigenspace] at hv
    obtain ⟨k, hk⟩ := hv
    refine ⟨k, Subtype.ext ?_⟩
    rw [restrict_pow_coe T lam h_inv k v, hk]
    rfl
  -- Milestone 2: The kernel chain of `N` stabilizes at `r = finrank 𝔽 G(λ, T)`.
  set r : ℕ := Module.finrank 𝔽 (T.maxGenEigenspace lam)
  have h_stab : ∀ m : ℕ, r ≤ m → LinearMap.ker (N ^ m) = LinearMap.ker (N ^ r) := by
    intro m hm
    apply le_antisymm
    · -- Prove stabilization by showing the strictly ascending kernel chain has length ≤ r.
      have h_mono : ∀ k : ℕ, LinearMap.ker (N ^ k) ≤ LinearMap.ker (N ^ (k + 1)) := by
        intro k x hx
        rw [LinearMap.mem_ker] at hx ⊢
        calc
          (N ^ (k + 1)) x = N ((N ^ k) x) := by rw [pow_succ']; rfl
          _ = N 0 := by rw [hx]
          _ = 0 := map_zero N
      have h_step : ∀ k : ℕ, LinearMap.ker (N ^ k) = LinearMap.ker (N ^ (k + 1)) →
          ∀ j : ℕ, k ≤ j → LinearMap.ker (N ^ j) = LinearMap.ker (N ^ k) := by
        intro k hk j hj
        induction j, hj using Nat.le_induction with
        | base => rfl
        | succ j _ ih =>
          apply le_antisymm
          · intro x hx
            rw [LinearMap.mem_ker] at hx
            have hNx : N x ∈ LinearMap.ker (N ^ j) := by
              rw [LinearMap.mem_ker]
              simpa [pow_succ, mul_apply] using hx
            rw [ih] at hNx
            have hx' : x ∈ LinearMap.ker (N ^ (k + 1)) := by
              rw [LinearMap.mem_ker]
              simpa [pow_succ, mul_apply] using hNx
            rwa [← hk] at hx'
          · exact ih.symm.le.trans (h_mono j)
      by_cases h_exists : ∃ k ≤ r, LinearMap.ker (N ^ k) = LinearMap.ker (N ^ (k + 1))
      · obtain ⟨k, hkr, hk⟩ := h_exists
        have hm' := h_step k hk m (hkr.trans hm)
        have hr' := h_step k hk r hkr
        rw [hm', hr']
      · push Not at h_exists
        exfalso
        have h_strict : ∀ k ≤ r, LinearMap.ker (N ^ k) < LinearMap.ker (N ^ (k + 1)) :=
          fun k hkr => lt_of_le_of_ne (h_mono k) (h_exists k hkr)
        have h_dim : ∀ k ≤ r + 1, k ≤ Module.finrank 𝔽 (LinearMap.ker (N ^ k)) := by
          intro k hk
          induction k with
          | zero => exact Nat.zero_le _
          | succ k ih =>
            have hlt : Module.finrank 𝔽 (LinearMap.ker (N ^ k)) <
                Module.finrank 𝔽 (LinearMap.ker (N ^ (k + 1))) :=
              Submodule.finrank_lt_finrank_of_lt (h_strict k (Nat.lt_succ_iff.mp hk))
            exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_of_succ_le hk)) hlt)
        have h_bound : Module.finrank 𝔽 (LinearMap.ker (N ^ (r + 1))) ≤ r :=
          Submodule.finrank_le _
        have h_contra : r + 1 ≤ r := (h_dim (r + 1) le_rfl).trans h_bound
        omega
    · intro x hx
      induction m, hm using Nat.le_induction with
      | base => exact hx
      | succ m _ ih =>
        rw [LinearMap.mem_ker] at ih ⊢
        calc
          (N ^ (m + 1)) x = N ((N ^ m) x) := by rw [pow_succ']; rfl
          _ = N 0 := by rw [ih]
          _ = 0 := map_zero N
  -- Milestone 3: Conclude `N ^ r = 0` and therefore `IsNilpotent N`.
  have h_pow_zero : N ^ r = 0 := by
    ext v
    obtain ⟨k, hk⟩ := h_ptwise v
    set m : ℕ := max k r
    have h_m_ker : v ∈ LinearMap.ker (N ^ m) := by
      rw [LinearMap.mem_ker]
      have h_eq : m = (m - k) + k := (Nat.sub_add_cancel (le_max_left k r)).symm
      rw [h_eq, pow_add]
      change (N ^ (m - k)) ((N ^ k) v) = 0
      rw [hk, map_zero]
    rw [h_stab m (le_max_right k r)] at h_m_ker
    rw [LinearMap.mem_ker] at h_m_ker
    exact congrArg Subtype.val h_m_ker
  exact ⟨⟨r, h_pow_zero⟩, h_pow_zero⟩

end Part1

section Part2

/--
Part 2: For every scalar `μ ≠ λ`, the restriction of `T - μ • 1` to the generalized
eigenspace `G(λ, T)` is bijective (equivalently, invertible as a linear operator on
`G(λ, T)`).
-/
theorem restriction_shifted_bijective
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (T : Module.End 𝔽 V) (lam mu : 𝔽) (h_ne : mu ≠ lam) :
    let h_inv := shifted_mapsTo_maxGenEigenspace T lam mu
    let S : Module.End 𝔽 (T.maxGenEigenspace lam) := (T - mu • 1).restrict h_inv
    Function.Bijective S := by
  intro h_inv S
  -- Milestone 1: Prove `S` is injective by showing `ker S = ⊥`.
  have h_inj : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    by_contra h_nonzero
    have h_val_ne : (v : V) ≠ 0 := by
      intro h0
      exact h_nonzero (Subtype.ext h0)
    -- From `S v = 0`, we have `(T - μ • 1) v = 0`, hence `v` lies in `G(μ, T)`.
    have h_mu_ker : (T - mu • (1 : Module.End 𝔽 V)) (v : V) = 0 :=
      congrArg Subtype.val hv
    -- Prove `v = 0` directly: on `v`, `T - μ • 1 = 0` implies `(T - λ • 1) v = (μ - λ) • v`,
    -- so `(T - λ • 1)^k v = (μ - λ)^k • v = 0`, contradicting `μ ≠ λ` and `v ≠ 0`.
    have h_v_in_lam := v.property
    rw [Module.End.mem_maxGenEigenspace] at h_v_in_lam
    obtain ⟨k, hk⟩ := h_v_in_lam
    have h_eig : (T - lam • (1 : Module.End 𝔽 V)) (v : V) = (mu - lam) • (v : V) := by
      have hT : T (v : V) = mu • (v : V) := sub_eq_zero.mp h_mu_ker
      calc
        (T - lam • (1 : Module.End 𝔽 V)) (v : V)
            = T (v : V) - lam • (v : V) := rfl
        _ = mu • (v : V) - lam • (v : V) := by rw [hT]
        _ = (mu - lam) • (v : V) := (sub_smul mu lam (v : V)).symm
    have h_pow_eig : ∀ j : ℕ,
        ((T - lam • (1 : Module.End 𝔽 V)) ^ j) (v : V) = (mu - lam) ^ j • (v : V) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        calc
          ((T - lam • (1 : Module.End 𝔽 V)) ^ (j + 1)) (v : V)
              = (T - lam • (1 : Module.End 𝔽 V))
                  (((T - lam • (1 : Module.End 𝔽 V)) ^ j) (v : V)) := by rw [pow_succ']; rfl
          _ = (T - lam • (1 : Module.End 𝔽 V)) ((mu - lam) ^ j • (v : V)) := by rw [ih]
          _ = (mu - lam) ^ j • (T - lam • (1 : Module.End 𝔽 V)) (v : V) := map_smul _ _ _
          _ = (mu - lam) ^ j • ((mu - lam) • (v : V)) := by rw [h_eig]
          _ = ((mu - lam) ^ j * (mu - lam)) • (v : V) := by rw [smul_smul]
          _ = (mu - lam) ^ (j + 1) • (v : V) := by rw [pow_succ]
    rw [h_pow_eig k] at hk
    have h_scalar_ne : (mu - lam) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr h_ne)
    exact h_val_ne ((smul_eq_zero.mp hk).resolve_left h_scalar_ne)
  -- Milestone 2: On a finite-dimensional space, injectivity implies bijectivity.
  exact ⟨h_inj, LinearMap.surjective_of_injective h_inj⟩

end Part2

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the hypotheses of `restriction_shifted_nilpotent` and
`restriction_shifted_bijective` are jointly satisfiable on a non-degenerate
2-dimensional space `ℚ²` with `T(x₁, x₂) = (x₁ + x₂, x₂)`, `λ = 1`, and `μ = 2`.
-/
lemma restriction_shifted_witness :
    ∃ (T : Module.End ℚ (Fin 2 → ℚ)) (lam mu : ℚ),
      mu ≠ lam ∧
      (T.maxGenEigenspace lam) ≠ ⊥ ∧
      IsNilpotent ((T - lam • 1).restrict (shifted_mapsTo_maxGenEigenspace T lam lam)) ∧
      Function.Bijective ((T - mu • 1).restrict (shifted_mapsTo_maxGenEigenspace T lam mu)) := by
  let T : Module.End ℚ (Fin 2 → ℚ) :=
    { toFun := fun x => ![x 0 + x 1, x 1]
      map_add' := fun x y => by
        ext i
        fin_cases i
        · simp; ring
        · simp
      map_smul' := fun c x => by
        ext i
        fin_cases i
        · simp; ring
        · simp }
  refine ⟨T, 1, 2, by norm_num, ?_, ?_, ?_⟩
  · -- Show `e₀ = (1, 0)` is a nonzero element of `G(1, T)`.
    intro h_bot
    have h_mem : ![1, 0] ∈ T.maxGenEigenspace 1 := by
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨1, ?_⟩
      ext i
      fin_cases i <;> simp [T]
    rw [h_bot, Submodule.mem_bot] at h_mem
    have h0 := congrFun h_mem 0
    norm_num at h0
  · exact (restriction_shifted_nilpotent T 1).1
  · exact restriction_shifted_bijective T 1 2 (by norm_num)

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.restriction_shifted_nilpotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms restriction_shifted_nilpotent

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.restriction_shifted_bijective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms restriction_shifted_bijective

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.restriction_shifted_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms restriction_shifted_witness

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1
