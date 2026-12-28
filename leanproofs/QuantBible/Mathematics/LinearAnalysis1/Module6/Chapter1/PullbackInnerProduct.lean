import Mathlib.Analysis.RCLike.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 6 - Inner Product Spaces
# Chapter: Chapter 1 - Inner Products and Norms
# Target: Proposition: Pullback Inner Product under Linear Maps
# Markdown Proof: [[Proof of Pullback Inner Product under Linear Maps]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed.,
  Chapter 6, Section 6A (Inner Products and Norms)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]` models `𝔽 ∈ {ℝ, ℂ}`,
  `[AddCommGroup V] [Module 𝕜 V]` models the vector space `V` over `𝔽`, and
  `[AddCommGroup W] [Module 𝕜 W]` models the underlying vector space of `W` over `𝔽`.
-/

-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
Packages the five defining axioms of an inner product over `𝔽 ∈ {ℝ, ℂ}` in the
Axler convention (additive and homogeneous in the first slot, conjugate-symmetric).

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., Definition 6.3.
-/
structure IsPullbackInnerProduct
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (ip : V → V → 𝕜) : Prop where
  positivity_re : ∀ v : V, 0 ≤ RCLike.re (ip v v)
  positivity_im : ∀ v : V, RCLike.im (ip v v) = 0
  definiteness : ∀ v : V, ip v v = 0 ↔ v = 0
  add_left : ∀ u v w : V, ip (u + v) w = ip u w + ip v w
  smul_left : ∀ (c : 𝕜) (u v : V), ip (c • u) v = c * ip u v
  conj_symm : ∀ u v : V, starRingEnd 𝕜 (ip v u) = ip u v

/--
Defines the pullback pairing `⟨u, v⟩₁ := ⟨S u, S v⟩` induced by a linear map `S : V →ₗ[𝕜] W`
and a pairing `ipW : W → W → 𝕜`.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., Section 6A.
-/
def pullbackPairing
    {𝕜 : Type*} [RCLike 𝕜]
    {V W : Type*} [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
    (ipW : W → W → 𝕜) (S : V →ₗ[𝕜] W) (u v : V) : 𝕜 :=
  ipW (S u) (S v)

/--
Verifies that `pullbackPairing` collapses identically to `ipW` when `S` is the identity map.
-/
lemma pullback_pairing_id_bridge
    {𝕜 : Type*} [RCLike 𝕜]
    {W : Type*} [AddCommGroup W] [Module 𝕜 W]
    (ipW : W → W → 𝕜) (u v : W) :
    pullbackPairing ipW (LinearMap.id : W →ₗ[𝕜] W) u v = ipW u v := by
  rfl

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes the unconditional axioms (positivity, additivity in the first slot,
homogeneity in the first slot, and conjugate symmetry) for `pullbackPairing`
without any injectivity hypothesis on `S`.
-/
private lemma pullback_positivity_re
    {𝕜 : Type*} [RCLike 𝕜]
    {V W : Type*} [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
    (ipW : W → W → 𝕜) (h_ipW : IsPullbackInnerProduct ipW)
    (S : V →ₗ[𝕜] W) (v : V) :
    0 ≤ RCLike.re (pullbackPairing ipW S v v) :=
  h_ipW.positivity_re (S v)

private lemma pullback_positivity_im
    {𝕜 : Type*} [RCLike 𝕜]
    {V W : Type*} [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
    (ipW : W → W → 𝕜) (h_ipW : IsPullbackInnerProduct ipW)
    (S : V →ₗ[𝕜] W) (v : V) :
    RCLike.im (pullbackPairing ipW S v v) = 0 :=
  h_ipW.positivity_im (S v)

private lemma pullback_add_left
    {𝕜 : Type*} [RCLike 𝕜]
    {V W : Type*} [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
    (ipW : W → W → 𝕜) (h_ipW : IsPullbackInnerProduct ipW)
    (S : V →ₗ[𝕜] W) (u v w : V) :
    pullbackPairing ipW S (u + v) w =
      pullbackPairing ipW S u w + pullbackPairing ipW S v w := by
  calc
    pullbackPairing ipW S (u + v) w
        = ipW (S (u + v)) (S w) := rfl
    _ = ipW (S u + S v) (S w) := by rw [map_add]
    _ = ipW (S u) (S w) + ipW (S v) (S w) := h_ipW.add_left (S u) (S v) (S w)
    _ = pullbackPairing ipW S u w + pullbackPairing ipW S v w := rfl

private lemma pullback_smul_left
    {𝕜 : Type*} [RCLike 𝕜]
    {V W : Type*} [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
    (ipW : W → W → 𝕜) (h_ipW : IsPullbackInnerProduct ipW)
    (S : V →ₗ[𝕜] W) (c : 𝕜) (u v : V) :
    pullbackPairing ipW S (c • u) v = c * pullbackPairing ipW S u v := by
  calc
    pullbackPairing ipW S (c • u) v
        = ipW (S (c • u)) (S v) := rfl
    _ = ipW (c • S u) (S v) := by rw [map_smul]
    _ = c * ipW (S u) (S v) := h_ipW.smul_left c (S u) (S v)
    _ = c * pullbackPairing ipW S u v := rfl

private lemma pullback_conj_symm
    {𝕜 : Type*} [RCLike 𝕜]
    {V W : Type*} [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
    (ipW : W → W → 𝕜) (h_ipW : IsPullbackInnerProduct ipW)
    (S : V →ₗ[𝕜] W) (u v : V) :
    starRingEnd 𝕜 (pullbackPairing ipW S v u) = pullbackPairing ipW S u v :=
  h_ipW.conj_symm (S u) (S v)

-- Zone 5: Primary Target Theorem
/--
The pullback pairing `⟨u, v⟩₁ := ⟨S u, S v⟩` induced by a linear map `S : V →ₗ[𝕜] W`
into an inner product space `(W, ipW)` is an inner product on `V` if and only if
`S` is injective.
-/
theorem pullback_inner_product_iff_injective
    {𝕜 : Type*} [RCLike 𝕜]
    {V W : Type*} [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
    (ipW : W → W → 𝕜)
    (h_ipW : IsPullbackInnerProduct ipW)
    (S : V →ₗ[𝕜] W) :
    IsPullbackInnerProduct (pullbackPairing ipW S) ↔ Function.Injective S := by
  -- Milestone 1: Equivalence of vanishing pullback norm and membership in the null space.
  have h_def_iff : ∀ v : V, pullbackPairing ipW S v v = 0 ↔ v ∈ LinearMap.ker S := by
    intro v
    calc
      pullbackPairing ipW S v v = 0
          ↔ ipW (S v) (S v) = 0 := Iff.rfl
      _ ↔ S v = 0 := h_ipW.definiteness (S v)
      _ ↔ v ∈ LinearMap.ker S := Iff.rfl
  constructor
  · -- Forward direction: inner product implies injectivity via the null-space criterion.
    intro h_ipV
    have h_ker_bot : LinearMap.ker S = ⊥ := by
      ext v
      constructor
      · intro hv
        have h_zero : pullbackPairing ipW S v v = 0 := (h_def_iff v).mpr hv
        exact (h_ipV.definiteness v).mp h_zero
      · intro hv
        rw [Submodule.mem_bot] at hv
        rw [hv]
        exact Submodule.zero_mem (LinearMap.ker S)
    exact (LinearMap.ker_eq_bot).mp h_ker_bot
  · -- Converse direction: injectivity implies definiteness; combine with unconditional axioms.
    intro h_inj
    have h_ker_bot : LinearMap.ker S = ⊥ := (LinearMap.ker_eq_bot).mpr h_inj
    refine
      { positivity_re := pullback_positivity_re ipW h_ipW S
        positivity_im := pullback_positivity_im ipW h_ipW S
        definiteness := fun v => by
          rw [h_def_iff v, h_ker_bot, Submodule.mem_bot]
        add_left := pullback_add_left ipW h_ipW S
        smul_left := pullback_smul_left ipW h_ipW S
        conj_symm := pullback_conj_symm ipW h_ipW S }

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `pullback_inner_product_iff_injective` are jointly
satisfiable by the explicit witness `V = ℝ`, `W = ℝ × ℝ` with the Euclidean inner
product, and the injective linear map `S(x) = (x, 0)`.
-/
lemma pullback_inner_product_iff_injective_witness :
    ∃ (ipW : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (S : ℝ →ₗ[ℝ] (ℝ × ℝ)),
      IsPullbackInnerProduct ipW ∧
      Function.Injective S ∧
      IsPullbackInnerProduct (pullbackPairing ipW S) ∧
      (1 : ℝ) ≠ 0 ∧
      S 1 ≠ S 0 := by
  let ipW : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun p q => p.1 * q.1 + p.2 * q.2
  let S : ℝ →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun x => (x, 0)
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun c x => by ext <;> simp }
  have h_ipW : IsPullbackInnerProduct ipW :=
    { positivity_re := fun p => by
        change 0 ≤ p.1 * p.1 + p.2 * p.2
        nlinarith
      positivity_im := fun _ => rfl
      definiteness := fun p => by
        change p.1 * p.1 + p.2 * p.2 = 0 ↔ p = 0
        constructor
        · intro hp
          have h1 : p.1 = 0 := by nlinarith
          have h2 : p.2 = 0 := by nlinarith
          ext <;> assumption
        · intro hp
          rw [hp]
          simp
      add_left := fun p q r => by
        change (p.1 + q.1) * r.1 + (p.2 + q.2) * r.2 =
          (p.1 * r.1 + p.2 * r.2) + (q.1 * r.1 + q.2 * r.2)
        ring
      smul_left := fun c p q => by
        change (c * p.1) * q.1 + (c * p.2) * q.2 = c * (p.1 * q.1 + p.2 * q.2)
        ring
      conj_symm := fun p q => by
        change q.1 * p.1 + q.2 * p.2 = p.1 * q.1 + p.2 * q.2
        ring }
  have h_inj : Function.Injective S := by
    intro x y hxy
    exact congrArg Prod.fst hxy
  have h_ipV : IsPullbackInnerProduct (pullbackPairing ipW S) :=
    (pullback_inner_product_iff_injective ipW h_ipW S).mpr h_inj
  refine ⟨ipW, S, h_ipW, h_inj, h_ipV, by norm_num, ?_⟩
  intro h
  have : (1 : ℝ) = 0 := congrArg Prod.fst h
  norm_num at this

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.pullback_pairing_id_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pullback_pairing_id_bridge

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.pullback_inner_product_iff_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pullback_inner_product_iff_injective

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.pullback_inner_product_iff_injective_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pullback_inner_product_iff_injective_witness

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1
