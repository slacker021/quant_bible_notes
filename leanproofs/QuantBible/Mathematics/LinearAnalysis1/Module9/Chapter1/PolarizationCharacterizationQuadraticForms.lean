import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.DirectSumDecompositionSymmetricAlternating
import Mathlib.Tactic.NormNum

/-!
# Volume: Linear Analysis 1
# Chapter: Module 9 - Multilinearity and Determinants, Chapter 1
# Target: Polarization Characterization of Quadratic Forms
# Markdown Proof:
  [[Proof of Polarization Characterization of Quadratic Forms]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed. (2024), Chapter 9;
  standard polarization characterization of quadratic forms over fields of characteristic ≠ 2.
# Signature Fidelity Note: Generalized from `F ∈ {ℝ, ℂ}` to any field `F` with `(2 : F) ≠ 0`,
  and the finite-dimensionality / nonzeroness assumptions on `V` are omitted since none of the
  four equivalences require them.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module9.Chapter1

section Definitions

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/--
Condition (a): `q : V → F` is a quadratic form, i.e., `q v = β v v` for some
bilinear form `β : LinearMap.BilinForm F V`.
-/
def IsQuadraticFormOfBilin (q : V → F) : Prop :=
  ∃ β : LinearMap.BilinForm F V, ∀ v : V, q v = β v v

/--
Condition (b): there exists a unique symmetric bilinear form `ρ ∈ symBilinSubmodule F V`
such that `q v = ρ v v` for all `v : V`.
-/
def HasUniqueSymBilin (q : V → F) : Prop :=
  ∃! ρ : LinearMap.BilinForm F V, ρ ∈ symBilinSubmodule F V ∧ ∀ v : V, q v = ρ v v

/--
Condition (c): `q` is homogeneous of degree `2` (`q (c • v) = c ^ 2 * q v`) and
the polarization difference `(u, w) ↦ q (u + w) - q u - q w` agrees with some
symmetric bilinear form `γ ∈ symBilinSubmodule F V`.
-/
def IsHomogTwoAndSymPolarized (q : V → F) : Prop :=
  (∀ (c : F) (v : V), q (c • v) = c ^ 2 * q v) ∧
  ∃ γ : LinearMap.BilinForm F V,
    γ ∈ symBilinSubmodule F V ∧ ∀ u w : V, γ u w = q (u + w) - q u - q w

/--
Condition (d): `q (2 • v) = 4 * q v` for all `v : V` and the polarization difference
`(u, w) ↦ q (u + w) - q u - q w` agrees with some symmetric bilinear form
`γ ∈ symBilinSubmodule F V`.
-/
def IsTwoHomogAndSymPolarized (q : V → F) : Prop :=
  (∀ v : V, q ((2 : F) • v) = 4 * q v) ∧
  ∃ γ : LinearMap.BilinForm F V,
    γ ∈ symBilinSubmodule F V ∧ ∀ u w : V, γ u w = q (u + w) - q u - q w

end Definitions

section MainTheorems

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/--
**(a) ⇒ (b):** Every quadratic form over a field of characteristic ≠ 2 is represented
by a unique symmetric bilinear form.
-/
theorem polarization_a_imp_b
    (h_char : (2 : F) ≠ 0)
    (q : V → F)
    (ha : IsQuadraticFormOfBilin q) :
    HasUniqueSymBilin q := by
  obtain ⟨β, hβ⟩ := ha
  obtain ⟨hρ_sym, hα_alt, h_sum⟩ := bilin_decomp_parts h_char β
  refine ⟨(2 : F)⁻¹ • (β + β.flip), ⟨hρ_sym, ?_⟩, ?_⟩
  · intro v
    have h_add : ((2 : F)⁻¹ • (β + β.flip)) v v + ((2 : F)⁻¹ • (β - β.flip)) v v = β v v := by
      have := congrArg (fun f : LinearMap.BilinForm F V => f v v) h_sum
      simpa using this
    rw [hα_alt v, add_zero] at h_add
    rw [hβ v, h_add]
  · intro ρ' ⟨hρ'_sym, hρ'⟩
    have h_diff_sym : ρ' - (2 : F)⁻¹ • (β + β.flip) ∈ symBilinSubmodule F V :=
      Submodule.sub_mem _ hρ'_sym hρ_sym
    have h_diff_alt : ρ' - (2 : F)⁻¹ • (β + β.flip) ∈ altBilinSubmodule F V := by
      intro v
      have h_add : ((2 : F)⁻¹ • (β + β.flip)) v v + ((2 : F)⁻¹ • (β - β.flip)) v v = β v v := by
        have := congrArg (fun f : LinearMap.BilinForm F V => f v v) h_sum
        simpa using this
      rw [hα_alt v, add_zero] at h_add
      simp only [LinearMap.sub_apply, sub_eq_zero]
      rw [← hρ' v, hβ v, ← h_add]
    have h_disj := (direct_sum_sym_alt (V := V) h_char).disjoint
    rw [Submodule.disjoint_def] at h_disj
    exact sub_eq_zero.mp (h_disj _ h_diff_sym h_diff_alt)

/--
**(b) ⇒ (c):** If `q` is represented by a unique symmetric bilinear form `ρ`, then
`q (c • v) = c ^ 2 * q v` and `(u, w) ↦ q (u + w) - q u - q w` equals `2 • ρ`,
which is symmetric bilinear.
-/
theorem polarization_b_imp_c
    (q : V → F)
    (hb : HasUniqueSymBilin q) :
    IsHomogTwoAndSymPolarized q := by
  obtain ⟨ρ, ⟨hρ_sym, hρ⟩, _⟩ := hb
  refine ⟨?_, (2 : F) • ρ, Submodule.smul_mem _ (2 : F) hρ_sym, ?_⟩
  · intro c v
    rw [hρ (c • v), hρ v]
    simp [map_smul, LinearMap.smul_apply]
    ring
  · intro u w
    rw [hρ (u + w), hρ u, hρ w]
    simp only [LinearMap.smul_apply, smul_eq_mul, map_add, LinearMap.add_apply]
    rw [hρ_sym w u]
    ring

/--
**(c) ⇒ (d):** Setting `c = 2` in homogeneity of degree `2` gives `q (2 • v) = 4 * q v`.
-/
theorem polarization_c_imp_d
    (q : V → F)
    (hc : IsHomogTwoAndSymPolarized q) :
    IsTwoHomogAndSymPolarized q := by
  obtain ⟨h_homog, h_pol⟩ := hc
  refine ⟨?_, h_pol⟩
  intro v
  have h2 := h_homog (2 : F) v
  have h4 : (2 : F) ^ 2 = 4 := by ring
  rw [h4] at h2
  exact h2

/--
**(d) ⇒ (a):** Over a field of characteristic ≠ 2, if `q (2 • v) = 4 * q v` and
`γ(u, w) = q (u + w) - q u - q w` is symmetric bilinear, then `ρ = (2 : F)⁻¹ • γ`
is a bilinear form with `q v = ρ v v`.
-/
theorem polarization_d_imp_a
    (h_char : (2 : F) ≠ 0)
    (q : V → F)
    (hd : IsTwoHomogAndSymPolarized q) :
    IsQuadraticFormOfBilin q := by
  obtain ⟨h_two, γ, _, hγ⟩ := hd
  refine ⟨(2 : F)⁻¹ • γ, ?_⟩
  intro v
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [hγ v v]
  have h2v : v + v = (2 : F) • v := by rw [two_smul]
  rw [h2v, h_two v]
  field_simp [h_char]
  ring

/--
**Polarization Characterization of Quadratic Forms:** Over a field of characteristic ≠ 2,
conditions (a), (b), (c), and (d) are pairwise equivalent.
-/
theorem polarization_characterization_quadratic_forms
    (h_char : (2 : F) ≠ 0)
    (q : V → F) :
    (IsQuadraticFormOfBilin q ↔ HasUniqueSymBilin q) ∧
    (HasUniqueSymBilin q ↔ IsHomogTwoAndSymPolarized q) ∧
    (IsHomogTwoAndSymPolarized q ↔ IsTwoHomogAndSymPolarized q) ∧
    (IsTwoHomogAndSymPolarized q ↔ IsQuadraticFormOfBilin q) := by
  have hab := polarization_a_imp_b h_char q
  have hbc := polarization_b_imp_c q
  have hcd := polarization_c_imp_d q
  have hda := polarization_d_imp_a h_char q
  exact ⟨⟨hab, fun hb => hda (hcd (hbc hb))⟩,
         ⟨hbc, fun hc => hab (hda (hcd hc))⟩,
         ⟨hcd, fun hd => hbc (hab (hda hd))⟩,
         ⟨hda, fun ha => hcd (hbc (hab ha))⟩⟩

end MainTheorems

section NonVacuityWitness

/--
Explicit non-vacuity witness on `V = Fin 2 → ℝ` with
`q₀(x) = x 0 ^ 2 + 4 * x 0 * x 1 - x 1 ^ 2` and symmetric bilinear form
`ρ₀(x, y) = x 0 * y 0 + 2 * x 0 * y 1 + 2 * x 1 * y 0 - x 1 * y 1`.
All four conditions hold simultaneously, and `q₀ ≠ 0`.
-/
lemma polarization_characterization_witness :
    let q₀ : (Fin 2 → ℝ) → ℝ := fun x => x 0 ^ 2 + 4 * x 0 * x 1 - x 1 ^ 2
    (2 : ℝ) ≠ 0 ∧
    q₀ ≠ 0 ∧
    IsQuadraticFormOfBilin q₀ ∧
    HasUniqueSymBilin q₀ ∧
    IsHomogTwoAndSymPolarized q₀ ∧
    IsTwoHomogAndSymPolarized q₀ := by
  let q₀ : (Fin 2 → ℝ) → ℝ := fun x => x 0 ^ 2 + 4 * x 0 * x 1 - x 1 ^ 2
  have h_char : (2 : ℝ) ≠ 0 := by norm_num
  have h_ne_zero : q₀ ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (Pi.single 0 1)
    simp [q₀] at h1
  let ρ₀ : LinearMap.BilinForm ℝ (Fin 2 → ℝ) :=
    LinearMap.mk₂ ℝ (fun x y => x 0 * y 0 + 2 * x 0 * y 1 + 2 * x 1 * y 0 - x 1 * y 1)
      (by intro x₁ x₂ y; simp; ring)
      (by intro c x y; simp; ring)
      (by intro x y₁ y₂; simp; ring)
      (by intro c x y; simp; ring)
  have ha : IsQuadraticFormOfBilin q₀ := by
    refine ⟨ρ₀, ?_⟩
    intro v
    change v 0 ^ 2 + 4 * v 0 * v 1 - v 1 ^ 2 =
      v 0 * v 0 + 2 * v 0 * v 1 + 2 * v 1 * v 0 - v 1 * v 1
    ring
  have hb : HasUniqueSymBilin q₀ := polarization_a_imp_b h_char q₀ ha
  have hc : IsHomogTwoAndSymPolarized q₀ := polarization_b_imp_c q₀ hb
  have hd : IsTwoHomogAndSymPolarized q₀ := polarization_c_imp_d q₀ hc
  exact ⟨h_char, h_ne_zero, ha, hb, hc, hd⟩

end NonVacuityWitness

section AxiomChecks

/--
info: 'QuantBible.LinearAnalysis1.Module9.Chapter1.polarization_a_imp_b' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polarization_a_imp_b

/--
info: 'QuantBible.LinearAnalysis1.Module9.Chapter1.polarization_b_imp_c' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polarization_b_imp_c

/--
info: 'QuantBible.LinearAnalysis1.Module9.Chapter1.polarization_c_imp_d' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polarization_c_imp_d

/--
info: 'QuantBible.LinearAnalysis1.Module9.Chapter1.polarization_d_imp_a' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polarization_d_imp_a

/--
info: 'QuantBible.LinearAnalysis1.Module9.Chapter1.polarization_characterization_quadratic_forms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polarization_characterization_quadratic_forms

/--
info: 'QuantBible.LinearAnalysis1.Module9.Chapter1.polarization_characterization_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polarization_characterization_witness

end AxiomChecks

end QuantBible.LinearAnalysis1.Module9.Chapter1
