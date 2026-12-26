module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimension-Surplus Intersection Criterion for Subspaces

Formalization of the two-subspace and three-subspace dimension-surplus
intersection criteria over a field `𝕜` (specializing to `ℝ` or `ℂ`) in a
finite-dimensional vector space `V`.
-/

@[expose] public section

namespace QuantBible.LA1.Module2.Chapter3.DimSurplusIntersection

section General

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]

/-- Two-subspace surplus bound (integer form, matching the subtraction form in the proof):
`dim(U ∩ W) ≥ dim U + dim W - dim V`. -/
theorem finrank_inf_ge_sub (U W : Submodule 𝕜 V) :
    (Module.finrank 𝕜 U : ℤ) + Module.finrank 𝕜 W - Module.finrank 𝕜 V ≤
      Module.finrank 𝕜 (U ⊓ W : Submodule 𝕜 V) := by
  have hdim :
      Module.finrank 𝕜 (U ⊔ W : Submodule 𝕜 V) + Module.finrank 𝕜 (U ⊓ W : Submodule 𝕜 V) =
        Module.finrank 𝕜 U + Module.finrank 𝕜 W :=
    Submodule.finrank_sup_add_finrank_inf_eq U W
  have hmono : Module.finrank 𝕜 (U ⊔ W : Submodule 𝕜 V) ≤ Module.finrank 𝕜 V :=
    Submodule.finrank_le (U ⊔ W)
  omega

/-- Two-subspace surplus criterion: if `dim U + dim W > dim V`, then `U ∩ W ≠ {0}`. -/
theorem inf_ne_bot_of_finrank_lt_add {U W : Submodule 𝕜 V}
    (h : Module.finrank 𝕜 V < Module.finrank 𝕜 U + Module.finrank 𝕜 W) :
    U ⊓ W ≠ ⊥ := by
  have hbound := finrank_inf_ge_sub U W
  have hpos : 0 < Module.finrank 𝕜 (U ⊓ W : Submodule 𝕜 V) := by omega
  intro hbot
  rw [hbot, finrank_bot] at hpos
  omega

/-- Three-subspace surplus bound (integer form):
`dim(V₁ ∩ V₂ ∩ V₃) ≥ dim V₁ + dim V₂ + dim V₃ - 2 * dim V`. -/
theorem finrank_inf3_ge_sub (V₁ V₂ V₃ : Submodule 𝕜 V) :
    (Module.finrank 𝕜 V₁ : ℤ) + Module.finrank 𝕜 V₂ + Module.finrank 𝕜 V₃ -
        2 * Module.finrank 𝕜 V ≤
      Module.finrank 𝕜 (V₁ ⊓ V₂ ⊓ V₃ : Submodule 𝕜 V) := by
  have h12 := finrank_inf_ge_sub V₁ V₂
  have h123 := finrank_inf_ge_sub (V₁ ⊓ V₂) V₃
  omega

/-- Three-subspace surplus criterion:
if `dim V₁ + dim V₂ + dim V₃ > 2 * dim V`, then `V₁ ∩ V₂ ∩ V₃ ≠ {0}`. -/
theorem inf3_ne_bot_of_two_mul_finrank_lt_add {V₁ V₂ V₃ : Submodule 𝕜 V}
    (h : 2 * Module.finrank 𝕜 V <
      Module.finrank 𝕜 V₁ + Module.finrank 𝕜 V₂ + Module.finrank 𝕜 V₃) :
    V₁ ⊓ V₂ ⊓ V₃ ≠ ⊥ := by
  have hbound := finrank_inf3_ge_sub V₁ V₂ V₃
  have hpos : 0 < Module.finrank 𝕜 (V₁ ⊓ V₂ ⊓ V₃ : Submodule 𝕜 V) := by omega
  intro hbot
  rw [hbot, finrank_bot] at hpos
  omega

end General

end QuantBible.LA1.Module2.Chapter3.DimSurplusIntersection
