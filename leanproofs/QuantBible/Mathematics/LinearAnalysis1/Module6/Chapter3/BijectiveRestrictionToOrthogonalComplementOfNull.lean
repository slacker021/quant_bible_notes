import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.PiL2
import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.DirectSumOrthogonalComplement

/-!
# Bijective Restriction of a Linear Map to the Orthogonal Complement of Its Null Space

Formalization of:
`Proof of Bijective Restriction of a Linear Map to the Orthogonal Complement of Its Null Space.md`
(Linear Analysis 1, Module 6 - Inner Product Spaces, Chapter 3).

Given a scalar field `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`), a finite-dimensional inner product
space `V` over `𝕜`, a vector space `W` over `𝕜`, and a linear map `T : V →ₗ[𝕜] W`,
the restriction
`S := T|_{(ker T)ᗮ} : (ker T)ᗮ →ₗ[𝕜] range T`, `S x = T x`,
is a bijective linear map (hence a linear isomorphism `(ker T)ᗮ ≃ₗ[𝕜] range T`).
-/

open scoped InnerProductSpace

namespace QuantBible.LinearAnalysis1.Module6.Chapter3

section General

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
variable {W : Type*} [AddCommGroup W] [Module 𝕜 W]
variable (T : V →ₗ[𝕜] W)

/-- Well-defined linear restriction `S := T|_{(ker T)ᗮ} : (ker T)ᗮ →ₗ[𝕜] range T`. -/
def restrictToOrthogonalComplementOfNull :
    (LinearMap.ker T)ᗮ →ₗ[𝕜] LinearMap.range T where
  toFun x := ⟨T x.1, ⟨x.1, rfl⟩⟩
  map_add' x₁ x₂ := by
    ext
    simp [map_add]
  map_smul' c x := by
    ext
    simp [map_smul]

/-- Injectivity of `T|_{(ker T)ᗮ}` via `ker T ⊓ (ker T)ᗮ = ⊥`. -/
theorem restrictToOrthogonalComplementOfNull_injective :
    Function.Injective (restrictToOrthogonalComplementOfNull T) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have hTx : T x.1 = 0 := by
    have hval := congrArg Subtype.val hx
    simpa [restrictToOrthogonalComplementOfNull] using hval
  have hx_mem : x.1 ∈ LinearMap.ker T ⊓ (LinearMap.ker T)ᗮ :=
    ⟨hTx, x.2⟩
  rw [directSum_orthogonalComplement_inf (LinearMap.ker T), Submodule.mem_bot] at hx_mem
  ext
  exact hx_mem

/-- Surjectivity of `T|_{(ker T)ᗮ}` onto `range T` via `V = ker T ⊕ (ker T)ᗮ`. -/
theorem restrictToOrthogonalComplementOfNull_surjective :
    Function.Surjective (restrictToOrthogonalComplementOfNull T) := by
  rintro ⟨w, v, rfl⟩
  have hsup := directSum_orthogonalComplement_sup (LinearMap.ker T)
  have hv : v ∈ LinearMap.ker T ⊔ (LinearMap.ker T)ᗮ := by
    rw [hsup]
    trivial
  rcases Submodule.mem_sup.mp hv with ⟨u, hu, x, hx, hux⟩
  refine ⟨⟨x, hx⟩, ?_⟩
  ext
  have hTu : T u = 0 := hu
  calc
    T x = T (v - u) := by
      congr 1
      rw [← hux]
      abel
    _ = T v - T u := map_sub T v u
    _ = T v - 0 := by rw [hTu]
    _ = T v := sub_zero _

/-- Boundary case (`dim V = 0`): `T|_{(ker T)ᗮ}` is bijective. -/
theorem bijective_restriction_boundary_dim_zero
    (_h0 : Module.finrank 𝕜 V = 0) :
    Function.Bijective (restrictToOrthogonalComplementOfNull T) :=
  ⟨restrictToOrthogonalComplementOfNull_injective T,
   restrictToOrthogonalComplementOfNull_surjective T⟩

/-- Boundary case (`T = 0`): `T|_{(ker T)ᗮ}` is bijective. -/
theorem bijective_restriction_boundary_zero_map
    (_hT : T = 0) :
    Function.Bijective (restrictToOrthogonalComplementOfNull T) :=
  ⟨restrictToOrthogonalComplementOfNull_injective T,
   restrictToOrthogonalComplementOfNull_surjective T⟩

/-- Main theorem: `T|_{(ker T)ᗮ} : (ker T)ᗮ →ₗ[𝕜] range T` is bijective. -/
theorem restrictToOrthogonalComplementOfNull_bijective :
    Function.Bijective (restrictToOrthogonalComplementOfNull T) :=
  ⟨restrictToOrthogonalComplementOfNull_injective T,
   restrictToOrthogonalComplementOfNull_surjective T⟩

/-- Linear isomorphism `(ker T)ᗮ ≃ₗ[𝕜] range T` induced by `T|_{(ker T)ᗮ}`. -/
noncomputable def linearEquivToRangeOfOrthogonalComplementNull :
    (LinearMap.ker T)ᗮ ≃ₗ[𝕜] LinearMap.range T :=
  LinearEquiv.ofBijective
    (restrictToOrthogonalComplementOfNull T)
    (restrictToOrthogonalComplementOfNull_bijective T)

end General

section NonVacuityWitness

/-- Explicit non-vacuity witness on `EuclideanSpace 𝕜 (Fin 2)` with
`T(x₁, x₂) = (x₁ + x₂, 0)`. -/
theorem bijective_restriction_witness
    {𝕜 : Type*} [RCLike 𝕜] :
    let T : EuclideanSpace 𝕜 (Fin 2) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
      { toFun := fun x => WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then x 0 + x 1 else 0)
        map_add' := fun x y => by
          ext i
          fin_cases i <;> simp [add_assoc, add_comm, add_left_comm]
        map_smul' := fun c x => by
          ext i
          fin_cases i <;> simp [mul_add] }
    Function.Bijective (restrictToOrthogonalComplementOfNull T) := by
  intro T
  exact restrictToOrthogonalComplementOfNull_bijective T

end NonVacuityWitness

end QuantBible.LinearAnalysis1.Module6.Chapter3
