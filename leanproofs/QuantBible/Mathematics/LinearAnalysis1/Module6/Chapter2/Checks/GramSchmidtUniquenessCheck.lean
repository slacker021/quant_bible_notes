import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.GramSchmidtUniqueness

/-!
# Audit Check for GramSchmidtUniqueness
-/

namespace QuantBible.LinearAnalysis1.Module6.Chapter2.Checks

open scoped InnerProductSpace

example {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {m : ℕ} (v : Fin m → V) (hv : LinearIndependent 𝕜 v) (k : Fin m) :
    ⟪v k, InnerProductSpace.gramSchmidtNormed 𝕜 v k⟫_𝕜 =
      (‖InnerProductSpace.gramSchmidt 𝕜 v k‖ : 𝕜) ∧
      0 < ‖InnerProductSpace.gramSchmidt 𝕜 v k‖ :=
  gram_schmidt_positivity v hv k

example {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {m : ℕ} (v : Fin m → V) :
    ¬ LinearIndependent 𝕜 v ↔ ∃ k : Fin m, InnerProductSpace.gramSchmidt 𝕜 v k = 0 :=
  gram_schmidt_linear_dependent_iff v

end QuantBible.LinearAnalysis1.Module6.Chapter2.Checks
