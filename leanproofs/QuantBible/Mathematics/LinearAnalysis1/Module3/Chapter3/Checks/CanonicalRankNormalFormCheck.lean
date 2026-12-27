import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.CanonicalRankNormalForm

/-!
# Audit File for: CanonicalRankNormalForm
# Markdown Proof: [[Proof of Canonical Rank-Normal Form and Nonzero-Entry Lower Bound]]
# Purpose: Lightweight poison-pill smoke test for `rank_le_card_nonzero_entries` and
  `exists_bases_canonical_rank_normal_form`.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter3.Checks

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    {W : Type*} [AddCommGroup W] [Module 𝔽 W] [FiniteDimensional 𝔽 W]
    {n m : ℕ}
    (bV : Module.Basis (Fin n) 𝔽 V)
    (bW : Module.Basis (Fin m) 𝔽 W)
    (T : V →ₗ[𝔽] W) : True := by
  have _ := (bV, bW, T)
  fail_if_success
    (have _ :
        (Finset.univ.filter fun p : Fin m × Fin n =>
          LinearMap.toMatrix bV bW T p.1 p.2 ≠ 0).card <
          Module.finrank 𝔽 (LinearMap.range T) := by aesop)
  fail_if_success
    (have _ :
        ¬ ∃ (bV' : Module.Basis (Fin (Module.finrank 𝔽 V)) 𝔽 V)
            (bW' : Module.Basis (Fin (Module.finrank 𝔽 W)) 𝔽 W),
          ∀ (j : Fin (Module.finrank 𝔽 W)) (k : Fin (Module.finrank 𝔽 V)),
            LinearMap.toMatrix bV' bW' T j k =
              if j.val = k.val ∧ k.val < Module.finrank 𝔽 (LinearMap.range T) then 1 else 0 := by
      aesop)
  trivial

end QuantBible.LinearAnalysis1.Module3.Chapter3.Checks
