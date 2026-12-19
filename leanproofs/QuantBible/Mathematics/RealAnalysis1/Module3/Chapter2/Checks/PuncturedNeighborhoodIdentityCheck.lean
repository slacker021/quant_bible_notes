import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.PuncturedNeighborhoodIdentity

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.Checks

open QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2

/-!
# Audit Checks for PuncturedNeighborhoodIdentity

Sensitivity counterexample showing that the punctured-neighborhood agreement hypothesis
cannot be dropped: $f(x) = 0$ and $g(x) = 1$ on $\mathbb{R}$ do not have the same limit at $0$.
-/

/-- Sensitivity counterexample: without local equality on a punctured neighborhood,
`pni_hasLimit` need not transfer between `f` and `g`. -/
lemma punctured_neighborhood_identity_sensitivity :
    ∃ (E : Set ℝ) (a L : ℝ) (f g : ℝ → ℝ),
      pni_hasLimit E a g L ∧ ¬ pni_hasLimit E a f L := by
  refine ⟨Set.univ, 0, 1, (fun _ => 0), (fun _ => 1), ?_, ?_⟩
  · intro ε hε
    exact ⟨1, one_pos, fun x _ _ => by simpa using hε⟩
  · intro hf
    obtain ⟨δ, hδ, hbound⟩ := hf (1 / 2 : ℝ) (by norm_num)
    have hx_pos : 0 < |(δ / 2 : ℝ) - 0| := by
      simp [abs_of_pos (half_pos hδ)]
      linarith
    have hx_lt : |(δ / 2 : ℝ) - 0| < δ := by
      simp [abs_of_pos (half_pos hδ)]
      linarith
    have hcontra := hbound (δ / 2) (Set.mem_univ _) ⟨hx_pos, hx_lt⟩
    norm_num at hcontra

/-- Smoke test: `punctured_neighborhood_identity` cannot be applied without proving
the punctured-neighborhood equality hypothesis. -/
example : True := by
  fail_if_success
    have _ : pni_hasLimit Set.univ 0 (fun _ : ℝ => (0 : ℝ)) 1 :=
      (punctured_neighborhood_identity (δ₀ := 1) one_pos (by simp)).mpr
        (fun ε hε => ⟨1, one_pos, fun _ _ _ => by simpa using hε⟩)
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.Checks
