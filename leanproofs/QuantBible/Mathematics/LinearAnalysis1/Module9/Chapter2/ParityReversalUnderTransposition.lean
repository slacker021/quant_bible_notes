module

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Equiv.Defs

/-!
# Parity Reversal Under Transposition of Two Permutation Entries

This file formalizes the proof that swapping two distinct entries of a permutation
$\sigma \in \operatorname{Perm}(\operatorname{Fin} m)$ reverses its sign:
$\operatorname{sign}(\sigma \cdot \operatorname{swap}(p, q)) = -\operatorname{sign}(\sigma)$.

## Reference
- `src/Mathematics/Linear Analysis 1/Module 9 - Multilinearity and Determinants/`
  `Proofs and Derivations/Chapter 2/`
  `Proof of Parity Reversal Under Transposition of Two Permutation Entries.md`
-/

set_option autoImplicit false
set_option linter.style.longLine true
set_option linter.unusedVariables true
set_option linter.missingDocs true

public section

namespace QuantBible.LinearAnalysis1.Module9.Chapter2

/--
If $\tau = \sigma \cdot \operatorname{swap}(p, q)$ is obtained from
$\sigma \in \operatorname{Perm}(\operatorname{Fin} m)$ by swapping the entries at two distinct
positions $p$ and $q$, then $\tau$ agrees with $\sigma$ away from $\{p, q\}$ and exchanges the
values at $p$ and $q$.
-/
theorem swap_entries_spec {m : ℕ} (σ : Equiv.Perm (Fin m)) (p q : Fin m) :
    let τ := σ * Equiv.swap p q
    τ p = σ q ∧ τ q = σ p ∧ ∀ r : Fin m, r ≠ p → r ≠ q → τ r = σ r := by
  intro τ
  refine ⟨?_, ?_, ?_⟩
  · simp [τ, Equiv.Perm.mul_apply]
  · simp [τ, Equiv.Perm.mul_apply]
  · intro r hrp hrq
    simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hrp hrq]

/--
**Parity Reversal Under Transposition of Two Permutation Entries.**

Let $m \ge 2$, $\sigma \in \operatorname{Perm}(\operatorname{Fin} m)$, and
$p, q \in \operatorname{Fin} m$ with $p < q$. If $\tau = \sigma \cdot \operatorname{swap}(p, q)$
is obtained from $\sigma$ by swapping the entries at positions $p$ and $q$, then
$$
\operatorname{sign}(\tau) = -\operatorname{sign}(\sigma).
$$
-/
theorem parity_reversal_under_transposition {m : ℕ} (hm : 2 ≤ m)
    (σ : Equiv.Perm (Fin m)) (p q : Fin m) (hpq : p < q) :
    let _ := hm
    Equiv.Perm.sign (σ * Equiv.swap p q) = -Equiv.Perm.sign σ := by
  have hne : p ≠ q := ne_of_lt hpq
  rw [map_mul, Equiv.Perm.sign_swap hne]
  simp

/--
Non-vacuity witness matching the text: for $m = 4$, $\sigma = (1, 3, 2, 4)$ (represented in
$0$-indexed `Fin 4` as `Equiv.swap 1 2`), swapping positions $p = 0$ and $q = 3$ (1-indexed $1$
and $4$) yields $\tau = (4, 3, 2, 1)$ with $\operatorname{sign}(\sigma) = -1$ and
$\operatorname{sign}(\tau) = 1 = -\operatorname{sign}(\sigma)$.
-/
theorem parity_reversal_witness :
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    let τ : Equiv.Perm (Fin 4) := σ * Equiv.swap 0 3
    (τ 0 = σ 3 ∧ τ 3 = σ 0 ∧ τ 1 = σ 1 ∧ τ 2 = σ 2) ∧
      Equiv.Perm.sign σ = -1 ∧
      Equiv.Perm.sign τ = 1 ∧
      Equiv.Perm.sign τ = -Equiv.Perm.sign σ := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> decide

end QuantBible.LinearAnalysis1.Module9.Chapter2
