# Potential Defects & Deferred Polish — Real Analysis 1, Module 6 (`MR_1.0`)

## Chapter 1 — Definition of the Integral and Description of the Set of Integrable Functions

### Confirmed Defects Patched Inline
- `Proof of Darboux's Theorem on Limits of Upper and Lower Sums.md` (Part 2): Added explicit `p = 1` guard and fresh `delta' := eps / (4(p - 1)M)` using Part 2's own `p` and re-declared `J_1, J_2, Delta_{i,r}^*` (`ch1-aud-4`).
- `Proof of the Integrability of Monotone Functions.md` (line 12): Replaced forward reference to Chapter 2 linearity with direct oscillation identity `omega(-f; Delta_i) = omega(f; Delta_i)` via the Oscillation Criterion (`ch1-aud-7`).
- `Chapter 1` (lines 422–427, eq. 22 prose): Qualified endpoint extrema `m_i = f(x_{i-1}), M_i = f(x_i)` as applying to non-decreasing functions and noted the non-increasing case (`ch1-aud-7`).

### Deferred Non-Blocking Items
- **Chapter 1 Corollary 3 (lines 438–439):** Parenthetical justification `(by choosing phi(u) = 1/u)` is imprecise when `f` changes sign while `|f(x)| >= c > 0`; Corollary 3 remains true by extending `phi(u) = 1/u` continuously across `(-c, c)` (e.g., `u / c^2` for `|u| < c`) (`ch1-aud-9`).
- **Chapter 1 theorem boxes:** Several theorem boxes omit explicit non-degeneracy `a < b` (inherited from the chapter's partition definition).
- **`Proof of Darboux's Theorem on Limits of Upper and Lower Sums.md`:** Heading typo `# Part l` -> `# Part 1`; local `M := sup |f|` vs. chapter eq. 14 `M := sup f` (`ch1-aud-4`).
- **`Proof of the Necessity of Boundedness for Riemann Integrability.md`:** Minor wording around `n = 1` empty sum, Archimedean property citation, local `M_i` notation, and compacting steps 8–11 (`ch1-aud-1`).
- **`Proof of the Darboux Sum Monotonicity Under Refinement.md`:** Minor explicitness on boundedness/non-emptiness of subintervals, `x^* in P'`, distinctness of `y_j`, and collapsing steps 11–12 (`ch1-aud-2`).
- **`Proof of the Arbitrary Partition Darboux Inequality.md`:** Line 21 calls the lemma "this theorem" and omits "weakly"; `m = 1` ellipsis note (`ch1-aud-3`).
- **`Proof of the Riemann Integrability Criterion via Oscillation.md`:** Minor explicitness on non-emptiness of `{P : lambda(P) < delta}` and introducing `eps > 0` before step 13 (`ch1-aud-5`).
- **`Proof of the Integrability of Continuous Functions on Compact Intervals.md`:** Uniform partition witness in step 6, index ordering note, unused `M := sup |f|`, and theorem-name backlinks (`ch1-aud-6`).
- **`Proof of the Integrability of Functions with Finitely Many Discontinuities.md`:** Explicitly handle `E = empty` (`m = 0`) and degenerate singleton boundary components when `eps` is large; `p >= 2` note on step 4; `E`/`D` notation drift (`ch1-aud-8`).
- **`Proof of the Continuous Composition Integrability Theorem.md`:** Unused `eps'` in step 4; restate boundedness of `f` in step 6; EVT/Cantor backlinks (`ch1-aud-9`).
- **`Proof of Lebesgue's Criterion for Riemann Integrability.md`:** Step 13 `\subset` -> `\subseteq`; minor backlink/notation notes (`omega_f(x)` vs `omega_f(delta)`); first-person `we have` at lines 69, 78, 106; `\textbf{Q.E.D}` missing trailing period (`ch1-aud-10`).
- **Chapter 1 editorial pass (`ch1-ed`):** Fixed domain typo in Thomae's function (line 588: `[a, b]` -> `[0, 1]`). Deferred: line ~615 exclamation mark in `Dirichlet function D(x) of step 23!`; aerodynamic wing example steps 76 & 82 (`delta < eps/132` assumes `eps <= 132`, and `132*(eps/132) = eps/2` should use `delta < eps/264`).

## Chapter 2 — Linearity, Additivity, and Monotonicity of the Integral

### Confirmed Defects Patched Inline
- `Proof of the Linearity of the Riemann Integral.md` (step 12): Changed `<` to `\le` to fix the `alpha = beta = 0` boundary case (`0 < 0` -> `0 <= 0`) (`ch2-aud-1`).

### Confirmed Defects Logged for Patching
- `Proof of Interval Additivity of the Definite Integral.md` (`ch2-aud-3`): Add `f` bounded hypothesis in Part 1; invoke Necessity of Boundedness (Ch. 1) in Part 2; justify `inf_{P in P_c} S(f; P) <= inf_{P in P} S(f; P)` via refinement monotonicity in Part 3.
- `Proof of Monotonicity and the Absolute Value Integral Inequality.md` & Ch. 2 (`ch2-aud-5`): Restrict Theorem 2 to `a < b` (since at `a = b`, `int_0^0 1 dx = 0 !> 0`), verify `v - u > 0` and handle `u = a` / `v = b` in Step 9; add `a = b` base cases to Theorems 3–5.
- `Proof of the Cauchy-Bunyakovsky-Schwarz Inequality for Integrals.md` (`ch2-aud-6`): Handle `a = b` in Part 2 before `Assume a < b`; state `f^2, fg, g^2 in R[a, b]` before Part 1 step 4.
- `Proof of the Generalized First Mean-Value Theorem for Integrals.md` (`ch2-aud-8`): Cite Necessity of Boundedness before step 1; handle `mu in {m, M}` before IVT; fix line 188 reference mismatch; align `# Theorem 1` / `# Theorem 2` headings to Case 1 / Case 2.
- `Proof of the Second Mean-Value Theorem for Integrals.md` (`ch2-aud-9`): Add self-contained Darboux/Riemann-sum reflection lemma for `t -> h(a + b - t)` before step 34 (replacing anachronistic appeal to Ch. 3's Change of Variable formula).

### Deferred Non-Blocking Items
- **Chapter 2 prose:** Line 17/21 typo `it must established` -> `it must be established`; line 637 terminates abruptly after `### Breakdown of Weighted Mean-Value Theorems Under Sign Change`; line 507 writes `for any mu` instead of `for any mu in [m, M]`; line 94 remark title mentions "Non-Commutative Product Integral" though multiplication is commutative (`ch2-aud-1`, `ch2-aud-2`, `ch2-aud-4`, `ch2-aud-8`).
- **Minor proof hygiene:** `Generalized Orientation Additivity` step 3 equivalence needs both steps 1 and 2; `First MVT` implicit boundedness/IVT endpoint notes; `Product Integrability` line 20 naming `(1, 1)` and `(1, -1)` (`ch2-aud-2`, `ch2-aud-4`, `ch2-aud-7`).

## Chapter 3 — The Integral and the Derivative

### Confirmed Defects Logged for Patching
- `Proof of Lipschitz Continuity and Differentiability of the Variable Upper Limit Integral.md` (`ch3-aud-1`): Add `x_1 < x_2` / `x_1 > x_2` guards in Thm 1 Cases 2 & 3; bound `h` by `b - a` in Thm 2 boundary Cases 1 & 2 (`min{delta, b - a}`); establish subinterval integrability `f|_{[u,v]} in R[u,v]` in opening premises.
- `Proof of Integration by Parts for Definite Integrals.md` (`ch3-aud-3`): Fix line 15 citation (`Module 5` / "topological spaces" -> `Module 4` / subsets of `R`, `Proof of Preservation of Continuity under Algebraic Field Operations`); fix steps 2–3 type notation `(u*v')(x) in C[a,b]` -> `u*v' in C[a,b]`; briefly note differentiability => continuity at step 1 and line 68.
- `Proof of the Change of Variable Formula for Definite Integrals.md` (`ch3-aud-4`): Handle constant `phi` (`0 = 0`) and take non-degenerate `J = [p, q]`; justify basepoint shift `F(u) = int_p^u f - int_p^a f` in Part 1; fix Part 4 causal explanation when `b < a < d` (replace `b` with `max{a, b}` in step 27); note Ch. 3 step 35 forward-references Change of Variable.
- `Proof of the Structural and Analytic Properties of the Natural Logarithm.md` (`ch3-aud-6`): Fix Thm 1 step 4 domain `[c, d]` and step 7 generic "Power Rule" (cite quotient rule / integer power rule to avoid circularity with real power rule); handle `y = 1` and orientation reversal in Thm 2; quantify `r = p/q` in Thm 3 Case 3 and fix `Case 3A`/`3B`/`Part 5` labels; move Case 4 after Thm 5; cite continuity of `exp` in Thm 5 and justify bijectivity of `exp(x ln a)`.

### Deferred Non-Blocking Items
- `Newton-Leibniz` (`ch3-aud-2`): Minor `a = b` note, Archimedean witness, step 10 `n >= 2`, line 93 step 8 -> step 6, backlink to `Lagrange's Finite-Increment Theorem`.
- `Taylor's Formula` (`ch3-aud-5`): Implicit orientation reversal notes for `x < x_0`, line 299 "closed interval connecting `x_0` and `x`", Ch. 3 eq. (71) open vs. closed `theta` interval.

## Chapter 4 — Improper Integrals

### Confirmed Defects Logged for Patching
- `Proof of Domain Additivity for Improper Integrals.md` (`ch4-aud-2`): Restrict `B in (c, inf)` in Step 1; fix Step 4 (justify steps 15–16 directly via interval additivity, prove both tails converge independently, solve step 18 for `int_{c_2}^inf` before adding to step 17, cover `c_1 >= c_2`).
- `Proof of Change of Variable (Substitution) for Improper Integrals.md` (`ch4-aud-4`): Handle `Y = alpha` and justify `lim phi^{-1}(X) = beta` in Step 2; invoke Module 3 Ch. 2 `Limit of a Composite Function over Filter Bases` (extended-real) in Step 3–4; cover all 4 finiteness cases of `(b, beta)`.
- `Proof of the Cauchy Criterion for Convergence of Improper Integrals.md` (`ch4-aud-6`): Step 1 cite `Generalized Orientation Additivity Formula`; Step 4 prove Heine at `+inf` or use Module 3 filter-base Cauchy Criterion; Step 5 replace unjustified Change of Variable call (requires `f in C[a, b)`) with direct filter-base Cauchy Criterion at `0^+`; Ch. 4 eq. (15) tighten `delta_0 in (0, b - a)`.
- `Proof of the Monotonicity Criterion for Non-Negative Improper Integrals.md` (`ch4-aud-7`): Proof L200 & Ch. 4 L252 "positive" -> "non-negative" (counterexample `f = 0`); Proof L72 "triangle inequality" -> "definition of absolute value"; handle `B_1 = a` and `f in R[B_1, B_2]` in Step 1.
- `Proof of the Direct and Limit Comparison Tests for Improper Integrals.md` (`ch4-aud-8`): Add `Suppose 0 < L < inf.` in Part 2 Step 1; replace `x_0 >= a` with `x_0 > a`; cite Monotonicity Criterion for divergence to `+inf` and contrapositive of Domain Additivity.
- `Proof of the Cauchy-Maclaurin Integral Test and Series Remainder Bounds.md` (`ch4-aud-9`): Part 3 step 42 establish uniform positive lower bound `d_n > c_2 = 1 - ln 2 > 0` before concluding `gamma in (0, 1]`; fix Part 2 step 26 antecedent (`f(k+1) <= int_k^{k+1} f`); restrict Part 3 step 4 to `n >= 2`; add missing `---` / `# Part 3` heading.
- `Proof of Dirichlet's Test for Improper Integrals.md` (`ch4-aud-11`): Step 4 invokes `C^1` IBP on `v = int_{B_1}^x f` which is invalid for non-continuous `f in R` (remove or restrict to `f in C[a, inf)`); Step 5 cover `B_1 = B_2` and `B_1 > B_2`.
- `Proof of Conditional Convergence of the Dirichlet Sinc Integral.md` (`ch4-aud-13`): Prove eq. (41) (Riemann-Lebesgue for `C^1`) inline in 3 lines via Ch. 3 IBP; restrict Part 2 eq. (18) and Part 3 eq. (31) away from `0`; cite MVT after eq. (40) for `h'_+(0) = -1/6`.

### Deferred Non-Blocking Items
- `Vector Space Linearity`, `Integration by Parts`, `Canonical p-Integrals`, `Absolute Convergence`, `Abel's Test`: All `PASS` with minor backlink/notation/degenerate-endpoint polish notes.
- **Chapter 4 prose:** L819 typo `f(E) dx` -> `f(E) dE`; L181 dangling colon before Domain Additivity box; L901 Pharmacokinetics split `int_1^inf (u-1)u^{-p} du` before checking `p > 2`; L~26 Limit Comparison Test applied to second-kind integral.
