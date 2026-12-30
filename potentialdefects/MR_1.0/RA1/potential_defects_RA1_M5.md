# Potential Defects & Deferred Notes — Real Analysis 1, Module 5 (`MR_1.0`)

## Chapter 1 - Differentiable Functions
- **Statement 1 (`Uniqueness of the Differential and Derivative`):** Minor scope mismatch — chapter states only uniqueness of $df(x_0)$, while the proof file appends an inline addendum defining $f'(x_0)$ and proving its uniqueness. Minor polish: step (10) omits explicit domain restriction $h \in (E - x_0) \setminus \{0\}$; line 75 writes "as $h \to 0$" without repeating "$x_0 + h \in E$".
- **Statement 4 (`Two-Sided Derivative Equivalence`):** Minor domain tidiness in proof file: `Q` is defined on $(x_0 - r, x_0 + r) \setminus \{x_0\}$ (line 14), whereas step (14) writes $\exists \delta > 0, \forall x \in E$. Valid because $\delta = \min(\delta_1, \delta_2) \in (0, r)$, but writing $\delta \in (0, r)$ would be cleaner.
- **Statement 6 (`Modulated Sine Functions`):** Minor stylistic notes: proof line 41 writes "$n \in \mathbb{N}$" for $\{a_n\}_{n=1}^\infty$; lines 23 & 87 apply Squeeze Theorem to $|A| \le B$ without explicitly writing $0 \le |A| \le B$; proof headings use `# Proposition 1` / `# Proposition 2` for parts 1 and 2 of one Proposition.
- **Statement 7 (`Tangent Line Best Linear Approximation`):** Minor stylistic note: proof lines 99–107 re-verify uniqueness already established in lines 27–76 (harmless).
- **Statement 8 (`Coordinate Invariance of Tangency`):** Minor polish: line 11 calls $Q(h) := \vec{r}(t_0+h)$ a "distinct neighboring point" for any $h \neq 0$, whereas $Q(h) \neq P$ is only guaranteed for $|h|$ sufficiently small unless $\vec{r}$ is injective. Step (19) could briefly cite step (3).
- **Statement 9 (`Master Catalog of Elementary Derivatives`):** Minor wording on line 455 ("six trigonometric identities" vs. "six trigonometric functions") and heading typo ("Derivates"). Implicit $0^0 = 1$ convention at $n=1, x=0$ in Theorem 1.
- **Editorial (`Chapter 1 - Differentiable Functions.md`):**
  - L8: Capitalization after colon (`: The principle` -> `: the principle`).
  - L242: Minor word repetition (`the linear factor factorizes through`).
  - L442: Link display text reads `three fundamental trigonometric identities` (left untouched to match Ch. 2 terminology).
  - L469–L470 (inside theorem block): Item 8 ends with `\\` instead of `\\[2mm]`, and items 6–9 mix `\sin x` vs `\sec(x)` / `\cot(x)`.

## Chapter 2 - The Basic Rules of Differentiation
- **Statement 4 (`Parity Alternation`):** Forward dependency of Part 3 on the Mean Value Theorem (proved in Ch. 3); marked explicitly in statement and proof.
- **Statement 6 (`Higher-Order Smoothness of Carathéodory Factor`):** Statement uses $C^{n-1}$ and $f^{(n)}$ before higher-order derivatives are developed later in the module.
- **Statement 7 (`Chain Rule`):** Minor wikilink typo in proof lines 6 and 78 (`Proof of The Carathéodory Differentiability Criterion` vs. Ch. 1 ASCII filename `Proof of the Caratheodory Differentiability Criterion`).
- **Statement 9 (`Hyperbolic Derivatives`):** Minor expository notes: $\cosh, \operatorname{sech}, \operatorname{csch}$ appear prior to inline definitions; Prop 3 cites $\cosh \ge 1$ from $e^x > 0$ (positivity alone suffices); header leaves $x \in \mathbb{R}$ implicit.
- **Statement 10 (`Inverse Circular Derivatives`):** Minor notes: Props 1–4 implicitly use inverse continuity / strict monotonicity and nonzero denominator; eq. (2) lists unused $\sec', \csc'$.
- **Statement 11 (`Inverse Hyperbolic Derivatives`):** Minor IFT precondition notes in Props 1–4 (nonzero denominator, restricting $\coth$ to $(-\infty,0)$ and $(0,\infty)$, inverse continuity).
- **Statement 12 (`Implicit Derivative Proposition`):** Minor notation drift: proof mixes $x'(t_0)$ and $x'_t(t_0)$.
- **Statement 13 (`Conservation of Mechanical Energy`):** Forward dependency of $dE/dt \equiv 0 \implies E = \text{const}$ on MVT / Constancy Criterion (Ch. 3); marked explicitly. Unused symbol $\vec{r}_{ij}$ on line 54; componentwise dot-product rule implicit.
- **Statement 14 (`General Leibniz Rule`):** Minor ordering/quantifier polish in induction step (lines 34–48) and theorem statement (explicit $n \ge 1$ and $\forall x \in E$).
- **Statement 15 (`Inversion Duality Formula`):** Minor convention note: induction starts at $n=1$ ($n=0$ holds trivially).
- **Statement 16 (`Polynomial Reconstruction`):** Minor notes: implicit $n \in \mathbb{N}\cup\{0\}$ in statement, $0^0=1$ convention, shifted-basis uniqueness stated without proof (only existence used).
- **Statement 17 (`Differentiability Without Derivative Continuity`):** Minor note: step (10) redundant; $n \in \mathbb{N}$ alongside $n=1$ sequence indexing.
- **Statement 18 (`Cauchy Flatness Theorem`):** Minor notes: $|g(x)|\to 0 \implies g(x)\to 0$ implicit in step 10; $\mathbb{N}_0$ vs. $\mathbb{N}$ mix.
- **Editorial (`Chapter 2 - The Basic Rules of Differentiation.md`):**
  - Lines 602–603 (Easy-TikZ): `tan1` and `tan2` plot the same slope-`1` line at `(1.0, 1.0)` rather than distinct reciprocal-slope tangents at `(x_0, y_0)` and `(y_0, x_0)`.
  - Line 562 (theorem block): `\textbf{The Cauchy Flatness Theorem: }` has a trailing colon/space instead of `\textbf{Theorem: ...}`.
  - Line 663 (example callout title): labels special relativity example as `(Classical Mechanics)`.
  - Line 129 (theorem block): references `(using MVT, proved in Ch. 3)` inline.
  - Line 688: prose references `Proposition on the Derivatives of the Inverse Hyperbolic Functions` without a backlink.

## Chapter 3 - The Basic Theorems of Differential Calculus
- **Statements 2, 5, 8, 9, 11, 12, 13:** Minor note: non-degeneracy hypothesis ($a < b$ or $x \neq x_0$) and $n \in \mathbb{N}_0$ are explicit in proofs and left implicit in chapter statement boxes.
- **Statement 7 (`Characterization of Constant Functions`):** Minor notes: statement says "connected interval" vs. proof "non-degenerate"; proof L6 has `*-*--`; chapter warning L251 wording on signum function.
- **Statement 10 (`Landau–Kolmogorov`):** Forward reference to Taylor's formula with Lagrange remainder (later in Ch. 3). Prop 3 intermediate norm finiteness ($M_1, \dots, M_{p-1} < \infty$ from $M_0, M_p < \infty$) should be expanded with a dedicated lemma in a future patch. Note: fix line containing "Wait—discrete convexity reverses the inequality!" during edit pass.
- **Statement 14 (`Asymptotic Limit of Taylor Intermediate Fraction`):** Note equation tags jump from `(12)` to `(15)` after collapsing premature limit steps.
- **Statement 16 (`Uniqueness of Asymptotic Polynomials`):** Minor sign/wording slip on proof L19 ("Subtracting step 2 from step 1" vs. step 2 minus step 1); notation drift $P_n$ vs. $P$.
- **Statement 18 (`Finite Difference Mean Value Representation`):** Minor note: combinatorial identity (17) is cited without proof (follows from Prop 1 on $x^k$).
- **Editorial (`Chapter 3 - The Basic Theorems of Differential Calculus.md`):**
  - Lines 745–746 (Easy-TikZ): Maclaurin plot labels read `P_2(x)` and `P_3(x)` for degree-3 (`p3(x)`) and degree-5 (`p5(x)`) polynomials.
  - Line 63: Strict local max check at $x=-1$ writes `f(x) = x^2 \le (-1)^2 = 1` on `[-1, 0)`; strictly `<` holds for `x \in (-1, 0)`.
  - Line 860: Minor wording tension ("occurs precisely at the midpoint conversion $X^* \approx 0.5$").
  - Line 499: Lead-in references order $k$ while following proposition uses $n$.

## Chapter 4 - The Study of Functions Using Methods of Differential Calculus
- **Statements 1–6, 9–11, 13–14:** Minor non-blocking polish items: S1 `h ≠ 0` local domain in Prop 3 converse; S2 title says "Isolated" while hypothesis is $\operatorname{int}(Z) = \emptyset$; S3 explicit $\delta > 0$ and wording "value" vs. "point"; S5 explicit case headers $\alpha > 1$ / $\alpha < 0$; S9 step-ref slip (step 1 vs. step 2); S10 misplaced `$` delimiter on L33 (`$x \in $(a, b).`); S14 heading mismatch (`# Theorem 1/2` vs. "Step 1").
- **Statement 17 (`Legendre-Fenchel Duality`):** Minor note: proof Prop 4 still narrows $I$ to open $(a, b)$.
- **Statement 18 (`Differential Curvature`):** Forward reference to integral arc-length formula / FTC. Osculating circle geometric definition left informal.
- **Lean 4 parity note (`CauchyLHopitalRule.lean`):** Formalizes Case 1 (`0/0` finite right endpoint); Case 2 (`*/∞`) and infinite endpoints may be added in a future Lean parity patch.
- **Editorial (`Chapter 4 - The Study of Functions Using Methods of Differential Calculus.md`):**
  - Line 415 (Easy-TikZ): British spelling `Inflexional Tangent` vs. `inflection` elsewhere.
  - Line 108: Slightly emphatic phrase `indisputable and strict global minimum`.
  - Line 399: Slightly dramatic adverb `oscillates uncontrollably`.
  - Line 770: Odd phrasing `the Hill equation without logarithms` (likely refers to the $n=2$ Hill equation).
  - Lines 711, 764-765, 818, 926-927: Minor parenthetical terminology quirk (`convex (downward)` / `concave (convex upward)`).

## Chapter 5 - Complex Numbers and Elementary Functions
- **Statement 3 (`Absolute Convergence & Cauchy Product`):** Minor note: line 36 writes `= e^{|z|}` alongside `< ∞` (unused); triangle inequality implicit on line 114; $z_1, z_2$ vs. $z, w$.
- **Statement 6 (`Abel's Lemma`):** Minor note: implicit WLOG $z_0 = 0$ and $0^0 = 1$ at $n=0$; variable renaming $z_1$ vs. $z_0^*$; chapter prose mentions uniform convergence on smaller open disk.
- **Statement 9 (`Cauchy-Hadamard Derivative Invariance`):** Minor note: higher-order derivative invariance should be expanded via explicit induction on $m$ using the $m=1$ case.
- **Statement 10 (`Term-by-Term Differentiation`):** Minor note: unused steps 7–8 on lines 54–66 may be removed in a future polish pass.
- **Statement 11 (`Identity Theorem`):** Minor note: restored heading `# Global Propagation via Connectedness` may be re-added cleanly above the global propagation section if keeping both local and global statements.
- **Statement 12 (`Fundamental Theorem of Algebra`):** Minor note: symbol $R$ reused between disk radius and remainder $R(t)$.
- **Editorial (`Chapter 5 - Complex Numbers and Elementary Functions.md`):**
  - Line 419: Minor phrasing `allows one to choose`.
  - Lines 208, 409: Slightly elevated prose (`elevates trigonometry`, `crowning achievement`).

## Chapter 6 - Primitives
- **Statement 1 (`Primitive Well-Definedness`):** Minor notes: `open, closed, or semi-infinite` omits bounded half-open intervals; Definition box omits one-sided endpoint derivatives (clarified in proof L12); eqs. (8)–(9) apply $d/dx$ and $d$ to the set $\int f(x)\,dx$ (clarified in L78); `differential forms` vs. differentials.
- **Statement 2 (`Uniqueness of Primitives`):** Minor notes: chapter L32 prose says $\dim(\ker D)$ equals cardinality of connected components (exact for finite $|\mathcal{A}|$, differs for $|\mathcal{A}|=\aleph_0$ where $\dim_{\mathbb{R}}(\mathbb{R}^{\aleph_0}) = 2^{\aleph_0}$); proof L82 omits 1-line check that piecewise constant $H$ has $H' \equiv 0$ on open components.
- **Statement 3 (`Invariance under Diffeomorphisms`):** Minor notes: `differential form pullback` is informal jargon in RA1; proof L20 global assumption of $F$ can be moved inside Prop 1 for cleaner scoping.
- **Statement 4 (`Darboux Obstruction`):** Minor notes: chapter L94 adjacent prose slips $F$ for $F'$; proof L32 applies Prop 1 without writing $[\min(a,b),\max(a,b)]$; proof L41 unused WLOG; proof L70 endpoint one-sided convention.
- **Statement 5 (`Linearity & Method of Decomposition`):** Minor note: chapter L136 lead-in writes $D: C^1(I) \to C^0(I)$ (narrower than the chapter's non-$C^1$ example $x^2\sin(1/x)$).
- **Statement 6 (`Change of Variables`):** Minor notes: theorem box leaves $I$ non-degenerate / open $J$ / $f: I \to \mathbb{R}$ implicit in Part 2; chapter L167 prose emphasizes homeomorphism where differentiability of $\varphi^{-1}$ and cancellation of $\varphi'(\psi(x))$ require $\varphi' \neq 0$.
- **Statement 7 (`Integration by Parts`):** Minor notes: $u, v \in C^1(I)$ is slightly stronger than needed (only differentiability is used); Prop 2 heuristic step applies $\int$ to differential 1-forms; proof L58 cites step 1 instead of steps 1 and 4.
- **Statement 8 (`Recursive Invariant for Quadratic Denominators`):** Minor notes: statement L192 writes $n \in \mathbb{N}$ without explicitly excluding $0$ (recurrence uses $n \ge 1$); proof L76–88 subtracts cosets $I_n$ modulo constants.
- **Statement 9 (`Partial Fraction Decomposition`):** Minor notes: proof L91 elides PID/UFD coprimality step; proof L129 typo `successsively`; proof L152/L184 uses $P_0(x)$ without defining it locally; proof L170 unused subspace $W$ and L182 $\mathcal{B} \subseteq V$ implicit.
- **Statement 10 (`Ostrowsky's Rational Integral Criterion`):** Minor notes: attribution/spelling `Ostrowsky` conflates **Ostrogradsky** (1845, rational integral decomposition) and **Ostrowski** (1946, Liouville-type theorem); statement L259–260 says `algebraic closure \mathbb{C}[x]` (should be $\mathbb{C}$) and omits $\gcd(P,Q)=1$; proof L37/L59 complex $\ln$ without branch cut.
- **Statement 11 (`Weierstrass Universal Substitution`):** Minor note: proof L70 differentiates step (9) ($k=0$ branch) rather than $x = 2\arctan(t) + 2k\pi$ (same derivative).
- **Statement 12 (`Three Euler Substitutions`):** Minor notes: proof L43/L95/L143 could state denominator non-vanishing from $\Delta \neq 0$ and $\Phi'(t) \neq 0$; Prop 2 at $x=0$ applies to the $+$ branch only; proof L166 writes $c < 0$ instead of $c \le 0$.
- **Statement 13 (`Chebyshev's Differential Binomial Theorem`):** Minor note: proof substitutions $x = z^{1/q}$ and $(t^v)^{u/v}=t^u$ implicitly assume $x > 0$ (hence $z, t > 0$) for even-denominator exponents; necessity (Proposition 4) is now explicitly scoped as a cited theorem of Chebyshev (1853) via Liouville's theorem.
- **Editorial (`Chapter 6 - Primitives.md`):**
  - Easy-TikZ L57 (`Foliation of Primitive Curves`): `write "$F(x) + C_2$" at (1.55, 4.7)` has $y = 4.7$ above the plot upper bound `y from -2.5 to 4.5` (may clip).
  - Theorem box L258 & backlink L266 (`Ostrowsky's Rational Integral Criterion`): conventional spelling is `Ostrowski`.
  - Proposition box L141 (`Linearity of the Indefinite Integral`): note that `(\alpha, \beta) \neq (0, 0)` is only required for literal Minkowski set equality (modulo constants, $\alpha=\beta=0$ still holds).
  - Easy-TikZ L123 (`Oscillatory Primitive`): uses regularized proxy `sin(1.0 / (abs(x) + 0.04))` rather than exact `sin(1/x)`.
