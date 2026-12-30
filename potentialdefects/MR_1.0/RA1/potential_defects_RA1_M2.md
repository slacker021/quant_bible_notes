# Potential Defects & Deferred Issues — Module 2 (`MR_1.0`)

## Chapter 1: Basic Properties of Real Numbers
- **Statement 1 (`Proof of Consequences of Addition Axioms.md`):**
  - Cosmetic: Preamble calls $(\mathbb{R}, +)$ an "additive Abelian group" before uniqueness is proved; consider "satisfying the addition axioms".
  - Cosmetic: No explicit non-vacuity witness named (e.g., $\mathbb{Q}$ or $\mathbb{Z}/2\mathbb{Z}$).
- **Statement 2 (`Proof of Consequences of Multiplication Axioms.md`):**
  - Cosmetic: Preamble states $a, b, x \in \mathbb{R}$ are "elements of the multiplicative group structure", though $0 \in \mathbb{R}$ is not in $(\mathbb{R} \setminus \{0\}, \cdot)$; consider "elements of the field $\mathbb{R}$".
  - Cosmetic: Prop 3 uniqueness step (8) uses commutativity ($a^{-1} \cdot b = b \cdot a^{-1}$) without explicitly citing it.
- **Statement 3 (`Proof of the Consequences of Connection Axioms.md`):**
  - Deferred: The distributive axiom in the chapter is stated only in right-handed form $(x+y)z = xz + yz$; left-distributivity is derived via commutativity.
- **Statement 4 (`Proof of Consequences of Order Axioms.md`):**
  - Cosmetic: Proof does not explicitly restate $x > y := y < x$ next to the definition of $<$.
  - Cosmetic: Uses "step N" for equation tags `(N)`.
- **Statement 5 (`Proof of Consequences of Order with Addition and Multiplication.md`):**
  - Cosmetic: In Prop 9, cite commutativity $z(y-x) = (y-x)z$ before invoking Prop 7; in Props 8–9, cite distributivity with $(-x)z = -(xz)$; replace "step 1"/"step 2" with "axiom (1)"/"axiom (2)".
- **Statement 6 (`Proof of Least Upper Bound Principle.md`):**
  - Deferred: The $\varepsilon$-characterisation of $\sup$ ($\forall s' < c, \exists x' \in X, s' < x'$) is used in later chapters; consider proving it once as a separate lemma with an explicit totality citation.
- **Statement 7 (`Proof of Greatest Lower Bound Principle.md`):**
  - Cosmetic: Cite the order-reversal fact ($a \le b \implies -b \le -a$) by its statement number; replace "step N" with "equation (N)".
- **Chapter 1 Editorial (`Chapter 1 - Basic Properties of Real Numbers.md`):**
  - Cosmetic: Equation `\tag{...}` numbering has gaps: `(4)`–`(5)` are skipped between `(3)` and `(6)`, and `(16)` is skipped between `(15)` and `(17)`.

## Chapter 2: The Most Important Classes of Real Numbers and Computational Aspects
- **Statement 1 (`Proof that Induction Works.md`):**
  - Cosmetic: Standardize `step k` -> `(k)`; in Chapter 2 line 61, "Applying the Principle of Mathematical Induction" -> "induction".
- **Statement 2 (`Proof of the Properties of Natural Numbers.md`):**
  - Cosmetic: Reference Proposition 1 / ordered-field axioms explicitly; `step 13/14` -> `(13)/(14)`.
- **Statement 3 (`Proof that Integer Operations Yield Integers.md`):**
  - Cosmetic: Clarify "connection axioms" and `x > y in N => x >= y + 1`; rename Proposition 1 heading to match closure under inversion.
- **Statement 4 (`Proof of When Integers are Abelian.md`):**
  - Cosmetic: `By step 1` -> `By Case 1`; note identity uniqueness `e * e = e => e = 1` in `R \ {0}`.
- **Statement 7 (`Proof that the Square Root of 2 is Irrational.md`):**
  - Cosmetic: Cite canonical reduced fraction form for `m/n`; `k in N` described as "an integer".
- **Statement 8 (`Proof of the Bounds in the Natural Numbers and Integers.md`):**
  - Cosmetic: Add explicit contrapositive in Prop 3 (`m < n + 1 => m <= n`); `step k` -> `(k)`.
- **Statement 9 (`Proof of the Principle of Archimedes.md`):**
  - Cosmetic: Add "Without loss of generality" before `k_1 < k_2`; `step k` -> `(k)`.
- **Statement 10 (`Proof of Archimedean Corollaries.md`):**
  - Cosmetic: `Step 3` / `step 5/6/4` -> `(3)` / `(5)/(6)/(4)`; align Prop 2 `x >= 0` with `|x|` if needed.
- **Statement 12 (`Proof of the Triangle Inequality.md`):**
  - Cosmetic: Tidy derivation of `(8)`; `step 1` -> `(1)`.
- **Statement 13 (`Proof of Error Propagation Methods.md`):**
  - Cosmetic: Add backlink for Reverse Triangle Inequality in Prop 3.
- **Statement 17 (`Proof of Dedekind's Cut Theorem and Complete Equivalence.md`):**
  - Cosmetic: `step n` -> `(n)`; note `2 > 0 => 1/2` exists in `F`.
- **Statement 18 (`Proof of Monotonicity and Ordering of Extrema.md`):**
  - Deferred: Proof's Proposition 3 includes an extra `X \cup Y = R` case not in Chapter 2 statement box; `Step N` -> `(N)`.
- **Statement 19 (`Proof of Algebraic Operations on Bounded Sets.md`):**
  - Cosmetic: `Step N` -> `(N)`; note `A = {0}` in `M_A = 0` case.
- **Statement 22 (`Proof of Non-Archimedean Ordering Fields.md`):**
  - Cosmetic: `step 2` -> `(2)`; quantify polynomial degrees `m, n in N_0` in `(1)`.
- **Statement 23 (`Proof of Von-Neumann Ordinal Embeddings.md`):**
  - Deferred: Filename/heading mentions "Embeddings" though no embedding is stated; `step k` -> `(k)`.
- **Statement 25 (`Proof of Properties of Order-Preserving Homomorphisms.md`):**
  - Deferred: Statement 25 sits at the end of Chapter 2 (after RSA callout) without lead-in prose; logically belongs before `Theorem: Isomorphism and Categoricity of R`.
- **Chapter 2 Editorial (`Chapter 2 - The Most Important Classes of Real Numbers and Computational Aspects of Operations with Real Numbers.md`):**
  - Cosmetic: Equation `\tag{9}` is skipped between `\tag{8}` and `\tag{10}`.
  - Cosmetic: Heading `# Application of the Positional Computation Systems` could be tightened to `# Positional Computation Systems`.

## Chapter 3: Basic Lemmas Connected with the Completeness of the Real Numbers
- **Statement 1 (`Proof of the Cauchy-Cantor Principle.md`):**
  - Cosmetic: Line 10 phrasing `I_k \subseteq I_m \cap I_n cannot be empty`; line 18 backlink includes `Chapter 1 -` prefix; Chapter 3 uses `\supset` vs `\supseteq`.
- **Statement 2 (`Proof of the Borel-Lebesgue Principle.md`):**
  - Cosmetic: Bernoulli invoked for `n - 1` (at `n = 1`, `2^0 = 1 >= 1` directly); optional deterministic left-half tie-breaking rule.
- **Statement 4 (`Proof of the Intersection of Nested Closed Intervals.md`):**
  - Cosmetic: Chapter 3 defines nested *sequence* before Statement 4 rather than general *system* (Proof 4 supplies it); `I` vs `\mathcal{I}` notation; `Chapter 1 -` prefix in backlink.
- **Chapter 3 Editorial (`Chapter 3 - Basic Lemmas Connected with the Completeness of the Real Numbers.md`):**
  - Cosmetic: Proof link formatting is inconsistent (`|proof` alias on line 38 vs bare links on lines 65, 92, 108, 121).
  - Cosmetic: `\textit{$\varepsilon$-neighborhood}` (line 78) vs `\text{deleted }\varepsilon\text{-neighborhood}` (line 81).

## Chapter 4: The Cardinality of the Continuum
- **Statement 1 (`Proof of the Subsets of Countable Sets.md`):**
  - Cosmetic: `by mathematical induction` -> `by induction`; unused `n_k >= k` bound; in `Chapter 4` line 19, fix `,that is,` -> `, that is,`.
- **Statement 5 (`Proof of the Uncountability of the Irrational Numbers.md`):**
  - Cosmetic: Step (2) should note $\mathbb{R} = \mathbb{Q} \cup (\mathbb{R} \setminus \mathbb{Q})$ is *at most countable* (and hence countable since $\mathbb{Q}$ is infinite).
- **Statement 6 (`Proof of the Countability of the Algebraic Numbers.md`):**
  - Deferred: Root-bound fact ("polynomial of degree $n \ge 1$ over a field possesses at most $n$ distinct roots") is used as background without an internal proof in Modules 1–2.
- **Chapter 4 Editorial (`Chapter 4 - The Cardinality of the Continuum.md`):**
  - Cosmetic: Callout spacing (`>[!example]-` vs `> [!danger]+`).
  - Cosmetic: Sequence-space exponent `{0, 1}^{\mathbb{N}}` vs `{H, T}^\infty`.
  - Cosmetic: Line 27 trailing space inside `\text{...at most }`.
