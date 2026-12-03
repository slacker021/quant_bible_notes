---
dg-publish: true
---
# $\mathbb{R}^m$ as a Real Vector Space and the Summation Convention
Differential calculus in several variables approximates nonlinear mappings locally by linear transformations between Euclidean spaces. Before formulating the multivariate differential, the algebraic, metric, and inner-product structures of $\mathbb{R}^m$ established across Linear Analysis and [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|Module 7, Chapter 1]] must be unified into a single analytical framework equipped with index notation and operator bounds.

### Coordinate Space Structure and Standard Basis (Backlink Summary)
Recall from [[Chapter 1 - Scalar Fields and Coordinate Spaces|Linear Analysis, Module 1]] and [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties|Linear Analysis, Module 1]] that endowing the $m$-fold Cartesian product $\mathbb{R}^m$ ([[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|Module 7, Chapter 1]]) with coordinatewise vector addition $(x_1 + x_2)^i := x_1^i + x_2^i$ and scalar multiplication $(\lambda x)^i := \lambda x^i$ ($i \in \{1, \dots, m\}$, $\lambda \in \mathbb{R}$) makes $\mathbb{R}^m$ a real vector space, with zero element $0 = (0, \dots, 0)$ and additive inverse $(-x)^i = -x^i$. By [[Chapter 2 - Bases|Linear Analysis, Module 2]] and [[Chapter 3 - Dimension|Linear Analysis, Module 2]], the *standard basis* of $\mathbb{R}^m$ consists of the $m$ vectors
$$
\begin{gather}
e_1 := (1, 0, \dots, 0), \qquad e_2 := (0, 1, 0, \dots, 0), \qquad \dots, \qquad e_m := (0, \dots, 0, 1), \tag{1}
\end{gather}
$$
which establishes $\dim \mathbb{R}^m = m$ and guarantees that every vector $x = (x^1, \dots, x^m) \in \mathbb{R}^m$ admits the unique linear expansion $x = x^1 e_1 + \dots + x^m e_m = \sum_{i=1}^m x^i e_i$.

>[!info]+ Remark: Superscript Coordinates and Point Subscripts
>In [[Chapter 1 - Scalar Fields and Coordinate Spaces|Linear Analysis, Module 1]], the coordinates of a vector in $\mathbb{R}^m$ are written with subscripts $(x_1, \dots, x_m)$. Throughout [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|Module 7, Chapter 1]] and Module 8, coordinates of a point or vector $x \in \mathbb{R}^m$ carry superscripts $x = (x^1, \dots, x^m)$, whereas distinct points, sequences of vectors, and basis vectors carry subscripts, as in $x_1, x_2, \dots \in \mathbb{R}^m$ and $e_1, \dots, e_m$. Placing coordinate indices upstairs and basis indices downstairs both prevents notational collisions with sequence indexing and prepares directly for index contraction.

### The Einstein Summation Convention
Linear expansions, matrix-vector products, and quadratic forms involve repeated sums over paired upper and lower indices. Suppressing explicit summation symbols when an index appears in matched upper and lower positions streamlines multivariate computations.

$$
\begin{align}
& \textbf{Definition: Einstein Summation Convention} \\[5mm]
& \quad \text{Let } m, n \in \mathbb{N} \text{ be fixed positive integers, and consider indexed algebraic expressions} \\[2mm]
& \quad \text{involving vector coordinates } (x^1, \dots, x^m) \in \mathbb{R}^m, \text{ indexed basis vectors } \{e_1, \dots, e_m\}, \\[2mm]
& \quad \text{or array entries } a^j_i \in \mathbb{R} \text{ } (i \in \{1, \dots, m\},\; j \in \{1, \dots, n\}). \text{ Under the \textit{Einstein summation convention}:} \\[3.5mm]
& \qquad \text{1. \textit{Contraction Rule:}} \quad \text{Whenever the same index letter appears exactly twice in a single} \\[2mm]
& \qquad \quad \text{product term—once as a subscript (lower index) and once as a superscript (upper index)—} \\[2mm]
& \qquad \quad \text{summation over the entire declared range of that index is implied without a } \Sigma \text{ symbol:} \\[3.5mm]
& \qquad \qquad x^i e_i := \sum_{i=1}^m x^i e_i, \qquad a^j_i h^i := \sum_{i=1}^m a^j_i h^i, \qquad g_{ij} x^i y^j := \sum_{i=1}^m \sum_{j=1}^m g_{ij} x^i y^j. \\[3.5mm]
& \qquad \text{2. \textit{Dummy and Free Indices:}} \quad \text{A paired upper-and-lower index is called a \textit{dummy (summation) index}} \\[2mm]
& \qquad \quad \text{and may be relabeled to any unused letter; an unpaired index is called a \textit{free index} and must} \\[2mm]
& \qquad \quad \text{appear identically in matching upper or lower position on every additive term of an equation.} \\[3.5mm]
& \qquad \text{3. \textit{Syntax Prohibitions and Suspension:}} \quad \text{No index letter may appear three or more times in} \\[2mm]
& \qquad \quad \text{a single product term, and two occurrences at the same vertical level (both upper or both lower)} \\[2mm]
& \qquad \quad \text{do not trigger implicit summation unless mediated by } \delta_{ij} \text{ or } g_{ij}. \text{ Whenever a single} \\[2mm]
& \qquad \quad \text{component or norm with matching upper/lower letters is evaluated without summing, summation} \\[2mm]
& \qquad \quad \text{must be explicitly suspended (or written with an explicit } \Sigma \text{ elsewhere).}
\end{align}
$$

>[!warning]+ Warning: Free Indices, Dummy Index Collisions, and Suppressed Sums
>Adhering to the index-level rules prevents syntactic ambiguity in multi-index expressions:
>1. **Triple-index collision:** Writing $a^i_j x^i y^i$ is syntactically invalid because the letter $i$ appears three times in one product term, leaving undefined which pair is contracted and whether any copy of $i$ remains free.
>2. **Same-level indices:** In an expression such as $x^i y^i$, both indices occupy the superscript position and therefore do not contract automatically; an inner product in Cartesian coordinates must be written either explicitly as $\sum_{i=1}^m x^i y^i$ or via the Kronecker delta as $\delta_{ij} x^i y^j$.
>3. **Suspended summation:** Statements evaluating a single basis element, such as $\|e_i\|_2 = 1$ or a single diagonal matrix entry $a^i_i$ (no sum), must suspend the convention explicitly (for example, by specifying "for each fixed $i \in \{1, \dots, m\}$" or "no sum over $i$").

>[!danger]+ Intuition: Contraction as Automated Linear Synthesis
>An upper coordinate index $x^i$ and a matching lower basis index $e_i$ act like complementary connectors: whenever they meet inside a product term, the summation over $i$ binds them into a single vector $x^i e_i$ without altering the rest of the expression. Meanwhile, free indices act as structural slots—for instance, in $y^j = a^j_i h^i$, the dummy index $i$ is summed away while the single upper free index $j$ records the $j$-th component of the output vector.

---
# Linear Transformations $L : \mathbb{R}^m \to \mathbb{R}^n$

### Linear Maps, Matrix Representations, and Operator Algebra (Backlink Summary)
By [[Chapter 1 - Vector Space of Linear Maps|Linear Analysis, Module 3]] (`Definition: Linear Map`, `Lemma: The Linear Map Lemma`, `Definition: Addition and Scalar Multiplication on \mathcal{L}(V, W)`, `Definition: Product (Composition) of Linear Maps`), a mapping $L : \mathbb{R}^m \to \mathbb{R}^n$ is *linear* ($L \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$) if $L(\lambda_1 x_1 + \lambda_2 x_2) = \lambda_1 L(x_1) + \lambda_2 L(x_2)$ for all $x_1, x_2 \in \mathbb{R}^m$ and $\lambda_1, \lambda_2 \in \mathbb{R}$. Under pointwise addition $(L_1 + L_2)(x) := L_1(x) + L_2(x)$ and scalar multiplication $(\lambda L)(x) := \lambda L(x)$, the collection $\mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$ is a real vector space.

By [[Chapter 3 - Matrices|Linear Analysis, Module 3]] (`Definition: Matrix of a Linear Map`, `Proposition: Linearity of Matrix Representation`, `Theorem: Matrix of a Product of Linear Maps`) and [[Chapter 4 - Invertibility and Isomorphisms|Linear Analysis, Module 3]] (`Theorem: Action of a Linear Map via Matrix Multiplication`, `Definition: Coordinate Matrix of a Vector`), fixing ordered bases $\{e_1, \dots, e_m\}$ of $\mathbb{R}^m$ and $\{\tilde{e}_1, \dots, \tilde{e}_n\}$ of $\mathbb{R}^n$ establishes a vector-space isomorphism $\mathcal{L}(\mathbb{R}^m, \mathbb{R}^n) \cong \mathbb{R}^{n, m}$ via $L \mapsto \mathcal{M}(L) = A \in \mathbb{R}^{n, m}$. Moreover, if $A \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$ and $B \in \mathcal{L}(\mathbb{R}^n, \mathbb{R}^k)$ have matrices $M_A \in \mathbb{R}^{n, m}$ and $M_B \in \mathbb{R}^{k, n}$ relative to compatible bases, then the composite linear map $C := B \circ A \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^k)$ is represented by the matrix product $M_C = M_B M_A \in \mathbb{R}^{k, m}$, whose entries satisfy the Einstein contraction $(M_C)^r_i = (M_B)^r_j (M_A)^j_i$ (summed over $j \in \{1, \dots, n\}$).

### Coordinatewise Characterization in Arbitrary Bases
Expressing a linear map $L : \mathbb{R}^m \to \mathbb{R}^n$ in arbitrary bases reduces vector-valued linearity to $n$ scalar linear functionals and identifies $L$ uniquely with an $n$-by-$m$ array of scalars.

$$
\begin{align}
& \textbf{Proposition: Coordinatewise Characterization of Linearity in Arbitrary Bases} \\[5mm]
& \quad \text{Let } m, n \in \mathbb{N}, \text{ let } \{e_1, \dots, e_m\} \text{ be an ordered basis of } \mathbb{R}^m, \text{ and let } \{\tilde{e}_1, \dots, \tilde{e}_n\} \\[2mm]
& \quad \text{be an ordered basis of } \mathbb{R}^n. \text{ For any mapping } L : \mathbb{R}^m \to \mathbb{R}^n, \text{ write the unique basis expansion} \\[2mm]
& \quad \text{of } L(h) \text{ for each } h \in \mathbb{R}^m \text{ as } L(h) = L^j(h)\tilde{e}_j = \sum_{j=1}^n L^j(h)\tilde{e}_j, \text{ defining the coordinate} \\[2mm]
& \quad \text{functions } L^1, \dots, L^n : \mathbb{R}^m \to \mathbb{R}. \text{ Then:} \\[3.5mm]
& \qquad \text{1. The mapping } L \text{ is linear (} L \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n) \text{) if and only if every coordinate function} \\[2mm]
& \qquad \quad L^j : \mathbb{R}^m \to \mathbb{R} \text{ } (j \in \{1, \dots, n\}) \text{ is a linear functional on } \mathbb{R}^m. \\[3.5mm]
& \qquad \text{2. If } L \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n), \text{ then there exists a unique } n\text{-by-}m \text{ matrix } A = (A_{j,i}) \in \mathbb{R}^{n,m} \\[2mm]
& \qquad \quad \text{with } A_{j,i} = a^j_i \text{ defined by } L(e_i) = a^j_i \tilde{e}_j \text{ } (i \in \{1, \dots, m\}), \text{ such that for every} \\[2mm]
& \qquad \quad h = h^i e_i \in \mathbb{R}^m: \\[3.5mm]
& \qquad \qquad L(h) = (a^j_i h^i)\tilde{e}_j, \qquad L^j(h) = a^j_i h^i = \sum_{i=1}^m a^j_i h^i \quad (j \in \{1, \dots, n\}), \\[2mm]
& \qquad \quad \text{and equivalently in column-matrix form, } \mathcal{M}(L(h)) = A \mathcal{M}(h) \text{ in } \mathbb{R}^{n, 1}. \\[3.5mm]
& \qquad \text{3. Conversely, every } A = (a^j_i) \in \mathbb{R}^{n, m} \text{ induces a unique linear map } L \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n) \\[2mm]
& \qquad \quad \text{satisfying } L(h^i e_i) = (a^j_i h^i)\tilde{e}_j \text{ with } \mathcal{M}(L, (e_1, \dots, e_m), (\tilde{e}_1, \dots, \tilde{e}_n)) = A.
\end{align}
$$
(see [[Proof of the Coordinatewise Characterization of Linearity in Arbitrary Bases]])

>[!info]+ Remark: Dimension Ordering Bridge Between Classical Analysis and Linear Analysis
>In [[Chapter 3 - Matrices|Linear Analysis, Module 3]], the matrix of a linear transformation $L : \mathbb{R}^m \to \mathbb{R}^n$ has $n$ rows and $m$ columns, so the matrix space is denoted $\mathbb{R}^{n, m}$ ($n$-by-$m$) with entry $A_{j, i} \equiv a^j_i$ in row $j \in \{1, \dots, n\}$ and column $i \in \{1, \dots, m\}$. Some classical multivariable analysis treatises instead refer to this exact same $n$-row, $m$-column table as an "$m \times n$" matrix because the domain $\mathbb{R}^m$ precedes the codomain $\mathbb{R}^n$. Throughout Module 8, the row-by-column notation $\mathbb{R}^{n, m}$ is preserved: the superscript $j \in \{1, \dots, n\}$ indexes the row (codomain coordinate) and the subscript $i \in \{1, \dots, m\}$ indexes the column (domain coordinate), ensuring consistency with matrix multiplication $A \mathcal{M}(h) \in \mathbb{R}^{n, 1}$ and the standard convention of [[Chapter 3 - Matrices|Linear Analysis, Module 3]].

---
# Norms, Vector Asymptotics, and Continuity of Linear Maps

### Norm Axioms, Euclidean Distance, and Finite Sums
Recall from [[Chapter 1 - Inner Products and Norms|Linear Analysis, Module 6]] (`Definition: Abstract Norm on a Vector Space`, `Definition: Induced Norm on an Inner Product Space`, `Theorem: Triangle Inequality and Reverse Triangle Inequality`) that a *norm* on a real or complex vector space $X$ is a functional $\|\cdot\| : X \to \mathbb{R}$ satisfying positive definiteness ($\|x\| \ge 0$, with $\|x\| = 0 \iff x = 0$), absolute homogeneity ($\|\lambda x\| = |\lambda|\,\|x\|$), and the triangle inequality ($\|x + y\| \le \|x\| + \|y\|$). On $\mathbb{R}^m$, the Euclidean distance from [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|Module 7, Chapter 1]] (`Definition: The Euclidean Coordinate Space \mathbb{R}^m and Euclidean Distance`, `Proposition: Metric Axioms and Coordinate Equivalence of the Euclidean Distance`) coincides with the induced Euclidean norm:
$$
\begin{gather}
\|x\|_2 := \sqrt{\sum_{i=1}^m (x^i)^2} = d(0, x), \qquad \|x_2 - x_1\|_2 = d(x_1, x_2). \tag{2}
\end{gather}
$$
Consequently, the convergence criterion in [[Chapter 2 - Limits and Continuity of Functions of Several Variables|Module 7, Chapter 2]] takes the norm form $x \to x_0 \iff d(x, x_0) \to 0 \iff \|x - x_0\|_2 \to 0$. Extending the binary triangle inequality to arbitrary finite sums provides the foundational estimate for bounding linear combinations.

$$
\begin{align}
& \textbf{Proposition: Generalized Triangle Inequality for Finite Sums in Normed Spaces} \\[5mm]
& \quad \text{Let } (X, \|\cdot\|) \text{ be a normed vector space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \text{ Then:} \\[3.5mm]
& \qquad \text{1. For every integer } k \in \mathbb{N} \text{ and all vectors } x_1, \dots, x_k \in X: \\[3.5mm]
& \qquad \qquad \left\| \sum_{i=1}^k x_i \right\| \le \sum_{i=1}^k \|x_i\|. \\[3.5mm]
& \qquad \text{2. In particular, for all scalars } \lambda_1, \dots, \lambda_k \in \mathbb{F} \text{ and vectors } x_1, \dots, x_k \in X: \\[3.5mm]
& \qquad \qquad \left\| \sum_{i=1}^k \lambda_i x_i \right\| \le \sum_{i=1}^k |\lambda_i|\,\|x_i\|.
\end{align}
$$
(see [[Proof of the Generalized Triangle Inequality for Finite Sums in Normed Spaces]])

### The $\ell^1$ and $\ell^\infty$ Norms and Canonical Norm Inequalities
Alongside the Euclidean norm $\|\cdot\|_2$, coordinatewise estimation on $\mathbb{R}^m$ relies on two additional canonical norms that measure aggregate coordinate magnitude and worst-case coordinate deviation.

$$
\begin{align}
& \textbf{Definition: The Taxicab } (\ell^1) \textbf{ and Supremum } (\ell^\infty) \textbf{ Norms on } \mathbb{R}^m \\[5mm]
& \quad \text{Let } m \in \mathbb{N}. \text{ For each vector } x = (x^1, \dots, x^m) \in \mathbb{R}^m, \text{ alongside the Euclidean } (\ell^2) \text{ norm} \\[2mm]
& \quad \|x\|_2 := \left(\sum_{i=1}^m (x^i)^2\right)^{1/2} = d(0, x): \\[3.5mm]
& \qquad \text{1. The \textit{taxicab norm}} \text{ (or } \ell^1\text{-\textit{norm}} / \text{\textit{Manhattan norm}}) \text{ on } \mathbb{R}^m \text{ is defined by:} \\[3.5mm]
& \qquad \qquad \|x\|_1 := \sum_{i=1}^m |x^i|. \\[3.5mm]
& \qquad \text{2. The \textit{supremum norm}} \text{ (or } \text{max norm} / \ell^\infty\text{-\textit{norm}} / \text{\textit{Chebyshev norm}}) \text{ on } \mathbb{R}^m \text{ is defined by:} \\[3.5mm]
& \qquad \qquad \|x\|_\infty := \max_{1 \le i \le m} |x^i|.
\end{align}
$$

These three functionals satisfy the norm axioms and sit inside a sharp bilateral chain of inequalities, refining the coordinate equivalence bound of [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|Module 7, Chapter 1]].

$$
\begin{align}
& \textbf{Proposition: Equivalence Inequalities for Euclidean, Max, and Taxicab Norms on } \mathbb{R}^m \\[5mm]
& \quad \text{Let } m \in \mathbb{N}. \text{ Then:} \\[3.5mm]
& \qquad \text{1. Both } \|\cdot\|_1 \text{ and } \|\cdot\|_\infty \text{ satisfy the axioms of a norm on } \mathbb{R}^m. \\[3.5mm]
& \qquad \text{2. For every vector } x = (x^1, \dots, x^m) \in \mathbb{R}^m \text{ and every coordinate index } i \in \{1, \dots, m\}: \\[3.5mm]
& \qquad \qquad |x^i| \le \|x\|_\infty \le \|x\|_2 \le \|x\|_1 \le \sqrt{m}\,\|x\|_2 \le m\,\|x\|_\infty. \\[3.5mm]
& \qquad \text{3. Every pairwise bounding constant in part 2—namely } \\[3.5mm]
& \qquad \qquad \|x\|_\infty \le \|x\|_2 \le \sqrt{m}\,\|x\|_\infty, \qquad \|x\|_2 \le \|x\|_1 \le \sqrt{m}\,\|x\|_2, \qquad \|x\|_\infty \le \|x\|_1 \le m\,\|x\|_\infty \\[3.5mm]
& \qquad \quad \text{—is sharp over } \mathbb{R}^m \setminus \{0\}.
\end{align}
$$
(see [[Proof of the Equivalence Inequalities for Euclidean, Max, and Taxicab Norms on R^m]])

##### Nested Unit Balls in $\mathbb{R}^2$ under $\ell^1$, $\ell^2$, and $\ell^\infty$
```easy-tikz
title $\text{Nested Unit Balls in } \mathbb{R}^2\text{: } B_{\ell^1}(0; 1) \subseteq B_{\ell^2}(0; 1) \subseteq B_{\ell^\infty}(0; 1)$
xlabel $x^1$
ylabel $x^2$
show x from -1.8 to 1.8 and y from -1.2 to 1.2
axes on the center
size 12 x 8
draw a rectangle from (-1.0, -1.0) to (1.0, 1.0), in teal, very thick
draw a circle at (0.0, 0.0) with radius 1.0, in orange, very thick
draw a line from (1.0, 0.0) to (0.0, 1.0), in green, very thick
draw a line from (0.0, 1.0) to (-1.0, 0.0), in green, very thick
draw a line from (-1.0, 0.0) to (0.0, -1.0), in green, very thick
draw a line from (0.0, -1.0) to (1.0, 0.0), in green, very thick
draw a point at (1.0, 1.0) with label $B_{\ell^\infty}(0; 1) \; (\|x\|_\infty \le 1)$, in teal
draw a point at (-0.71, 0.71) with label $B_{\ell^2}(0; 1) \; (\|x\|_2 \le 1)$, in orange
draw a point at (0.5, -0.5) with label $B_{\ell^1}(0; 1) \; (\|x\|_1 \le 1)$, in green
draw a point at (1.0, 0.0) with label $(1, 0)$, in red
draw a point at (0.0, 1.0) with label $(0, 1)$, in red
```

### Landau Asymptotic Comparison for Vector-Valued Mappings
Differentiability in $\mathbb{R}^m$ compares an approximation remainder $r(h) \in \mathbb{R}^n$ against the displacement $h \in \mathbb{R}^m$ via asymptotic smallness $r(h) = o(h)$ as $h \to 0$. Extending asymptotic comparison from the single-variable filter-base limits of [[Chapter 2 - Limits of Functions|Module 3, Chapter 2]] to mappings $f : X \to \mathbb{R}^m$ and $g : X \to \mathbb{R}^n$ requires comparing Euclidean norms in a way that remains well-defined even when $g(x)$ vanishes on a tail of the filter base.

$$
\begin{align}
& \textbf{Definition: Landau Asymptotic Comparison (} o \textbf{ and } O \textbf{) for Vector-Valued Mappings over a Filter Base} \\[5mm]
& \quad \text{Let } X \text{ be a non-empty set, } \mathcal{B} \text{ a filter base in } X, \text{ } m, n \in \mathbb{N}, \text{ and let } f : X \to \mathbb{R}^m \text{ and } g : X \to \mathbb{R}^n \\[2mm]
& \quad \text{be mappings where } \mathbb{R}^m \text{ and } \mathbb{R}^n \text{ are equipped with their Euclidean norms } \|\cdot\|_2. \\[3.5mm]
& \qquad \text{1. \textit{Little-}o \text{ (Higher-Order Smallness):}} \quad \text{One writes } f(x) = o(g(x)) \text{ (or } f = o(g) \text{) over } \mathcal{B} \text{ if there exist} \\[2mm]
& \qquad \quad \text{a base element } B_0 \in \mathcal{B} \text{ and a real-valued function } \alpha : X \to \mathbb{R} \text{ satisfying } \lim_{\mathcal{B}} \alpha(x) = 0 \text{ such that:} \\[3.5mm]
& \qquad \qquad \|f(x)\|_2 = \alpha(x)\,\|g(x)\|_2 \qquad \text{for all } x \in B_0 \\[3.5mm]
& \qquad \quad \text{(equivalently, } \forall \varepsilon > 0 \;\exists B \in \mathcal{B} \;\forall x \in B \;\bigl( \|f(x)\|_2 \le \varepsilon \|g(x)\|_2 \bigr)\text{, or } f(x) = \|g(x)\|_2\,\eta(x) \text{ on } B_0 \\[2mm]
& \qquad \quad \text{for some mapping } \eta : X \to \mathbb{R}^m \text{ satisfying } \lim_{\mathcal{B}} \eta(x) = 0\text{).} \\[3.5mm]
& \qquad \text{2. \textit{Big-}O \text{ (Asymptotic Dominance):}} \quad \text{One writes } f(x) = O(g(x)) \text{ (or } f = O(g) \text{) over } \mathcal{B} \text{ if there exist} \\[2mm]
& \qquad \quad \text{a base element } B_0 \in \mathcal{B} \text{ and a real constant } C > 0 \text{ (equivalently, an ultimately bounded function} \\[2mm]
& \qquad \quad \beta : X \to \mathbb{R} \text{ over } \mathcal{B} \text{ with } \|f(x)\|_2 = \beta(x)\,\|g(x)\|_2 \text{ on } B_0\text{) such that:} \\[3.5mm]
& \qquad \qquad \|f(x)\|_2 \le C\,\|g(x)\|_2 \qquad \text{for all } x \in B_0. \\[3.5mm]
& \qquad \text{3. \textit{Scalar Specialization and Non-Vanishing Quotients:}} \quad \text{When } m = 1 \text{ or } n = 1, \text{ replacing } \|\cdot\|_2 \text{ by } |\cdot| \\[2mm]
& \qquad \quad \text{specializes } o \text{ and } O \text{ to scalar-valued functions; in particular, for } f^i : X \to \mathbb{R} \text{ and } g : X \to \mathbb{R}^n, \\[2mm]
& \qquad \quad f^i = o(g) \text{ means } f^i = o(\|g\|_2) \text{ and } f^i = O(g) \text{ means } f^i = O(\|g\|_2). \text{ Whenever } g(x) \neq 0 \text{ ultimately} \\[2mm]
& \qquad \quad \text{over } \mathcal{B}, \text{ } f = o(g) \text{ is equivalent to } \lim_{\mathcal{B}} \frac{\|f(x)\|_2}{\|g(x)\|_2} = 0, \text{ and } f = O(g) \text{ is equivalent to ultimate} \\[2mm]
& \qquad \quad \text{boundedness of } \frac{\|f(x)\|_2}{\|g(x)\|_2} \text{ over } \mathcal{B}.
\end{align}
$$

>[!info]+ Remark: Norm-Factorization Versus Quotient Comparison
>Defining $f = o(g)$ and $f = O(g)$ via multiplicative norm-factorization rather than division by $\|g(x)\|_2$ avoids undefined $0/0$ expressions whenever $g$ vanishes on points inside every tail set $B \in \mathcal{B}$. At any point $x \in B_0$ where $g(x) = 0$, both $\|f(x)\|_2 = \alpha(x)\|g(x)\|_2$ and $\|f(x)\|_2 \le C\|g(x)\|_2$ automatically enforce $f(x) = 0$. Moreover, taking the constant reference $g(x) \equiv 1$ identifies $f(x) = o(1)$ over $\mathcal{B}$ with $\lim_{\mathcal{B}} f(x) = 0$ and $f(x) = O(1)$ over $\mathcal{B}$ with ultimate boundedness of $f$ over $\mathcal{B}$ ([[Chapter 2 - Limits and Continuity of Functions of Several Variables|Module 7, Chapter 2]]).

Just as vector convergence reduces to componentwise scalar convergence, vector Landau comparison reduces to componentwise scalar comparison.

$$
\begin{align}
& \textbf{Proposition: Coordinatewise Characterization of Vector Landau Asymptotics} \\[5mm]
& \quad \text{Let } X \text{ be a non-empty set, } \mathcal{B} \text{ a filter base in } X, \text{ } m, n \in \mathbb{N}, \text{ } g : X \to \mathbb{R}^n, \text{ and} \\[2mm]
& \quad f = (f^1, \dots, f^m) : X \to \mathbb{R}^m \text{ with scalar component functions } f^i : X \to \mathbb{R} \text{ } (i \in \{1, \dots, m\}). \text{ Then:} \\[3.5mm]
& \qquad \text{1. } f(x) = o(g(x)) \text{ over } \mathcal{B} \iff f^i(x) = o(g(x)) \text{ over } \mathcal{B} \text{ for every } i \in \{1, \dots, m\}. \\[3.5mm]
& \qquad \text{2. } f(x) = O(g(x)) \text{ over } \mathcal{B} \iff f^i(x) = O(g(x)) \text{ over } \mathcal{B} \text{ for every } i \in \{1, \dots, m\}.
\end{align}
$$
(see [[Proof of the Coordinatewise Characterization of Vector Landau Asymptotics]])

>[!example]- Example: Three-Microphone Active Noise Cancellation and Vector Landau Asymptotics (Acoustics)
>**Premise:** In a three-microphone active noise cancellation (ANC) array inside an acoustic duct, the residual acoustic pressure vector as a function of sampling-delay mismatch $t \in (-1, 1) \setminus \{0\}$ over the punctured-neighborhood filter base $\mathcal{B}(0)$ is modeled by $f : (-1, 1) \setminus \{0\} \to \mathbb{R}^3$:
>$$
>\begin{gather}
>f(t) := \left( t^2 \sin\!\left(\frac{1}{t}\right),\;\; t^2 \cos(2t),\;\; t - \sin t \right), \tag{3}
>\end{gather}
>$$
>representing aliasing jitter, second-harmonic phase mismatch, and dispersion lag. Compare $f$ against the non-vanishing unit-rate excitation vector $g(t) := (t \cos t,\, t \sin t) \in \mathbb{R}^2$ and the quadratic reference $q(t) := (t^2,\, t^2) \in \mathbb{R}^2$ as $t \to 0$. Separately, compare the nodal-coupled residual $\tilde{f}(t) := \bigl(t^2 \sin(1/t),\, t^3 \sin(1/t),\, 0\bigr)$ against the oscillatory scalar channel $h(t) := t \sin(1/t)$ as $t \to 0$.
>
>**Solution:**
>**Step 1: Componentwise Comparison Against $g(t) = (t \cos t,\, t \sin t)$:**
>For every $t \in (-1, 1) \setminus \{0\}$, the reference norm is $\|g(t)\|_2 = \sqrt{t^2(\cos^2 t + \sin^2 t)} = |t| > 0$. By Taylor's formula with Lagrange remainder of order $2$ applied to $\sin t$ at $0$ ([[Chapter 3 - The Basic Theorems of Differential Calculus|Module 5, Chapter 3]]), for every $t \neq 0$ there exists $\xi$ between $0$ and $t$ such that $t - \sin t = \frac{\cos \xi}{6} t^3$, yielding $|t - \sin t| \le \frac{|t|^3}{6}$. Bounding each component of step 3 gives:
>$$
>\begin{align}
>|f^1(t)| &= |t^2 \sin(1/t)| \le |t|\cdot\|g(t)\|_2, \nonumber \\[2mm]
>|f^2(t)| &= |t^2 \cos(2t)| \le |t|\cdot\|g(t)\|_2, \nonumber \\[2mm]
>|f^3(t)| &= |t - \sin t| \le \frac{t^2}{6}\,\|g(t)\|_2. \tag{4}
>\end{align}
>$$
>Because $|t| \to 0$ and $\frac{t^2}{6} \to 0$ as $t \to 0$, step 4 shows via the non-vanishing quotient equivalence of *Definition: Landau Asymptotic Comparison ($o$ and $O$) for Vector-Valued Mappings over a Filter Base* that $f^1(t) = o(g(t))$, $f^2(t) = o(g(t))$, and $f^3(t) = o(g(t))$ as $t \to 0$. By *Proposition: Coordinatewise Characterization of Vector Landau Asymptotics*, $f(t) = o(g(t))$ as $t \to 0$.
>
>**Step 2: Big-$O$ Dominance and Failure of Little-$o$ Against $q(t) = (t^2, t^2)$:**
>Here $\|q(t)\|_2 = \sqrt{2}\,t^2 > 0$ for all $t \neq 0$. From step 4, for all $t \in (-1, 1) \setminus \{0\}$:
>$$
>\begin{gather}
>|f^1(t)| \le \frac{1}{\sqrt{2}}\,\|q(t)\|_2, \qquad |f^2(t)| \le \frac{1}{\sqrt{2}}\,\|q(t)\|_2, \qquad |f^3(t)| \le \frac{|t|}{6\sqrt{2}}\,\|q(t)\|_2 \le \frac{1}{6\sqrt{2}}\,\|q(t)\|_2. \tag{5}
>\end{gather}
>$$
>By step 5 and *Proposition: Coordinatewise Characterization of Vector Landau Asymptotics*, $f^i(t) = O(q(t))$ for $i \in \{1, 2, 3\}$ and therefore $f(t) = O(q(t))$ as $t \to 0$ (explicitly $\|f(t)\|_2 \le \sqrt{1 + \frac{t^2}{72}}\,\|q(t)\|_2$). However, along the sequence $t_k := \frac{1}{k\pi} \to 0$ ($k \ge 1$), $\frac{|f^2(t_k)|}{\|q(t_k)\|_2} = \frac{|\cos(2/(k\pi))|}{\sqrt{2}} \to \frac{1}{\sqrt{2}} \neq 0$, so $f^2(t) \neq o(q(t))$, and hence $f(t) \neq o(q(t))$ as $t \to 0$.
>
>**Step 3: Zero-Denominator Safe Norm Factorization for $\tilde{f}(t) = o(h(t))$:**
>Along the sequence $t_k := \frac{1}{k\pi} \to 0$ ($k \ge 1$), the reference channel $h(t_k) = t_k \sin(k\pi) = 0$ vanishes infinitely often inside every punctured neighborhood of $0$, rendering the ratio $\|\tilde{f}(t)\|_2 / |h(t)|$ undefined at every $t_k$. Nevertheless, for all $t \in (-1, 1) \setminus \{0\}$:
>$$
>\begin{gather}
>\|\tilde{f}(t)\|_2 = \sqrt{t^4 \sin^2(1/t) + t^6 \sin^2(1/t)} = \bigl(|t|\sqrt{1 + t^2}\bigr)\,|t \sin(1/t)| = \alpha(t)\,|h(t)|, \tag{6}
>\end{gather}
>$$
>where $\alpha(t) := |t|\sqrt{1 + t^2}$ satisfies $\lim_{t \to 0} \alpha(t) = 0$ and step 6 holds identically even at every nodal zero $t_k$ (where both sides equal $0$). By the norm-factorization criterion of *Definition: Landau Asymptotic Comparison ($o$ and $O$) for Vector-Valued Mappings over a Filter Base*, $\tilde{f}(t) = o(h(t))$ over $\mathcal{B}(0)$.

### Boundedness, Asymptotic Order, and Uniform Continuity of Linear Maps
Recall from [[Chapter 6 - Consequences of Singular Value Decomposition|Linear Analysis, Module 7]] (`Theorem: Alternative Characterizations of the Operator Norm`) that the *operator norm* of a linear mapping $L \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$ between Euclidean spaces is defined by $\|L\|_{\mathrm{op}} := \max\{\|L(u)\|_2 : u \in \mathbb{R}^m, \; \|u\|_2 \le 1\}$, satisfies submultiplicativity $\|B \circ A\|_{\mathrm{op}} \le \|B\|_{\mathrm{op}}\,\|A\|_{\mathrm{op}}$ for composable linear maps $A$ and $B$, and equals the smallest non-negative Lipschitz constant $c \ge 0$ fulfilling $\|L(h)\|_2 \le c\,\|h\|_2$ for all $h \in \mathbb{R}^m$. Every finite-dimensional linear map is therefore automatically bounded in this sense, of order $O(h)$ as $h \to 0$, and globally uniformly continuous.

$$
\begin{align}
& \textbf{Theorem: Boundedness, Asymptotic Order, and Uniform Continuity of Linear Maps on } \mathbb{R}^m \\[5mm]
& \quad \text{Let } m, n \in \mathbb{N}, \text{ let } L \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n) \text{ be a linear transformation, and equip } \mathbb{R}^m \text{ and } \mathbb{R}^n \text{ with} \\[2mm]
& \quad \text{their standard Euclidean inner products and norms } \|\cdot\|_2. \text{ Let } \|L\|_{\mathrm{op}} := \max\{\|L(u)\|_2 : u \in \mathbb{R}^m,\; \|u\|_2 \le 1\} \\[2mm]
& \quad \text{denote the operator norm of } L. \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Orthonormal-Basis Lipschitz Bounds:}} \quad \text{For any orthonormal basis } \{e_1, \dots, e_m\} \text{ of } \mathbb{R}^m \\[2mm]
& \qquad \quad \text{(in particular, the standard basis), let } M_1 := \sum_{i=1}^m \|L(e_i)\|_2 \text{ and } M_{\mathrm{HS}} := \left(\sum_{i=1}^m \|L(e_i)\|_2^2\right)^{1/2}. \\[2mm]
& \qquad \quad \text{Then for every } h \in \mathbb{R}^m: \\[3.5mm]
& \qquad \qquad \|L(h)\|_2 \le \|L\|_{\mathrm{op}}\,\|h\|_2 \le M_{\mathrm{HS}}\,\|h\|_2 \le M_1\,\|h\|_2. \\[3.5mm]
& \qquad \text{2. \textit{Asymptotic Order:}} \quad L(h) = O(h) \text{ as } h \to 0 \text{ in } \mathbb{R}^m \text{ (over } \mathcal{B}_{\mathbb{R}^m}(0)\text{)}. \\[3.5mm]
& \qquad \text{3. \textit{Global Lipschitz and Uniform Continuity:}} \quad \text{For all } x_1, x_2 \in \mathbb{R}^m: \\[3.5mm]
& \qquad \qquad d(L(x_1), L(x_2)) = \|L(x_1) - L(x_2)\|_2 \le \|L\|_{\mathrm{op}}\,\|x_1 - x_2\|_2 = \|L\|_{\mathrm{op}}\,d(x_1, x_2). \\[3.5mm]
& \qquad \quad \text{Consequently, } L \text{ is uniformly continuous on } \mathbb{R}^m \text{ (and hence continuous at every } x_0 \in \mathbb{R}^m\text{).}
\end{align}
$$
(see [[Proof of Boundedness and Uniform Continuity of Linear Maps on R^m]])

>[!warning]+ Warning: Basis-Dependent Breakdown of the Basis-Sum Bound for Skewed Bases and the Zero-Map Guard
>Two technical hypotheses in the theorem are indispensable:
>1. **Orthonormality of $\{e_1, \dots, e_m\}$:** The inequality $\|L(h)\|_2 \le M_1 \|h\|_2$ depends on the coordinate bound $|h^i| \le \|h\|_2$, which holds in an orthonormal basis via Parseval's identity. In a skewed (non-orthogonal) basis $\{v_1, \dots, v_m\}$, nearly collinear basis vectors allow cancellation between large expansion coefficients, so $|h^i|$ can vastly exceed $\|h\|_2$ and $\|L(h)\|_2$ can exceed $\bigl(\sum_{i=1}^m \|L(v_i)\|_2\bigr)\|h\|_2$.
>2. **The zero-map guard ($L = 0$):** When $L$ is the zero transformation, $\|L\|_{\mathrm{op}} = M_{\mathrm{HS}} = M_1 = 0$, so setting $\delta := \varepsilon / \|L\|_{\mathrm{op}}$ is undefined. Separating $L = 0$ (where any $\delta > 0$ works) or setting $\delta := \varepsilon / (\|L\|_{\mathrm{op}} + 1) > 0$ handles both zero and non-zero linear maps uniformly.

##### Uniform Continuity Tube of $L : \mathbb{R}^m \to \mathbb{R}^n$ Versus Skewed-Basis Violation
```easy-tikz
title $\text{Uniform Continuity via } \|L\|_{\mathrm{op}} \text{ vs. Skewed-Basis Breakdown of } (8.17)$
xlabel $x^1$
ylabel $x^2$
show x from 0.0 to 12.0 and y from 0.0 to 8.0
axes on the edges
size 12 x 8
draw a circle at (2.4, 5.7) with radius 1.25, in teal, thick
draw a circle at (2.4, 5.7) with radius 0.65, in purple, dashed
draw a point at (2.4, 5.7) with label $x_0 \in \mathbb{R}^m$, in teal
draw a point at (2.4, 4.15) with label $\delta_1 \le \delta_{\mathrm{op}} = \varepsilon / \|L\|_{\mathrm{op}}$, in purple
draw an arrow from (4.0, 5.7) to (6.8, 5.7), in teal, very thick
draw a point at (5.4, 6.15) with label $\|L(x) - L(x_0)\|_2 \le \|L\|_{\mathrm{op}}\|x - x_0\|_2$, in teal
draw a circle at (9.0, 5.7) with radius 1.5, in orange, thick
draw a point at (9.0, 5.7) with label $L(x_0) \in B(L(x_0); \varepsilon)$, in orange
draw a line from (0.4, 3.6) to (11.6, 3.6), in green, dashed
draw an arrow from (1.2, 1.0) to (4.0, 1.0), in green, very thick
draw a point at (2.6, 0.65) with label $v_1$, in green
draw an arrow from (1.2, 1.0) to (4.0, 1.55), in green, very thick
draw a point at (2.5, 1.95) with label $v_2 \; \text{(skewed)}$, in green
draw an arrow from (4.0, 1.0) to (4.0, 1.55), in red, very thick
draw a point at (4.65, 1.28) with label $h = v_2 - v_1$, in red
draw an arrow from (5.6, 1.4) to (7.4, 1.4), in red, very thick
draw a point at (6.5, 1.8) with label $L$, in red
draw a circle at (9.2, 1.6) with radius 0.9, in orange, dashed
draw an arrow from (9.2, 1.6) to (11.1, 2.5), in red, very thick
draw a point at (9.2, 0.4) with label $\text{Naive } (\sum_{i=1}^m \|L(v_i)\|_2)\|h\|_2$, in orange
draw a point at (10.5, 2.9) with label $\|L(h)\|_2 > (\sum_{i=1}^m \|L(v_i)\|_2)\|h\|_2$, in red
```

>[!example]- Example: Star-Tracker Attitude Sensitivity Comparing Basis-Sum Bounds and the Operator Norm (Aerospace Attitude Control)
>**Premise:** In spacecraft three-axis attitude estimation, small body-frame angular orientation errors $h = (h^1, h^2, h^3) \in \mathbb{R}^3$ (in milliradians, $\mathrm{mrad}$) induce focal-plane centroid drift $L(h) \in \mathbb{R}^2$ (in micrometers, $\mu\mathrm{m}$) governed by a linear calibration map $L \in \mathcal{L}(\mathbb{R}^3, \mathbb{R}^2)$ whose standard-basis matrix is:
>$$
>\begin{gather}
>A := \mathcal{M}(L) = \begin{pmatrix} 3 & 4 & 0 \\ 0 & 0 & 2 \end{pmatrix} \in \mathbb{R}^{2, 3}. \tag{7}
>\end{gather}
>$$
>1. Compute the orthonormal basis-sum bound $M_1 := \sum_{i=1}^3 \|L(e_i)\|_2$, the Hilbert–Schmidt bound $M_{\mathrm{HS}} := \bigl(\sum_{i=1}^3 \|L(e_i)\|_2^2\bigr)^{1/2}$, and the exact operator norm $\|L\|_{\mathrm{op}}$ for step 7, exhibiting a unit attitude error vector $h_* \in \mathbb{R}^3$ that attains $\|L(h_*)\|_2 = \|L\|_{\mathrm{op}}$.
>2. For a prescribed centroid drift tolerance $\varepsilon = 0.25\,\mu\mathrm{m}$, compare the certified uniform-continuity attitude-error radii $\delta_1 := \varepsilon / M_1$, $\delta_{\mathrm{HS}} := \varepsilon / M_{\mathrm{HS}}$, and $\delta_{\mathrm{op}} := \varepsilon / \|L\|_{\mathrm{op}}$, and verify the sharp bound on $h_0 := (0.024, 0.032, 0.000)\,\mathrm{mrad}$.
>3. To illustrate why orthonormality cannot be omitted from the basis-sum bound, evaluate the skewed cross-coupling operator $L_{\mathrm{bad}}(x^1, x^2, x^3) := (x^1 + 10x^2,\, 0)$ in the non-orthogonal basis $v_1 := (1, 0, 0)$, $v_2 := (1, 0.1, 0)$, $v_3 := (0, 0, 1)$, and show that $\|L_{\mathrm{bad}}(u)\|_2 > \bigl(\sum_{i=1}^3 \|L_{\mathrm{bad}}(v_i)\|_2\bigr)\|u\|_2$ at $u := (0, 1, 0)$.
>
>**Solution:**
>**Step 1: Hierarchy of Lipschitz Constants for $L$:**
>Evaluating $L$ on the standard orthonormal basis $\{e_1, e_2, e_3\}$ from step 7 yields $L(e_1) = (3, 0)$, $L(e_2) = (4, 0)$, and $L(e_3) = (0, 2)$. Consequently:
>$$
>\begin{gather}
>M_1 = \|L(e_1)\|_2 + \|L(e_2)\|_2 + \|L(e_3)\|_2 = 3 + 4 + 2 = 9, \qquad M_{\mathrm{HS}} = \sqrt{3^2 + 4^2 + 2^2} = \sqrt{29} \approx 5.3852. \tag{8}
>\end{gather}
>$$
>For an arbitrary $h = (h^1, h^2, h^3) \in \mathbb{R}^3$, Cauchy–Schwarz in $\mathbb{R}^2$ applied to $(3, 4)$ and $(h^1, h^2)$ gives $(3h^1 + 4h^2)^2 \le (3^2 + 4^2)((h^1)^2 + (h^2)^2) = 25((h^1)^2 + (h^2)^2)$, whence:
>$$
>\begin{gather}
>\|L(h)\|_2^2 = (3h^1 + 4h^2)^2 + 4(h^3)^2 \le 25\bigl((h^1)^2 + (h^2)^2\bigr) + 4(h^3)^2 \le 25\,\|h\|_2^2. \tag{9}
>\end{gather}
>$$
>Thus $\|L(h)\|_2 \le 5\|h\|_2$ for all $h \in \mathbb{R}^3$. Evaluating at the unit vector $h_* := (\tfrac{3}{5}, \tfrac{4}{5}, 0)$ ($\|h_*\|_2 = 1$) gives $L(h_*) = (5, 0)$ with $\|L(h_*)\|_2 = 5$, establishing $\|L\|_{\mathrm{op}} = 5$ in agreement with $\|L\|_{\mathrm{op}} = 5 < \sqrt{29} < 9$ from *Theorem: Boundedness, Asymptotic Order, and Uniform Continuity of Linear Maps on $\mathbb{R}^m$*.
>
>**Step 2: Uniform Continuity Radii for $\varepsilon = 0.25\,\mu\mathrm{m}$:**
>Substituting step 8 and step 9 into the uniform continuity criterion yields three valid attitude-perturbation radii:
>$$
>\begin{gather}
>\delta_1 = \frac{0.25}{9} \approx 0.0278\,\mathrm{mrad}, \qquad \delta_{\mathrm{HS}} = \frac{0.25}{\sqrt{29}} \approx 0.0464\,\mathrm{mrad}, \qquad \delta_{\mathrm{op}} = \frac{0.25}{5} = 0.0500\,\mathrm{mrad}. \tag{10}
>\end{gather}
>$$
>Using $\|L\|_{\mathrm{op}}$ increases the certified tolerance radius by $80\%$ over $\delta_1$. For the concrete perturbation $h_0 = (0.024, 0.032, 0.000)$, $\|h_0\|_2 = \sqrt{0.024^2 + 0.032^2} = 0.0400\,\mathrm{mrad}$, which exceeds $\delta_1$ yet satisfies $\|h_0\|_2 < \delta_{\mathrm{op}}$ in step 10; directly computing $L(h_0) = (3(0.024) + 4(0.032),\, 0) = (0.200, 0)$ yields $\|L(h_0)\|_2 = 0.200\,\mu\mathrm{m} < 0.25\,\mu\mathrm{m}$, verifying that $h_0$ remains strictly within tolerance.
>
>**Step 3: Failure of the Basis-Sum Bound Under a Skewed Basis:**
>For $L_{\mathrm{bad}}(x^1, x^2, x^3) = (x^1 + 10x^2, 0)$ and the linearly independent skewed basis $v_1 = (1, 0, 0)$, $v_2 = (1, 0.1, 0)$, $v_3 = (0, 0, 1)$, one computes $L_{\mathrm{bad}}(v_1) = (1, 0)$, $L_{\mathrm{bad}}(v_2) = (2, 0)$, and $L_{\mathrm{bad}}(v_3) = (0, 0)$, giving the naive sum $\sum_{i=1}^3 \|L_{\mathrm{bad}}(v_i)\|_2 = 1 + 2 + 0 = 3$. However, the unit vector $u = (0, 1, 0)$ expands as $u = -10 v_1 + 10 v_2$ with skewed coordinates $(-10, 10, 0)$ violating $|u^i| \le \|u\|_2 = 1$, and produces:
>$$
>\begin{gather}
>\|L_{\mathrm{bad}}(u)\|_2 = \|(10, 0)\|_2 = 10 > 3 = \left(\sum_{i=1}^3 \|L_{\mathrm{bad}}(v_i)\|_2\right)\|u\|_2. \tag{11}
>\end{gather}
>$$
>Step 11 confirms that the orthonormal-basis hypothesis in *Theorem: Boundedness, Asymptotic Order, and Uniform Continuity of Linear Maps on $\mathbb{R}^m$* is indispensable; in the standard orthonormal basis $\{e_1, e_2, e_3\}$, $M_1 = 1 + 10 + 0 = 11 \ge \sqrt{101} = \|L_{\mathrm{bad}}\|_{\mathrm{op}} > 10$.

>[!example]- Example: Stoichiometric Reaction-Network Composition and Feed-Sensitivity Bounds (Chemical Engineering)
>**Premise:** In a two-stage continuous chemical reactor cascade, Stage 1 maps reagent feed-rate perturbations $h = (h^1, h^2, h^3) \in \mathbb{R}^3$ (in $\mathrm{mol\cdot s^{-1}}$) to two intermediate species flow deviations $y \in \mathbb{R}^2$ via a linear stoichiometric operator $A \in \mathcal{L}(\mathbb{R}^3, \mathbb{R}^2)$, and Stage 2 converts intermediate deviations into four downstream product and byproduct rates $z \in \mathbb{R}^4$ via $B \in \mathcal{L}(\mathbb{R}^2, \mathbb{R}^4)$. In standard orthonormal bases, their $n$-by-$m$ matrices are:
>$$
>\begin{gather}
>M_A := \mathcal{M}(A) = \begin{pmatrix} 2 & 2 & 1 \\ -1 & 0 & 2 \end{pmatrix} \in \mathbb{R}^{2, 3}, \qquad M_B := \mathcal{M}(B) = \begin{pmatrix} 1 & 0 \\ 2 & 1 \\ -1 & 2 \\ 0 & 2 \end{pmatrix} \in \mathbb{R}^{4, 2}. \tag{12}
>\end{gather}
>$$
>1. Compute the matrix $M_C := \mathcal{M}(B \circ A) \in \mathbb{R}^{4, 3}$ of the composite cascade $C := B \circ A \in \mathcal{L}(\mathbb{R}^3, \mathbb{R}^4)$ and verify its entry-level Einstein contraction $(M_C)^k_i = (M_B)^k_j (M_A)^j_i$.
>2. Compute the exact operator norms $\|A\|_{\mathrm{op}}$ and $\|B\|_{\mathrm{op}}$, establish the exact hierarchy $\|C\|_{\mathrm{op}} < \|B\|_{\mathrm{op}}\|A\|_{\mathrm{op}} < M_{\mathrm{HS}}(C) < M_1(C)$, and determine the exact operator norm $\|C\|_{\mathrm{op}}$.
>3. Given a downstream output-deviation tolerance $\varepsilon = 0.45\,\mathrm{mol\cdot s^{-1}}$, compare the certified uniform-continuity feed-perturbation radii $\delta_{\mathrm{basis}}$, $\delta_{\mathrm{HS}}$, $\delta_{\mathrm{sub}} := \varepsilon / (\|B\|_{\mathrm{op}}\|A\|_{\mathrm{op}})$, and $\delta_{\mathrm{op}} := \varepsilon / \|C\|_{\mathrm{op}}$.
>
>**Solution:**
>**Step 1: Composite Matrix $M_C = M_B M_A$:**
>Because $A$ maps $\mathbb{R}^3 \to \mathbb{R}^2$ and $B$ maps $\mathbb{R}^2 \to \mathbb{R}^4$ over matching intermediate dimension $2$, [[Chapter 3 - Matrices|Linear Analysis, Module 3]] (`Theorem: Matrix of a Product of Linear Maps`) and *Proposition: Coordinatewise Characterization of Linearity in Arbitrary Bases* yield the $4$-by-$3$ matrix $M_C = M_B M_A$ (while $M_A M_B$ is undefined because $3 \neq 4$):
>$$
>\begin{gather}
>M_C = \begin{pmatrix} 1 & 0 \\ 2 & 1 \\ -1 & 2 \\ 0 & 2 \end{pmatrix} \begin{pmatrix} 2 & 2 & 1 \\ -1 & 0 & 2 \end{pmatrix} = \begin{pmatrix} 2 & 2 & 1 \\ 3 & 4 & 4 \\ -4 & -2 & 3 \\ -2 & 0 & 4 \end{pmatrix} \in \mathbb{R}^{4, 3}, \tag{13}
>\end{gather}
>$$
>so $C^k(h) = (M_C)^k_i h^i = (M_B)^k_j \bigl((M_A)^j_i h^i\bigr)$ for $k \in \{1, 2, 3, 4\}$.
>
>**Step 2: Exact Operator Norms and Sensitivity-Bound Hierarchy:**
>Inspecting the row inner products of $M_A$ in step 12 shows $(2, 2, 1)\cdot(-1, 0, 2) = 0$, so $M_A M_A^{\mathrm{t}} = \operatorname{diag}(9, 5)$. For any $h \in \mathbb{R}^3$ with $\|h\|_2 \le 1$, Cauchy–Schwarz applied to the two rows of $M_A$ gives:
>$$
>\begin{gather}
>\|A(h)\|_2^2 = \langle (2, 2, 1), h \rangle^2 + \langle (-1, 0, 2), h \rangle^2 = 9\langle \hat{r}_1, h \rangle^2 + 5\langle \hat{r}_2, h \rangle^2 \le 9\|h\|_2^2 \le 9, \tag{14}
>\end{gather}
>$$
>where $\hat{r}_1 := \frac{1}{3}(2, 2, 1)$ and $\hat{r}_2 := \frac{1}{\sqrt{5}}(-1, 0, 2)$ are orthonormal in $\mathbb{R}^3$ (so $\langle \hat{r}_1, h \rangle^2 + \langle \hat{r}_2, h \rangle^2 \le \|h\|_2^2$ by Bessel's inequality in [[Chapter 2 - Orthonormal Bases|Linear Analysis, Module 6]]). Evaluating at $h = \hat{r}_1$ gives $\|A(\hat{r}_1)\|_2 = 3$, hence $\|A\|_{\mathrm{op}} = 3$.
>
>Similarly, the columns of $M_B$ in step 12 are orthogonal ($M_B^{\mathrm{t}} M_B = \operatorname{diag}(6, 9)$), so for any $y = (y^1, y^2) \in \mathbb{R}^2$:
>$$
>\begin{gather}
>\|B(y)\|_2^2 = 6(y^1)^2 + 9(y^2)^2 \le 9\|y\|_2^2, \tag{15}
>\end{gather}
>$$
>attained at $y = (0, 1)$, proving $\|B\|_{\mathrm{op}} = 3$. Combining step 14 and step 15 for $y = A(h)$ gives the exact expansion:
>$$
>\begin{gather}
>\|C(h)\|_2^2 = \|B(A(h))\|_2^2 = 6(A^1(h))^2 + 9(A^2(h))^2 = 54\langle \hat{r}_1, h \rangle^2 + 45\langle \hat{r}_2, h \rangle^2 \le 54\|h\|_2^2, \tag{16}
>\end{gather}
>$$
>with equality at $h = \hat{r}_1$ giving $\|C(\hat{r}_1)\|_2 = \sqrt{54} = 3\sqrt{6} \approx 7.3485$. Thus $\|C\|_{\mathrm{op}} = 3\sqrt{6}$, strictly smaller than the submultiplicative bound $\|B\|_{\mathrm{op}}\|A\|_{\mathrm{op}} = 3\cdot 3 = 9$ ([[Chapter 6 - Consequences of Singular Value Decomposition|Linear Analysis, Module 7]]). Meanwhile, the columns of $M_C$ in step 13 have norms $\|C(e_1)\|_2 = \sqrt{33}$, $\|C(e_2)\|_2 = \sqrt{24} = 2\sqrt{6}$, and $\|C(e_3)\|_2 = \sqrt{42}$, yielding:
>$$
>\begin{gather}
>M_{\mathrm{HS}}(C) = \sqrt{33 + 24 + 42} = \sqrt{99} = 3\sqrt{11} \approx 9.9499, \qquad M_1(C) = \sqrt{33} + 2\sqrt{6} + \sqrt{42} \approx 17.1242, \tag{17}
>\end{gather}
>$$
>satisfying $\|C\|_{\mathrm{op}} = 3\sqrt{6} < \|B\|_{\mathrm{op}}\|A\|_{\mathrm{op}} = 9 < M_{\mathrm{HS}}(C) = 3\sqrt{11} < M_1(C)$ from *Theorem: Boundedness, Asymptotic Order, and Uniform Continuity of Linear Maps on $\mathbb{R}^m$*.
>
>**Step 3: Comparison of Certified Feed-Perturbation Radii:**
>For $\varepsilon = 0.45\,\mathrm{mol\cdot s^{-1}}$, dividing by each constant in step 16 and step 17 gives:
>$$
>\begin{gather}
>\delta_{\mathrm{basis}} \approx \frac{0.45}{17.1242} \approx 0.0263, \qquad \delta_{\mathrm{HS}} = \frac{0.45}{3\sqrt{11}} \approx 0.0452, \qquad \delta_{\mathrm{sub}} = \frac{0.45}{9} = 0.0500, \qquad \delta_{\mathrm{op}} = \frac{0.45}{3\sqrt{6}} = \frac{\sqrt{6}}{40} \approx 0.0612\,\mathrm{mol\cdot s^{-1}}. \tag{18}
>\end{gather}
>$$
>Step 18 shows that the exact operator-norm bound $\|C\|_{\mathrm{op}} = 3\sqrt{6}$ certifies more than double the allowable feed-perturbation radius guaranteed by the raw column-sum bound $\delta_{\mathrm{basis}}$ while remaining globally valid across all of $\mathbb{R}^3$.

---
# The Euclidean Structure on $\mathbb{R}^m$

### Inner Products, Metric Tensors, and Cartesian Coordinates
Recall from [[Chapter 1 - Inner Products and Norms|Linear Analysis, Module 6]] (`Definition: Inner Product and Inner Product Space`, `Definition: Orthogonality of Vectors`, `Theorem: Cauchy–Schwarz Inequality`) that a *real inner product space* $(V, \langle \cdot, \cdot \rangle)$ equips $V$ with a symmetric, bilinear, positive-definite pairing $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{R}$, inducing the norm $\|x\| := \sqrt{\langle x, x \rangle}$ and orthogonality relation $x \perp y \iff \langle x, y \rangle = 0$. By [[Chapter 2 - Orthonormal Bases|Linear Analysis, Module 6]] (`Definition: Orthonormal Basis`, `Theorem: Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates`), every finite-dimensional real inner product space admits an orthonormal basis $\{e_1, \dots, e_m\}$ satisfying $\langle e_i, e_j \rangle = \delta_{ij}$. In an arbitrary (possibly non-orthogonal) basis, the inner product acts as a symmetric positive-definite bilinear form whose matrix representation is governed by [[Chapter 1 - Bilinear Forms and Quadratic Forms|Linear Analysis, Module 7]] (`Definition: Matrix of a Bilinear Form`).

$$
\begin{align}
& \textbf{Proposition: Metric-Tensor Representation of an Inner Product in an Arbitrary Basis} \\[5mm]
& \quad \text{Let } V \text{ be an } m\text{-dimensional real inner product space (} m \in \mathbb{N} \text{) equipped with an inner product } \langle \cdot, \cdot \rangle, \\[2mm]
& \quad \text{and let } \{e_1, \dots, e_m\} \text{ be an arbitrary ordered basis of } V. \text{ Define the } m^2 \text{ metric-tensor (Gram)} \\[2mm]
& \quad \text{components } g_{ij} := \langle e_i, e_j \rangle \in \mathbb{R} \text{ for } i, j \in \{1, \dots, m\}. \text{ Then:} \\[3.5mm]
& \qquad \text{1. The } m\text{-by-}m \text{ matrix } G := (g_{ij}) \in \mathbb{R}^{m, m} \text{ is symmetric (} g_{ij} = g_{ji} \text{) and positive definite} \\[2mm]
& \qquad \quad \text{(} g_{ij} x^i x^j > 0 \text{ for every } (x^1, \dots, x^m) \in \mathbb{R}^m \setminus \{0\} \text{).} \\[3.5mm]
& \qquad \text{2. For all vectors } x = x^i e_i \in V \text{ and } y = y^j e_j \in V, \text{ their inner product is given by the bilinear form:} \\[3.5mm]
& \qquad \qquad \langle x, y \rangle = g_{ij} x^i y^j = \sum_{i=1}^m \sum_{j=1}^m g_{ij} x^i y^j. \\[3.5mm]
& \qquad \text{3. The basis } \{e_1, \dots, e_m\} \text{ is orthonormal if and only if } g_{ij} = \delta_{ij} \text{ for all } i, j \in \{1, \dots, m\} \\[2mm]
& \qquad \quad \text{(that is, } G = I_m \text{), in which case:} \\[3.5mm]
& \qquad \qquad \langle x, y \rangle = \delta_{ij} x^i y^j = \sum_{i=1}^m x^i y^i \qquad \text{and} \qquad \|x\| = \sqrt{\delta_{ij} x^i x^j} = \sqrt{\sum_{i=1}^m (x^i)^2}.
\end{align}
$$
(see [[Proof of the Metric-Tensor Representation of an Inner Product in an Arbitrary Basis]])

Specializing to orthonormal bases isolates the class of coordinate systems in which the inner product takes its diagonal Euclidean form.

$$
\begin{align}
& \textbf{Definition: Cartesian Coordinates on a Real Inner Product Space} \\[5mm]
& \quad \text{Let } V \text{ be an } m\text{-dimensional real inner product space (} m \in \mathbb{N} \text{) with inner product } \langle \cdot, \cdot \rangle, \\[2mm]
& \quad \text{and let } \{e_1, \dots, e_m\} \text{ be an orthonormal basis of } V \text{ (so that } \langle e_i, e_j \rangle = \delta_{ij} \text{ for all } i, j \in \{1, \dots, m\}\text{).} \\[3.5mm]
& \quad \text{The unique scalars } (x^1, \dots, x^m) \in \mathbb{R}^m \text{ expressing } x \in V \text{ as } x = x^i e_i \text{—given explicitly by} \\[3.5mm]
& \qquad \qquad x^i = \langle x, e_i \rangle \qquad (i \in \{1, \dots, m\}) \\[3.5mm]
& \quad \text{—are called the \textit{Cartesian coordinates} of } x \text{ with respect to the orthonormal basis } \{e_1, \dots, e_m\}. \\[2mm]
& \quad \text{Equivalently, coordinates on } V \text{ are \textit{Cartesian} if and only if the inner product assumes the diagonal form} \\[3.5mm]
& \qquad \qquad \langle x, y \rangle = \delta_{ij} x^i y^j = x^1 y^1 + \cdots + x^m y^m \qquad \text{for all } x, y \in V.
\end{align}
$$

>[!danger]+ Intuition: Metric Distortion in Skewed Coordinates Versus Isometric Cartesian Frames
>In a skewed basis $\{v_1, \dots, v_m\}$, the coordinate grid is sheared and rescaled, so Euclidean lengths and angles cannot be read off by squaring and summing coordinates alone; the metric tensor $G = (g_{ij})$ acts as the exact geometric correction table accounting for basis lengths ($g_{ii} = \|v_i\|^2$) and inter-axis angles ($g_{ij} = \|v_i\|\|v_j\|\cos\theta_{ij}$). Passing to an orthonormal basis collapses $G$ to the identity matrix $I_m$, turning coordinates into orthogonal projections $x^i = \langle x, e_i \rangle$ and restoring the Pythagorean formula directly on $\mathbb{R}^m$.

##### Cartesian Orthonormal Grid Versus Oblique Metric-Tensor Grid in $\mathbb{R}^2$
```easy-tikz
title $\text{Cartesian Orthonormal Grid } (g_{ij} = \delta_{ij}) \text{ vs. Oblique Metric-Tensor Grid } (g_{ij} = \langle v_i, v_j \rangle)$
xlabel $x^1$
ylabel $x^2$
show x from 0.0 to 12.0 and y from 0.0 to 8.0
axes on the edges
size 12 x 8
draw a line from (1.0, 1.4) to (4.0, 1.4), in teal, dashed
draw a line from (1.0, 2.9) to (4.0, 2.9), in teal, dashed
draw a line from (1.0, 4.4) to (4.0, 4.4), in teal, dashed
draw a line from (1.0, 1.4) to (1.0, 4.4), in teal, dashed
draw a line from (2.5, 1.4) to (2.5, 4.4), in teal, dashed
draw a line from (4.0, 1.4) to (4.0, 4.4), in teal, dashed
draw an arrow from (1.0, 1.4) to (2.5, 1.4), in teal, very thick
draw an arrow from (1.0, 1.4) to (1.0, 2.9), in teal, very thick
draw an arrow from (1.0, 1.4) to (4.0, 4.4), in orange, very thick
draw a point at (1.9, 1.0) with label $e_1$, in teal
draw a point at (0.6, 2.2) with label $e_2$, in teal
draw a point at (2.8, 5.1) with label $\langle x, y \rangle = \delta_{ij} x^i y^j \; (e_1 \perp e_2)$, in orange
draw a line from (6.6, 1.4) to (9.6, 1.4), in green, dashed
draw a line from (7.35, 2.7) to (10.35, 2.7), in green, dashed
draw a line from (8.1, 4.0) to (11.1, 4.0), in green, dashed
draw a line from (6.6, 1.4) to (8.1, 4.0), in purple, dashed
draw a line from (8.1, 1.4) to (9.6, 4.0), in purple, dashed
draw a line from (9.6, 1.4) to (11.1, 4.0), in purple, dashed
draw an arrow from (6.6, 1.4) to (8.1, 1.4), in green, very thick
draw an arrow from (6.6, 1.4) to (7.35, 2.7), in purple, very thick
draw an arrow from (6.6, 1.4) to (11.1, 4.0), in red, very thick
draw a point at (7.4, 1.0) with label $v_1$, in green
draw a point at (6.6, 2.3) with label $v_2$, in purple
draw a point at (9.0, 5.1) with label $\langle x, y \rangle = g_{ij} x^i y^j \; (g_{12} \neq 0)$, in red
```

>[!example]- Example: Triclinic Crystal Lattice Metric Tensor and Interatomic Bond Angles (Crystallography)
>**Premise:** In X-ray crystallography, the primitive unit cell of a triclinic mineral crystal is spanned in three-dimensional Euclidean space $\mathbb{R}^3$ (equipped with the standard inner product $\langle \cdot, \cdot \rangle$ in units of angstroms, $\mathrm{\AA}$) by a linearly independent lattice basis $\{a_1, a_2, a_3\}$ whose explicit Cartesian representations are:
>$$
>\begin{gather}
>a_1 := (5,\, 0,\, 0), \qquad a_2 := (2,\, 2\sqrt{3},\, 0), \qquad a_3 := (-3,\, 2\sqrt{3},\, \sqrt{15}). \tag{19}
>\end{gather}
>$$
>The basis lengths are $a := \|a_1\|_2 = 5\,\mathrm{\AA}$, $b := \|a_2\|_2 = 4\,\mathrm{\AA}$, and $c := \|a_3\|_2 = 6\,\mathrm{\AA}$. Consider three crystallographic displacement vectors specified in fractional lattice coordinates:
>$$
>\begin{gather}
>u := a_1 - a_2 + a_3 \;\; (u^{\mathrm{lat}} = (1, -1, 1)), \qquad v := 2a_1 + a_2 \;\; (v^{\mathrm{lat}} = (2, 1, 0)), \qquad z := a_2 + a_3 \;\; (z^{\mathrm{lat}} = (0, 1, 1)). \tag{20}
>\end{gather}
>$$
>1. Compute the metric tensor $G = (g_{ij}) \in \mathbb{R}^{3, 3}$ ($g_{ij} := \langle a_i, a_j \rangle$) and the interaxial angles $\alpha = \angle(a_2, a_3)$, $\beta = \angle(a_1, a_3)$, and $\gamma = \angle(a_1, a_2)$, confirming that $G$ is symmetric and positive definite in accordance with *Proposition: Metric-Tensor Representation of an Inner Product in an Arbitrary Basis*.
>2. Evaluate $\langle u, v \rangle$, $\|u\|_2$, $\|v\|_2$, $\|u - v\|_2$, $\|z\|_2$, $\langle u, z \rangle$, and $\langle v, z \rangle$ via the Einstein contraction $\langle x, y \rangle = g_{ij} x^i y^j$, demonstrating why the naive coordinate dot product $\sum_{i=1}^3 x^i y^i$ gives erroneous orthogonality and bond-length predictions.
>3. Express $u$, $v$, and $z$ in Cartesian coordinates relative to the standard orthonormal basis $\{e_1, e_2, e_3\}$ and verify exact agreement with the metric-tensor computations.
>
>**Solution:**
>**Step 1: Construction and Properties of the Metric Tensor $G$:**
>Evaluating the pairwise Euclidean inner products $g_{ij} = \langle a_i, a_j \rangle$ from step 19 yields:
>$$
>\begin{align}
>g_{11} &= 5^2 = 25, & g_{22} &= 2^2 + (2\sqrt{3})^2 = 16, & g_{33} &= (-3)^2 + (2\sqrt{3})^2 + (\sqrt{15})^2 = 36, \nonumber \\[2mm]
>g_{12} &= 5(2) = 10, & g_{13} &= 5(-3) = -15, & g_{23} &= 2(-3) + (2\sqrt{3})(2\sqrt{3}) = 6, \tag{21}
>\end{align}
>$$
>producing the symmetric metric tensor:
>$$
>\begin{gather}
>G = \begin{pmatrix} 25 & 10 & -15 \\ 10 & 16 & 6 \\ -15 & 6 & 36 \end{pmatrix}. \tag{22}
>\end{gather}
>$$
>The interaxial cosines satisfy $\cos\alpha = \frac{g_{23}}{bc} = \frac{6}{24} = \frac{1}{4}$ ($\alpha \approx 75.52^\circ$), $\cos\beta = \frac{g_{13}}{ac} = \frac{-15}{30} = -\frac{1}{2}$ ($\beta = 120^\circ$), and $\cos\gamma = \frac{g_{12}}{ab} = \frac{10}{20} = \frac{1}{2}$ ($\gamma = 60^\circ$), confirming a genuinely triclinic cell with all three angles distinct from $90^\circ$. Because $a_1, a_2, a_3$ in step 19 have non-zero upper-triangular diagonal entries $5, 2\sqrt{3}, \sqrt{15}$, $\{a_1, a_2, a_3\}$ is linearly independent and hence a basis of $\mathbb{R}^3$; consequently, $g_{ij} x^i x^j = \|x^1 a_1 + x^2 a_2 + x^3 a_3\|_2^2 > 0$ for every $(x^1, x^2, x^3) \neq (0, 0, 0)$, confirming positive definiteness of $G$.
>
>**Step 2: Bond Lengths and Angles via Metric-Tensor Contraction:**
>Applying the matrix-vector product $G x^{\mathrm{lat}}$ to the coordinate vectors in step 20 using step 22 produces:
>$$
>\begin{gather}
>G u^{\mathrm{lat}} = \begin{pmatrix} 25 - 10 - 15 \\ 10 - 16 + 6 \\ -15 - 6 + 36 \end{pmatrix} = \begin{pmatrix} 0 \\ 0 \\ 15 \end{pmatrix}, \qquad G v^{\mathrm{lat}} = \begin{pmatrix} 50 + 10 \\ 20 + 16 \\ -30 + 6 \end{pmatrix} = \begin{pmatrix} 60 \\ 36 \\ -24 \end{pmatrix}, \qquad G z^{\mathrm{lat}} = \begin{pmatrix} 10 - 15 \\ 16 + 6 \\ 6 + 36 \end{pmatrix} = \begin{pmatrix} -5 \\ 22 \\ 42 \end{pmatrix}. \tag{23}
>\end{gather}
>$$
>Contracting $\langle x, y \rangle = g_{ij} x^i y^j = (x^{\mathrm{lat}})^{\mathrm{t}} (G y^{\mathrm{lat}})$ from step 23 yields:
>$$
>\begin{align}
>\|u\|_2^2 &= 1(0) - 1(0) + 1(15) = 15 \implies \|u\|_2 = \sqrt{15}\,\mathrm{\AA}, \nonumber \\[2mm]
>\|v\|_2^2 &= 2(60) + 1(36) + 0(-24) = 156 \implies \|v\|_2 = 2\sqrt{39}\,\mathrm{\AA}, \nonumber \\[2mm]
>\|z\|_2^2 &= 0(-5) + 1(22) + 1(42) = 64 \implies \|z\|_2 = 8\,\mathrm{\AA}, \nonumber \\[2mm]
>\langle u, v \rangle &= 2(0) + 1(0) + 0(15) = 0, \qquad \langle u, z \rangle = 0(0) + 1(0) + 1(15) = 15, \qquad \langle v, z \rangle = 2(-5) + 1(22) = 12. \tag{24}
>\end{align}
>$$
>Step 24 demonstrates that $u$ and $v$ are orthogonal ($\langle u, v \rangle = 0$, giving $\|u - v\|_2 = \sqrt{\|u\|_2^2 + \|v\|_2^2} = \sqrt{171} = 3\sqrt{19}\,\mathrm{\AA}$), whereas the naive Euclidean formula applied to fractional coordinates yields $u^{\mathrm{lat}} \cdot v^{\mathrm{lat}} = 1(2) + (-1)(1) + 1(0) = 1 \neq 0$ and $\|u^{\mathrm{lat}}\|^2 = 3 \neq 15$. Likewise, the true bond angles are $\cos\angle(u, z) = \frac{15}{8\sqrt{15}} = \frac{\sqrt{15}}{8}$ and $\cos\angle(v, z) = \frac{12}{16\sqrt{39}} = \frac{3}{4\sqrt{39}}$.
>
>**Step 3: Cartesian Coordinate Verification:**
>Substituting step 19 into step 20 expresses each displacement in the standard orthonormal basis $\{e_1, e_2, e_3\}$ (Cartesian coordinates per *Definition: Cartesian Coordinates on a Real Inner Product Space*):
>$$
>\begin{gather}
>u = (0,\, 0,\, \sqrt{15}), \qquad v = (12,\, 2\sqrt{3},\, 0), \qquad z = (-1,\, 4\sqrt{3},\, \sqrt{15}). \tag{25}
>\end{gather}
>$$
>Applying $\delta_{ij} x^i y^j$ directly to step 25 gives $\|u\|_2^2 = 15$, $\|v\|_2^2 = 144 + 12 = 156$, $\|z\|_2^2 = 1 + 48 + 15 = 64$, $\langle u, v \rangle = 0$, $\langle u, z \rangle = 15$, and $\langle v, z \rangle = -12 + 24 = 12$, confirming step 24 identically.

>[!example]- Example: Skewed $L, M, S$ Cone Photoreceptor Basis Versus CIE Cartesian Coordinates (Visual Physiology)
>**Premise:** In trichromatic human colorimetry, perceptual light stimuli occupy a three-dimensional real inner product space $V \cong \mathbb{R}^3$ equipped with an orthonormal CIE-style tristimulus basis $\{e_1, e_2, e_3\}$ ($\langle e_i, e_j \rangle = \delta_{ij}$). Due to overlapping spectral absorption curves of the long-, medium-, and short-wavelength ($L, M, S$) cones, the normalized physiological cone basis $\{c_1, c_2, c_3\}$ is skewed relative to $\{e_1, e_2, e_3\}$:
>$$
>\begin{gather}
>c_1 := \left(\frac{4}{5},\; \frac{3}{5},\; 0\right), \qquad c_2 := \left(\frac{3}{5},\; \frac{4}{5},\; 0\right), \qquad c_3 := \left(0,\; \frac{1}{2},\; \frac{\sqrt{3}}{2}\right). \tag{26}
>\end{gather}
>$$
>Consider two chromatic test stimuli given in cone-excitation coordinates $x = x^i c_i$: an opponent red–green signal $u := 5c_1 - 5c_2$ ($u^{\mathrm{cone}} = (5, -5, 0)$) and an achromatic-plus-blue signal $v := 5c_1 + 5c_2 + 2c_3$ ($v^{\mathrm{cone}} = (5, 5, 2)$).
>1. Verify that $\{c_1, c_2, c_3\}$ is a linearly independent basis of $\mathbb{R}^3$ and construct the cone-space metric tensor $G = (g_{ij})$ with $g_{ij} := \langle c_i, c_j \rangle$ via *Proposition: Metric-Tensor Representation of an Inner Product in an Arbitrary Basis*.
>2. Compute $\|u\|_2$, $\|v\|_2$, and $\langle u, v \rangle$ via the metric-tensor contraction $g_{ij} u^i v^j$, demonstrating that ignoring off-diagonal metric terms ($g_{12}, g_{13}, g_{23}$) miscalculates both perceptual amplitudes and orthogonality.
>3. Write the matrix $T := \mathcal{M}(I_{\mathbb{R}^3}, (c_1, c_2, c_3), (e_1, e_2, e_3))$ via *Proposition: Coordinatewise Characterization of Linearity in Arbitrary Bases*, transform $u$ and $v$ into Cartesian coordinates (*Definition: Cartesian Coordinates on a Real Inner Product Space*), and verify exact agreement with the metric-tensor computation.
>
>**Solution:**
>**Step 1: Basis Verification and Cone Metric Tensor $G$:**
>Suppose $\alpha^1 c_1 + \alpha^2 c_2 + \alpha^3 c_3 = (0, 0, 0)$ in step 26. The third coordinate forces $\frac{\sqrt{3}}{2}\alpha^3 = 0$, so $\alpha^3 = 0$. The first two coordinates yield $\frac{4}{5}\alpha^1 + \frac{3}{5}\alpha^2 = 0$ and $\frac{3}{5}\alpha^1 + \frac{4}{5}\alpha^2 = 0$; adding and subtracting gives $\frac{7}{5}(\alpha^1 + \alpha^2) = 0$ and $\frac{1}{5}(\alpha^1 - \alpha^2) = 0$, forcing $\alpha^1 = \alpha^2 = 0$. Because $\dim \mathbb{R}^3 = 3$, $\{c_1, c_2, c_3\}$ is a basis of $\mathbb{R}^3$. Computing $g_{ij} = \langle c_i, c_j \rangle$ from step 26 yields unit diagonals $g_{11} = g_{22} = g_{33} = 1$ and off-diagonal couplings:
>$$
>\begin{gather}
>g_{12} = \frac{12}{25} + \frac{12}{25} = \frac{24}{25}, \qquad g_{13} = \frac{3}{10}, \qquad g_{23} = \frac{4}{10} = \frac{2}{5} \quad \implies \quad G = \begin{pmatrix} 1 & \frac{24}{25} & \frac{3}{10} \\[1.5mm] \frac{24}{25} & 1 & \frac{2}{5} \\[1.5mm] \frac{3}{10} & \frac{2}{5} & 1 \end{pmatrix}. \tag{27}
>\end{gather}
>$$
>
>**Step 2: True Perceptual Norms and Inner Product via $g_{ij}$:**
>Multiplying $G$ from step 27 by $u^{\mathrm{cone}} = (5, -5, 0)^{\mathrm{t}}$ and $v^{\mathrm{cone}} = (5, 5, 2)^{\mathrm{t}}$ gives:
>$$
>\begin{gather}
>G u^{\mathrm{cone}} = \begin{pmatrix} 5 - \frac{24}{5} \\ \frac{24}{5} - 5 \\ \frac{3}{2} - 2 \end{pmatrix} = \begin{pmatrix} \frac{1}{5} \\[1mm] -\frac{1}{5} \\[1mm] -\frac{1}{2} \end{pmatrix}, \qquad G v^{\mathrm{cone}} = \begin{pmatrix} 5 + \frac{24}{5} + \frac{3}{5} \\ \frac{24}{5} + 5 + \frac{4}{5} \\ \frac{3}{2} + 2 + 2 \end{pmatrix} = \begin{pmatrix} \frac{52}{5} \\[1mm] \frac{53}{5} \\[1mm] \frac{11}{2} \end{pmatrix}. \tag{28}
>\end{gather}
>$$
>Contracting $\langle x, y \rangle = g_{ij} x^i y^j = (x^{\mathrm{cone}})^{\mathrm{t}}(G y^{\mathrm{cone}})$ from step 28 produces:
>$$
>\begin{align}
>\|u\|_2^2 &= 5\!\left(\frac{1}{5}\right) - 5\!\left(-\frac{1}{5}\right) + 0 = 2 \implies \|u\|_2 = \sqrt{2}, \nonumber \\[2mm]
>\|v\|_2^2 &= 5\!\left(\frac{52}{5}\right) + 5\!\left(\frac{53}{5}\right) + 2\!\left(\frac{11}{2}\right) = 52 + 53 + 11 = 116 \implies \|v\|_2 = 2\sqrt{29}, \nonumber \\[2mm]
>\langle u, v \rangle &= 5\!\left(\frac{1}{5}\right) + 5\!\left(-\frac{1}{5}\right) + 2\!\left(-\frac{1}{2}\right) = -1. \tag{29}
>\end{align}
>$$
>By contrast, omitting off-diagonal metric entries yields $\sum_{i=1}^3 (u^i)^2 = 50$ (overestimating $\|u\|_2^2$ by a factor of $25$) and $\sum_{i=1}^3 u^i v^i = 25 - 25 + 0 = 0$ (falsely classifying $u$ and $v$ as orthogonal when $\langle u, v \rangle = -1 \neq 0$).
>
>**Step 3: Transformation to CIE Cartesian Coordinates:**
>By *Proposition: Coordinatewise Characterization of Linearity in Arbitrary Bases*, the change-of-basis matrix placing the Cartesian coordinates of $c_1, c_2, c_3$ from step 26 into its columns is:
>$$
>\begin{gather}
>T = \begin{pmatrix} \frac{4}{5} & \frac{3}{5} & 0 \\[1.5mm] \frac{3}{5} & \frac{4}{5} & \frac{1}{2} \\[1.5mm] 0 & 0 & \frac{\sqrt{3}}{2} \end{pmatrix}, \qquad u^{\mathrm{CIE}} = T u^{\mathrm{cone}} = \begin{pmatrix} 1 \\ -1 \\ 0 \end{pmatrix}, \qquad v^{\mathrm{CIE}} = T v^{\mathrm{cone}} = \begin{pmatrix} 7 \\ 8 \\ \sqrt{3} \end{pmatrix}. \tag{30}
>\end{gather}
>$$
>Evaluating the Cartesian diagonal form $\delta_{ij} x^i y^j$ on step 30 gives $\|u\|_2^2 = 1^2 + (-1)^2 + 0^2 = 2$, $\|v\|_2^2 = 7^2 + 8^2 + (\sqrt{3})^2 = 49 + 64 + 3 = 116$, and $\langle u, v \rangle = 1(7) + (-1)(8) + 0(\sqrt{3}) = -1$, matching step 29 exactly (and confirming $G = T^{\mathrm{t}} T$).

---
# Equivalence of All Norms and Operator-Space Completeness

### Topological Equivalence of All Norms on $\mathbb{R}^m$
Although $\mathbb{R}^m$ supports infinitely many distinct norms beyond $\|\cdot\|_1$, $\|\cdot\|_2$, and $\|\cdot\|_\infty$—including anisotropic energy norms and operator-induced norms—finite dimensionality forces every pair of norms on $\mathbb{R}^m$ to agree up to positive multiplicative constants.

$$
\begin{align}
& \textbf{Theorem: Equivalence of All Norms on } \mathbb{R}^m \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ and let } \|\cdot\|_a \text{ and } \|\cdot\|_b \text{ be any two norms on } \mathbb{R}^m \text{ in the sense of} \\[2mm]
& \quad \text{the abstract norm axioms.} \\[3.5mm]
& \qquad \text{1. \textit{Global Bilateral Bound:}} \quad \text{There exist positive constants } c, C > 0 \text{ such that} \\[3.5mm]
& \qquad \qquad c\,\|x\|_a \le \|x\|_b \le C\,\|x\|_a \qquad \text{for all } x \in \mathbb{R}^m. \\[3.5mm]
& \qquad \text{2. \textit{Metric, Topological, and Asymptotic Invariance:}} \quad \text{Every notion defined via norm-induced} \\[2mm]
& \qquad \quad \text{distances—specifically sequence convergence, Cauchy sequences, boundedness, openness, closedness,} \\[2mm]
& \qquad \quad \text{compactness, continuity, uniform continuity, and Landau asymptotic relations } o \text{ and } O \text{—is} \\[2mm]
& \qquad \quad \text{identical across all pairs of norms on } \mathbb{R}^m \text{ and } \mathbb{R}^n \text{ (} n \in \mathbb{N} \text{).}
\end{align}
$$
(see [[Proof of the Equivalence of All Norms on R^m]])

>[!info]+ Remark: Failure of Norm Equivalence in Infinite-Dimensional Spaces
>Finite dimensionality is essential to the equivalence theorem because its proof relies on the Heine–Borel compactness of the unit sphere $S(0; 1) \subset \mathbb{R}^m$ ([[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|Module 7, Chapter 1]]). On the infinite-dimensional vector space $C([0, 1], \mathbb{R})$ of continuous real-valued functions on $[0, 1]$, compare the supremum norm $\|f\|_\infty := \sup_{t \in [0, 1]} |f(t)|$ and the $L^2$-norm $\|f\|_{L^2} := \bigl(\int_0^1 |f(t)|^2\,dt\bigr)^{1/2}$. Although $\|f\|_{L^2} \le \|f\|_\infty$ holds universally, the sequence $f_k(t) := \max(1 - kt, 0) \in C([0, 1], \mathbb{R})$ ($k \in \mathbb{N}$) satisfies $\|f_k\|_\infty = 1$ while $\|f_k\|_{L^2} = (3k)^{-1/2} \to 0$ as $k \to \infty$, violating every bound $\|f\|_\infty \le C\|f\|_{L^2}$. Consequently, infinite-dimensional spaces support genuinely distinct norm topologies.

>[!example]- Example: Hooke's Stiffness Tensor in Einstein Notation and Yield-Norm Equivalence Bounds (Structural Mechanics)
>**Premise:** In linearized isotropic elasticity, principal strains $\varepsilon = (\varepsilon^1, \varepsilon^2, \varepsilon^3) \in \mathbb{R}^3$ (dimensionless, in units of $10^{-3}$) induce principal stresses $\sigma = (\sigma^1, \sigma^2, \sigma^3) \in \mathbb{R}^3$ (in units of $10\,\mathrm{MPa}$) via Hooke's constitutive law $\sigma^i = C^i_j \varepsilon^j$ ($i \in \{1, 2, 3\}$), where the isotropic stiffness matrix with Lamé parameters $\lambda = 3$ and $\mu = 2$ (in units of $10\,\mathrm{GPa}$, so $\lambda + 2\mu = 7$) is:
>$$
>\begin{gather}
>C = (C^i_j) := \begin{pmatrix} 7 & 3 & 3 \\ 3 & 7 & 3 \\ 3 & 3 & 7 \end{pmatrix} \in \mathbb{R}^{3, 3}. \tag{31}
>\end{gather}
>$$
>Twice the stored elastic strain energy defines the energy functional $\|\varepsilon\|_E := \sqrt{\delta_{ik} C^k_j \varepsilon^j \varepsilon^i}$.
>1. Express $\|\varepsilon\|_E^2$ explicitly by completing the quadratic expansion in step 31, prove that $\|\cdot\|_E$ is a norm on $\mathbb{R}^3$, and derive sharp equivalence constants between $\|\varepsilon\|_E$, $\|\varepsilon\|_2$, $\|\varepsilon\|_1$, and $\|\varepsilon\|_\infty$ without invoking spectral diagonalization.
>2. Evaluate the principal stress vector $\sigma^i = C^i_j \varepsilon^j$ and the three canonical norms $\|\sigma\|_\infty$ (maximum principal stress), $\|\sigma\|_2$, and $\|\sigma\|_1$ at the strain state $\varepsilon_0 = (2, -1, 1) \times 10^{-3}$, verifying both *Proposition: Equivalence Inequalities for Euclidean, Max, and Taxicab Norms on $\mathbb{R}^m$* and the strain energy-norm bounds.
>
>**Solution:**
>**Step 1: Einstein Energy Contraction and Sharp Equivalence Bounds:**
>Expanding $\delta_{ik} C^k_j \varepsilon^j \varepsilon^i = \sum_{i=1}^3 \sum_{j=1}^3 C^i_j \varepsilon^j \varepsilon^i$ from step 31 collects diagonal shear terms and cross-coupled volumetric terms:
>$$
>\begin{align}
>\|\varepsilon\|_E^2 &= 7\bigl((\varepsilon^1)^2 + (\varepsilon^2)^2 + (\varepsilon^3)^2\bigr) + 6(\varepsilon^1 \varepsilon^2 + \varepsilon^1 \varepsilon^3 + \varepsilon^2 \varepsilon^3) \nonumber \\[2mm]
>&= 4\bigl((\varepsilon^1)^2 + (\varepsilon^2)^2 + (\varepsilon^3)^2\bigr) + 3(\varepsilon^1 + \varepsilon^2 + \varepsilon^3)^2 = 4\|\varepsilon\|_2^2 + 3(\varepsilon^1 + \varepsilon^2 + \varepsilon^3)^2. \tag{32}
>\end{align}
>$$
>Viewing $C$ via the bilinear pairing $\langle u, v \rangle_C := 4\langle u, v \rangle + 3\bigl(\sum_{i=1}^3 u^i\bigr)\bigl(\sum_{j=1}^3 v^j\bigr)$ for $u = (u^1, u^2, u^3), v = (v^1, v^2, v^3) \in \mathbb{R}^3$—which is symmetric, bilinear, and satisfies $\langle \varepsilon, \varepsilon \rangle_C = 4\|\varepsilon\|_2^2 + 3(\varepsilon^1 + \varepsilon^2 + \varepsilon^3)^2 \ge 4\|\varepsilon\|_2^2 > 0$ for all $\varepsilon \neq 0$—confirms that $\langle \cdot, \cdot \rangle_C$ is an inner product on $\mathbb{R}^3$ ([[Chapter 1 - Inner Products and Norms|Linear Analysis, Module 6]]), and therefore $\|\cdot\|_E = \sqrt{\langle \cdot, \cdot \rangle_C}$ satisfies all norm axioms. Applying Cauchy–Schwarz to $(1, 1, 1)$ and $\varepsilon$ yields $0 \le (\varepsilon^1 + \varepsilon^2 + \varepsilon^3)^2 \le 3\|\varepsilon\|_2^2$. Substituting into step 32 gives:
>$$
>\begin{gather}
>4\|\varepsilon\|_2^2 \le \|\varepsilon\|_E^2 \le (4 + 9)\|\varepsilon\|_2^2 = 13\|\varepsilon\|_2^2 \implies 2\|\varepsilon\|_2 \le \|\varepsilon\|_E \le \sqrt{13}\,\|\varepsilon\|_2. \tag{33}
>\end{gather}
>$$
>Equality on the left of step 33 holds at $\varepsilon = (1, -1, 0)$ and on the right at $\varepsilon = (1, 1, 1)$, proving both constants sharp. Chaining step 33 with *Proposition: Equivalence Inequalities for Euclidean, Max, and Taxicab Norms on $\mathbb{R}^3$* ($\|\varepsilon\|_\infty \le \|\varepsilon\|_2 \le \|\varepsilon\|_1 \le \sqrt{3}\|\varepsilon\|_2 \le 3\|\varepsilon\|_\infty$) yields explicit transitivity bounds realizing *Theorem: Equivalence of All Norms on $\mathbb{R}^3$*:
>$$
>\begin{gather}
>\frac{2}{\sqrt{3}}\,\|\varepsilon\|_1 \le \|\varepsilon\|_E \le \sqrt{13}\,\|\varepsilon\|_1, \qquad 2\|\varepsilon\|_\infty \le \|\varepsilon\|_E \le \sqrt{39}\,\|\varepsilon\|_\infty. \tag{34}
>\end{gather}
>$$
>
>**Step 2: Stress Evaluation and Norm Inequalities at $\varepsilon_0 = (2, -1, 1) \times 10^{-3}$:**
>Contracting $\sigma^i = C^i_j \varepsilon_0^j$ with step 31 (in units of $10\,\mathrm{MPa}$) produces:
>$$
>\begin{gather}
>\sigma^1 = 7(2) + 3(-1) + 3(1) = 14, \qquad \sigma^2 = 3(2) + 7(-1) + 3(1) = 2, \qquad \sigma^3 = 3(2) + 3(-1) + 7(1) = 10, \tag{35}
>\end{gather}
>$$
>so $\sigma = (14, 2, 10) \times 10\,\mathrm{MPa}$ ($\sigma = (140, 20, 100)\,\mathrm{MPa}$). Evaluating the three canonical norms on step 35 (in units of $10\,\mathrm{MPa}$) gives $\|\sigma\|_\infty = 14$, $\|\sigma\|_2 = \sqrt{14^2 + 2^2 + 10^2} = \sqrt{300} = 10\sqrt{3} \approx 17.3205$, and $\|\sigma\|_1 = 14 + 2 + 10 = 26$, satisfying:
>$$
>\begin{gather}
>14 = \|\sigma\|_\infty \le 10\sqrt{3} = \|\sigma\|_2 \le 26 = \|\sigma\|_1 \le 30 = \sqrt{3}\,\|\sigma\|_2 \le 42 = 3\|\sigma\|_\infty. \tag{36}
>\end{gather}
>$$
>Similarly, at $\varepsilon_0 = (2, -1, 1)$ (in $10^{-3}$ units), $\|\varepsilon_0\|_2 = \sqrt{6}$, $\|\varepsilon_0\|_1 = 4$, $\|\varepsilon_0\|_\infty = 2$, and step 32 yields $\|\varepsilon_0\|_E = \sqrt{4(6) + 3(2)^2} = \sqrt{36} = 6$, satisfying $2\sqrt{6} \approx 4.899 \le 6 \le \sqrt{78} \approx 8.832$ in step 33 as well as $\frac{8}{\sqrt{3}} \approx 4.619 \le 6 \le 4\sqrt{13} \approx 14.422$ and $4 \le 6 \le 2\sqrt{39} \approx 12.490$ in step 34.

### Completeness of $\mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$ under the Operator Norm
Because the differential of a multivariate mapping takes values in $\mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$ and iterative arguments (such as contraction mappings in the Implicit and Inverse Function Theorems) form Cauchy sequences of linear operators, the space $\mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$ itself must be complete with respect to the operator norm.

$$
\begin{align}
& \textbf{Proposition: Metric Completeness of } \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n) \textbf{ under the Operator Norm} \\[5mm]
& \quad \text{Let } m, n \in \mathbb{N}, \text{ and equip } \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n) \text{ with the operator norm } \|\cdot\|_{\mathrm{op}} \text{ and its induced metric} \\[2mm]
& \quad d_{\mathrm{op}}(L_1, L_2) := \|L_1 - L_2\|_{\mathrm{op}}. \text{ Then } \bigl(\mathcal{L}(\mathbb{R}^m, \mathbb{R}^n), d_{\mathrm{op}}\bigr) \text{ is a complete metric space: every Cauchy} \\[2mm]
& \quad \text{sequence } \{L_k\}_{k=1}^\infty \text{ in } \bigl(\mathcal{L}(\mathbb{R}^m, \mathbb{R}^n), d_{\mathrm{op}}\bigr) \text{ converges to a unique linear mapping } L \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n), \\[2mm]
& \quad \text{meaning } \lim_{k \to \infty} \|L_k - L\|_{\mathrm{op}} = 0.
\end{align}
$$
(see [[Proof of Completeness of Operator Space under the Operator Norm]])

>[!info]+ Remark: Matrix-Isomorphism Interpretation and Finite-Dimensional Banach Structure
>While a direct Cauchy-sequence argument shows that every operator-norm Cauchy sequence converges pointwise to a linear map and then upgrades convergence to $\|\cdot\|_{\mathrm{op}}$, the completeness of $(\mathcal{L}(\mathbb{R}^m, \mathbb{R}^n), d_{\mathrm{op}})$ also illuminates the finite-dimensional isomorphism $\mathcal{L}(\mathbb{R}^m, \mathbb{R}^n) \cong \mathbb{R}^{n, m} \cong \mathbb{R}^{mn}$ from [[Chapter 3 - Matrices|Linear Analysis, Module 3]] and [[Chapter 4 - Invertibility and Isomorphisms|Linear Analysis, Module 3]]. Under this identification, $\mathbb{R}^{mn}$ is Cauchy complete in the Euclidean norm by [[Chapter 2 - Limits and Continuity of Functions of Several Variables|Module 7, Chapter 2]], and *Theorem: Equivalence of All Norms on $\mathbb{R}^{mn}$* implies that every norm on $\mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$—including $\|\cdot\|_{\mathrm{op}}$—induces a complete metric space, making $(\mathcal{L}(\mathbb{R}^m, \mathbb{R}^n), \|\cdot\|_{\mathrm{op}})$ a finite-dimensional Banach space.
