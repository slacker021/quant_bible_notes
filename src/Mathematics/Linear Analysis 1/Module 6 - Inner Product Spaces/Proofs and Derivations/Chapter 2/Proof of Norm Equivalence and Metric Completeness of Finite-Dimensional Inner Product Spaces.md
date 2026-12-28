---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ be a vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$. In Part 1, $V$ is finite-dimensional with two inner products $\langle \cdot, \cdot \rangle_1$ and $\langle \cdot, \cdot \rangle_2$ inducing norms $\|v\|_1 := \sqrt{\langle v, v \rangle_1}$ and $\|v\|_2 := \sqrt{\langle v, v \rangle_2}$; in Parts 2–4, $V$ is an arbitrary inner product space over $\mathbb{F}$ with inner product $\langle \cdot, \cdot \rangle$, [[Chapter 1 - Inner Products and Norms|induced norm]] $\|v\| := \sqrt{\langle v, v \rangle}$, and distance function $d(u, v) := \|u - v\|$. Taking $V = \mathbb{F}^2$ as a [[Proof of Algebraic Properties of Fn|vector space]] over $\mathbb{F}$ with $\langle (x_1, x_2), (y_1, y_2) \rangle_1 := 4 x_1 \overline{y_1} + 9 x_2 \overline{y_2}$, $\langle \cdot, \cdot \rangle_2$ equal to the Euclidean inner product, and $U := \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}))$—where $\|v\|_1 \le \sqrt{13}\|v\|_2$ for all $v \in \mathbb{F}^2$, $d(u, v) = \|u - v\|_2$ is a complete metric on $\mathbb{F}^2$, and $U$ is closed in $(\mathbb{F}^2, d)$—supplies an explicit non-degenerate **Non-Vacuity Witness** satisfying all four parts simultaneously.

---
### Part 1 (Norm Equivalence Bound for Inner Products in Finite Dimensions)
Assume $V$ is finite-dimensional with $n := \dim V \ge 0$, and let $\langle \cdot, \cdot \rangle_1, \langle \cdot, \cdot \rangle_2$ be inner products on $V$ with corresponding induced norms $\|\cdot\|_1$ and $\|\cdot\|_2$.

- **Boundary Case ($\dim V = 0$):** If $n = 0$, then the basis of $V$ is the empty list $()$, so [[Proof that Span is the Smallest Containing Subspace|the span characterization]] gives $V = \operatorname{span}(()) = \{0_V\}$. Every $v \in V$ equals $0_V$, for which the [[Proof of Elementary Properties of the Induced Norm|elementary properties of the induced norm]] give $\|0_V\|_1 = 0 = 1 \cdot \|0_V\|_2$, so $c := 1 > 0$ satisfies $\|v\|_1 \le c\|v\|_2$ for all $v \in V$.
- **Positive-Dimensional Case ($n \ge 1$):** Fix a $\|\cdot\|_2$-[[Proof of Existence of an Orthonormal Basis in Finite-Dimensional Spaces|orthonormal basis]] $e_1, \dots, e_n$ of $(V, \langle \cdot, \cdot \rangle_2)$. Because $\|e_k\|_2 = 1 \neq 0$, each $e_k \neq 0_V$, so [[Proof of Elementary Properties of the Induced Norm|definiteness]] of $\|\cdot\|_1$ implies $\|e_k\|_1 > 0$ for every $k \in \{1, \dots, n\}$. Define the positive real constant
$$
\begin{gather}
c := \left(\sum_{k=1}^n \|e_k\|_1^2\right)^{1/2} > 0. \tag{1}
\end{gather}
$$
  Let $v \in V$ be arbitrary, and set $a_k := \langle v, e_k \rangle_2 \in \mathbb{F}$ for $k \in \{1, \dots, n\}$. By [[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates|Fourier expansion and Parseval's identity]] in $(V, \langle \cdot, \cdot \rangle_2)$,
$$
\begin{gather}
v = \sum_{k=1}^n a_k e_k \qquad \text{and} \qquad \|v\|_2^2 = \sum_{k=1}^n |a_k|^2. \tag{2}
\end{gather}
$$
  Applying the [[Proof of the Triangle Inequality and Reverse Triangle Inequality|triangle inequality]] (extended to finite sums by induction) and [[Proof of Elementary Properties of the Induced Norm|absolute homogeneity]] for $\|\cdot\|_1$, followed by the [[Proof of the Cauchy-Schwarz Inequality|Cauchy-Schwarz inequality]] in $\mathbb{R}^n$ (with the Euclidean inner product) applied to $(|a_1|, \dots, |a_n|)$ and $(\|e_1\|_1, \dots, \|e_n\|_1)$, and substituting steps 1 and 2 produces
$$
\begin{align}
\|v\|_1 &= \left\|\sum_{k=1}^n a_k e_k\right\|_1 \le \sum_{k=1}^n \|a_k e_k\|_1 = \sum_{k=1}^n |a_k|\,\|e_k\|_1 \nonumber \\[2mm]
&\le \left(\sum_{k=1}^n |a_k|^2\right)^{1/2} \left(\sum_{k=1}^n \|e_k\|_1^2\right)^{1/2} = c\,\|v\|_2. \tag{3}
\end{align}
$$
  (Interchanging the roles of $\langle \cdot, \cdot \rangle_1$ and $\langle \cdot, \cdot \rangle_2$ analogously produces $c' > 0$ with $\|v\|_2 \le c'\|v\|_1$ for all $v \in V$, establishing norm equivalence.)

---
### Part 2 (Verification of the Metric Axioms for $d(u, v) := \|u - v\|$)
Let $(V, \langle \cdot, \cdot \rangle)$ be an arbitrary (not necessarily finite-dimensional) inner product space over $\mathbb{F}$ (including the boundary case $V = \{0_V\}$), and let $u, v, w \in V$ be arbitrary.
1. **Nonnegativity and Definiteness:** By [[Proof of Elementary Properties of the Induced Norm|nonnegativity and definiteness of the induced norm]], $d(u, v) = \|u - v\| \ge 0$, and $d(u, v) = 0$ if and only if $u - v = 0_V$, which by [[Proof of Uniqueness of Additive Identity and Inverses|uniqueness of additive inverses]] is equivalent to $u = v$.
2. **Symmetry:** Because [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary vector space arithmetic]] gives $v - u = (-1_{\mathbb{F}})(u - v)$, [[Proof of Elementary Properties of the Induced Norm|absolute homogeneity of the induced norm]] gives
$$
\begin{gather}
d(v, u) = \|v - u\| = \|(-1_{\mathbb{F}})(u - v)\| = |-1_{\mathbb{F}}|\,\|u - v\| = \|u - v\| = d(u, v). \tag{4}
\end{gather}
$$
3. **Triangle Inequality:** Writing $u - w = (u - v) + (v - w)$ and applying the [[Proof of the Triangle Inequality and Reverse Triangle Inequality|triangle inequality]] yields
$$
\begin{gather}
d(u, w) = \|(u - v) + (v - w)\| \le \|u - v\| + \|v - w\| = d(u, v) + d(v, w). \tag{5}
\end{gather}
$$
Hence $d$ is a metric on $V$.

---
### Part 3 (Completeness of $(V, d)$ When $V$ Is Finite-Dimensional)
Assume $V$ is finite-dimensional with $n := \dim V \ge 0$, and let $(v^{(m)})_{m=1}^\infty$ be a Cauchy sequence in $(V, d)$, so that for every $\varepsilon > 0$ there exists $N \in \mathbb{N}$ satisfying $d(v^{(m)}, v^{(r)}) < \varepsilon$ for all $m, r \ge N$.

- **Boundary Case ($\dim V = 0$):** If $n = 0$, then $V = \{0_V\}$, forcing $v^{(m)} = 0_V$ for every $m \ge 1$. Then $d(v^{(m)}, 0_V) = 0$ for all $m \ge 1$, so $(v^{(m)})$ converges to $0_V \in V$.
- **Positive-Dimensional Case ($n \ge 1$):** Fix an [[Proof of Existence of an Orthonormal Basis in Finite-Dimensional Spaces|orthonormal basis]] $e_1, \dots, e_n$ of $V$, and for each $k \in \{1, \dots, n\}$ and $m \ge 1$ set $a_k^{(m)} := \langle v^{(m)}, e_k \rangle \in \mathbb{F}$. By linearity in the first slot of $\langle \cdot, \cdot \rangle$, the [[Proof of the Cauchy-Schwarz Inequality|Cauchy-Schwarz inequality]], and $\|e_k\| = 1$, every $k \in \{1, \dots, n\}$ and $m, r \ge 1$ satisfy
$$
\begin{gather}
|a_k^{(m)} - a_k^{(r)}| = |\langle v^{(m)} - v^{(r)}, e_k \rangle| \le \|v^{(m)} - v^{(r)}\|\,\|e_k\| = d(v^{(m)}, v^{(r)}). \tag{6}
\end{gather}
$$
  Given $\varepsilon > 0$, choosing $N \in \mathbb{N}$ such that $d(v^{(m)}, v^{(r)}) < \varepsilon$ for all $m, r \ge N$ ensures via step 6 that $|a_k^{(m)} - a_k^{(r)}| < \varepsilon$ for all $m, r \ge N$; hence each scalar sequence $(a_k^{(m)})_{m=1}^\infty$ ($1 \le k \le n$) is Cauchy in $\mathbb{F}$. By [[Proof of the Cauchy Criterion for Sequences|completeness]] of $\mathbb{R}$ when $\mathbb{F} = \mathbb{R}$, or [[Proof of Algebraic and Metric Completeness of C|completeness]] of $\mathbb{C}$ when $\mathbb{F} = \mathbb{C}$, for each $k \in \{1, \dots, n\}$ there exists $a_k \in \mathbb{F}$ such that $\lim_{m \to \infty} |a_k^{(m)} - a_k| = 0$.

  Define $v := \sum_{k=1}^n a_k e_k \in V$. By [[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates|Fourier expansion]], $v^{(m)} = \sum_{k=1}^n a_k^{(m)} e_k$ and $\langle v^{(m)} - v, e_k \rangle = a_k^{(m)} - a_k$ for all $m \ge 1$ and $k \in \{1, \dots, n\}$, whence Parseval's identity yields
$$
\begin{gather}
d(v^{(m)}, v)^2 = \|v^{(m)} - v\|^2 = \sum_{k=1}^n |a_k^{(m)} - a_k|^2. \tag{7}
\end{gather}
$$
  For any $\varepsilon > 0$, choose $N_k \in \mathbb{N}$ for each $k \in \{1, \dots, n\}$ such that $|a_k^{(m)} - a_k| < \frac{\varepsilon}{\sqrt{n}}$ for all $m \ge N_k$, and set $N := \max\{N_1, \dots, N_n\}$. Then every $m \ge N$ satisfies
$$
\begin{gather}
d(v^{(m)}, v)^2 = \sum_{k=1}^n |a_k^{(m)} - a_k|^2 < \sum_{k=1}^n \frac{\varepsilon^2}{n} = \varepsilon^2, \tag{8}
\end{gather}
$$
  so $d(v^{(m)}, v) < \varepsilon$. Thus $(v^{(m)})$ converges to $v \in V$, proving that $(V, d)$ is complete.

---
### Part 4 (Closedness of Finite-Dimensional Subspaces in Arbitrary Inner Product Spaces)
Let $(V, \langle \cdot, \cdot \rangle)$ be an arbitrary (not necessarily finite-dimensional) inner product space over $\mathbb{F}$, and let $U \subseteq V$ be a finite-dimensional subspace of $V$ (including the boundary cases $U = \{0_V\}$ or $V = \{0_V\}$). Because $U$ is [[Chapter 3 - Subspaces, Sums, and Direct Sums|closed under addition and scalar multiplication]] and the inner product axioms restrict directly from $V \times V$ to $U \times U$, $(U, \langle \cdot, \cdot \rangle|_{U \times U})$ is a finite-dimensional inner product space whose induced metric is $d|_{U \times U}$.

Let $(u^{(m)})_{m=1}^\infty$ be any sequence in $U$ that converges in $(V, d)$ to some $v \in V$, meaning $\lim_{m \to \infty} d(u^{(m)}, v) = 0$.
1. **Cauchy Property in $U$:** Given $\varepsilon > 0$, choose $N \in \mathbb{N}$ such that $d(u^{(m)}, v) < \frac{\varepsilon}{2}$ for all $m \ge N$. By Part 2 (symmetry and triangle inequality of $d$), all $m, r \ge N$ satisfy
$$
\begin{gather}
d(u^{(m)}, u^{(r)}) \le d(u^{(m)}, v) + d(v, u^{(r)}) = d(u^{(m)}, v) + d(u^{(r)}, v) < \frac{\varepsilon}{2} + \frac{\varepsilon}{2} = \varepsilon. \tag{9}
\end{gather}
$$
   Thus $(u^{(m)})$ is a Cauchy sequence in $(U, d|_{U \times U})$.
2. **Convergence Within $U$:** Applying Part 3 to the finite-dimensional inner product space $U$ yields a vector $u \in U$ such that $\lim_{m \to \infty} d(u^{(m)}, u) = 0$.
3. **Uniqueness of Metric Limits:** By Part 2, every $m \ge 1$ satisfies
$$
\begin{gather}
0 \le d(u, v) \le d(u, u^{(m)}) + d(u^{(m)}, v) = d(u^{(m)}, u) + d(u^{(m)}, v). \tag{10}
\end{gather}
$$
   For any $\varepsilon > 0$, choosing $m$ sufficiently large so that $d(u^{(m)}, u) < \frac{\varepsilon}{2}$ and $d(u^{(m)}, v) < \frac{\varepsilon}{2}$ gives $0 \le d(u, v) < \varepsilon$. Hence $d(u, v) = 0$, which by Part 2 forces $v = u \in U$.

Because every sequence in $U$ that converges in $(V, d)$ has its limit in $U$, the subspace $U$ is closed in $(V, d)$.
$$\textbf{Q.E.D.}$$
