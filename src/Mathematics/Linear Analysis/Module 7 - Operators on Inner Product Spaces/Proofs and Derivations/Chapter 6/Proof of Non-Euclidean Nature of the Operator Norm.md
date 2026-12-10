---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], and let $V$ and $W$ be finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product spaces]] over $\mathbb{F}$ with inner products $\langle \cdot, \cdot \rangle_V$ and $\langle \cdot, \cdot \rangle_W$ and induced norms $\|\cdot\|_V$ and $\|\cdot\|_W$, satisfying $\dim V > 1$ and $\dim W > 1$. Taking $V = W = \mathbb{R}^2$ ($\dim V = \dim W = 2 > 1$) with the [[Proof of Algebraic Properties of Fn|Euclidean inner product]] and the rank-one orthogonal projections $S(x_1, x_2) := (x_1, 0)$ and $T(x_1, x_2) := (0, x_2)$—for which $\|S\|_{\mathrm{op}} = \|T\|_{\mathrm{op}} = 1$, $\|S + T\|_{\mathrm{op}} = \|I_{\mathbb{R}^2}\|_{\mathrm{op}} = 1$, and $\|S - T\|_{\mathrm{op}} = 1$, giving $\|S + T\|_{\mathrm{op}}^2 + \|S - T\|_{\mathrm{op}}^2 = 2 \neq 4 = 2(\|S\|_{\mathrm{op}}^2 + \|T\|_{\mathrm{op}}^2)$—supplies an explicit non-degenerate **Non-Vacuity Witness** satisfying all hypotheses.

---
### Contradiction via the Parallelogram Equality
Suppose, for the sake of contradiction, that there exists an inner product $\langle \cdot, \cdot \rangle_{\mathcal{L}}$ on the [[Chapter 1 - Vector Space of Linear Maps|vector space]] $\mathcal{L}(V, W)$ such that:
$$
\|A\|_{\mathrm{op}} = \sqrt{\langle A, A \rangle_{\mathcal{L}}} \qquad (\forall A \in \mathcal{L}(V, W)).
$$
Then $(\mathcal{L}(V, W), \langle \cdot, \cdot \rangle_{\mathcal{L}})$ is an inner product space whose induced norm is $\|\cdot\|_{\mathrm{op}}$. By the [[Proof of the Parallelogram Equality and Apollonius Identity|parallelogram equality]], every pair $S, T \in \mathcal{L}(V, W)$ must satisfy:
$$
\begin{gather}
\|S + T\|_{\mathrm{op}}^2 + \|S - T\|_{\mathrm{op}}^2 = 2\left(\|S\|_{\mathrm{op}}^2 + \|T\|_{\mathrm{op}}^2\right). \tag{1}
\end{gather}
$$

Because $\dim V \ge 2$ and $\dim W \ge 2$, the [[Proof of Existence of an Orthonormal Basis in Finite-Dimensional Spaces|existence of an orthonormal basis in finite-dimensional spaces]] guarantees the existence of an orthonormal basis of $V$ and an orthonormal basis of $W$. Selecting the first two vectors from each basis yields orthonormal lists $(e_1, e_2)$ in $V$ and $(f_1, f_2)$ in $W$. Define maps $S, T : V \to W$ by:
$$
Sv := \langle v, e_1 \rangle_V f_1, \qquad Tv := \langle v, e_2 \rangle_V f_2 \qquad (\forall v \in V).
$$
By [[Proof of Elementary Algebraic Properties of an Inner Product|additivity and homogeneity in the first slot]] of $\langle \cdot, \cdot \rangle_V$, $S$ and $T$ are linear maps, so $S, T \in \mathcal{L}(V, W)$.

For any $v \in V$ with $\|v\|_V \le 1$, applying [[Proof of Elementary Properties of the Induced Norm|elementary properties of the induced norm]], the [[Proof of the Cauchy-Schwarz Inequality|Cauchy–Schwarz inequality]], and $\|e_1\|_V = \|f_1\|_W = 1$ gives:
$$
\|Sv\|_W = \left|\langle v, e_1 \rangle_V\right| \|f_1\|_W = \left|\langle v, e_1 \rangle_V\right| \le \|v\|_V \|e_1\|_V \le 1.
$$
Because $\|e_1\|_V = 1 \le 1$ and $\|S e_1\|_W = \|\langle e_1, e_1 \rangle_V f_1\|_W = \|f_1\|_W = 1$, it follows that $\|S\|_{\mathrm{op}} = 1$. By the same argument with $e_2$ and $f_2$, $\|T\|_{\mathrm{op}} = 1$.

Next, for any $v \in V$ with $\|v\|_V \le 1$, because $(f_1, f_2)$ is an orthonormal list in $W$, the [[Proof of the Pythagorean Theorem in Inner Product Spaces|Pythagorean theorem]] (or the [[Proof of Norm Characterization of Orthonormal Lists|norm characterization of orthonormal lists]]) and [[Proof of Bessel's Inequality and Span Equality Criterion|Bessel's inequality]] applied to the orthonormal list $(e_1, e_2)$ in $V$ yield:
$$
\|(S \pm T)v\|_W^2 = \left\|\langle v, e_1 \rangle_V f_1 \pm \langle v, e_2 \rangle_V f_2\right\|_W^2 = \left|\langle v, e_1 \rangle_V\right|^2 + \left|\langle v, e_2 \rangle_V\right|^2 \le \|v\|_V^2 \le 1.
$$
Taking nonnegative square roots gives $\|(S \pm T)v\|_W \le 1$ for all $v \in V$ with $\|v\|_V \le 1$. Furthermore, since $\langle e_1, e_2 \rangle_V = 0_{\mathbb{F}}$ and $\|e_1\|_V = 1 \le 1$,
$$
\|(S \pm T)e_1\|_W = \|f_1 \pm 0_W\|_W = \|f_1\|_W = 1,
$$
which shows that $\|S + T\|_{\mathrm{op}} = 1$ and $\|S - T\|_{\mathrm{op}} = 1$.

Substituting $\|S\|_{\mathrm{op}} = \|T\|_{\mathrm{op}} = \|S + T\|_{\mathrm{op}} = \|S - T\|_{\mathrm{op}} = 1$ into step 1 yields:
$$
1^2 + 1^2 = 2(1^2 + 1^2), \quad \text{that is, } 2 = 4,
$$
a contradiction. Consequently, no inner product on $\mathcal{L}(V, W)$ induces the operator norm $\|\cdot\|_{\mathrm{op}}$.
$$\textbf{Q.E.D.}$$