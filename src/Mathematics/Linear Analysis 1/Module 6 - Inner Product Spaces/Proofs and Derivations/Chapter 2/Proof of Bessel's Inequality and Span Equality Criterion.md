---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be an arbitrary (not necessarily finite-dimensional) inner product space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$ and [[Chapter 1 - Inner Products and Norms|inner product]] $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$ inducing the norm $\|w\| := \sqrt{\langle w, w \rangle}$, let $e_1, \dots, e_m$ be an [[Chapter 2 - Orthonormal Bases|orthonormal list]] of length $m \ge 0$ in $V$, and let $v \in V$. Taking $V = \mathbb{F}^2$ as a [[Proof of Algebraic Properties of Fn|vector space]] over $\mathbb{F}$ with the [[Chapter 1 - Inner Products and Norms|Euclidean inner product]], $e_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, $v = (1_{\mathbb{F}}, 1_{\mathbb{F}})$ (where $|\langle v, e_1 \rangle|^2 = 1 < 2 = \|v\|^2$ and $v \notin \operatorname{span}(e_1)$), and $v' = (1_{\mathbb{F}}, 0_{\mathbb{F}})$ (where $|\langle v', e_1 \rangle|^2 = 1 = \|v'\|^2$ and $v' \in \operatorname{span}(e_1)$) supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($m = 0$ and $V = \{0_V\}$)
Consider first the empty list $m = 0$, denoted $()$. The empty sum $\sum_{k=1}^0 |\langle v, e_k \rangle|^2$ equals $0$, while [[Proof of Elementary Properties of the Induced Norm|the non-negativity of the induced norm]] gives $\|v\|^2 \ge 0$, establishing Bessel's inequality $0 \le \|v\|^2$. Furthermore, equality $0 = \|v\|^2$ holds if and only if $\|v\| = 0$, which by [[Proof of Elementary Properties of the Induced Norm|definiteness of the induced norm]] holds if and only if $v = 0_V$. Because $\operatorname{span}(()) = \{0_V\}$ by [[Proof that Span is the Smallest Containing Subspace|the empty-list span convention]], equality holds if and only if $v \in \operatorname{span}(())$.

When $V = \{0_V\}$, every vector in $V$ has norm $0 \neq 1$, so the only orthonormal list in $V$ is the empty list $()$, which is covered by the $m = 0$ analysis above (with $v = 0_V$ yielding equality $0 = 0$ and $0_V \in \operatorname{span}(())$). Assume henceforth that $m \ge 1$.

---
### Orthogonal Decomposition and Proof of Bessel's Inequality
Define two vectors $u, w \in V$ by:
$$
\begin{gather}
u := \sum_{k=1}^m \langle v, e_k \rangle e_k, \qquad w := v - u, \tag{1}
\end{gather}
$$
so that $v = u + w$. Fix any index $j \in \{1, \dots, m\}$. Using [[Chapter 1 - Inner Products and Norms|additivity and homogeneity in the first slot]] (giving [[Proof of Elementary Algebraic Properties of an Inner Product|linearity in the first slot]]) together with orthonormality ($\langle e_k, e_j \rangle = 1$ for $k = j$ and $\langle e_k, e_j \rangle = 0_{\mathbb{F}}$ for $k \neq j$) yields:
$$
\begin{align}
\langle w, e_j \rangle &= \left\langle v - \sum_{k=1}^m \langle v, e_k \rangle e_k, \, e_j \right\rangle \\[2mm]
&= \langle v, e_j \rangle - \sum_{k=1}^m \langle v, e_k \rangle \langle e_k, e_j \rangle \\[2mm]
&= \langle v, e_j \rangle - \langle v, e_j \rangle \cdot 1_{\mathbb{F}} = 0_{\mathbb{F}}. \tag{2}
\end{align}
$$
By [[Proof of Elementary Algebraic Properties of an Inner Product|additivity and conjugate homogeneity in the second slot]] and step 2:
$$
\begin{gather}
\langle w, u \rangle = \left\langle w, \sum_{j=1}^m \langle v, e_j \rangle e_j \right\rangle = \sum_{j=1}^m \overline{\langle v, e_j \rangle}\langle w, e_j \rangle = \sum_{j=1}^m \overline{\langle v, e_j \rangle} \cdot 0_{\mathbb{F}} = 0_{\mathbb{F}}. \tag{3}
\end{gather}
$$
Step 3 establishes $w \perp u$, and [[Chapter 1 - Inner Products and Norms|conjugate symmetry]] gives $u \perp w$ as well. Applying [[Proof of the Pythagorean Theorem in Inner Product Spaces|the Pythagorean theorem]] to $v = u + w$, and then applying [[Proof of Norm Characterization of Orthonormal Lists|the norm characterization of orthonormal lists]] to $u = \sum_{k=1}^m \langle v, e_k \rangle e_k$, produces:
$$
\begin{gather}
\|v\|^2 = \|u\|^2 + \|w\|^2 = \sum_{k=1}^m |\langle v, e_k \rangle|^2 + \|w\|^2. \tag{4}
\end{gather}
$$
Because $\|w\| \ge 0$ by [[Proof of Elementary Properties of the Induced Norm|non-negativity of the induced norm]], $\|w\|^2 \ge 0$. Dropping $\|w\|^2$ from step 4 yields Bessel's inequality:
$$
\begin{gather}
\sum_{k=1}^m |\langle v, e_k \rangle|^2 \le \|v\|^2. \tag{5}
\end{gather}
$$

---
### Criterion for Equality in Bessel's Inequality
By step 4, equality holds in step 5 if and only if $\|w\|^2 = 0$, which holds if and only if $\|w\| = 0$. By [[Proof of Elementary Properties of the Induced Norm|definiteness of the induced norm]], $\|w\| = 0$ is equivalent to $w = 0_V$, i.e., to $v = u$.

- **Forward Direction ($\implies$):** If $\sum_{k=1}^m |\langle v, e_k \rangle|^2 = \|v\|^2$, then $w = 0_V$, so $v = u = \sum_{k=1}^m \langle v, e_k \rangle e_k \in \operatorname{span}(e_1, \dots, e_m)$.
- **Converse Direction ($\impliedby$):** Conversely, suppose $v \in \operatorname{span}(e_1, \dots, e_m)$. Then there exist scalars $a_1, \dots, a_m \in \mathbb{F}$ such that $v = \sum_{k=1}^m a_k e_k$. For every $j \in \{1, \dots, m\}$, linearity in the first slot and orthonormality yield:
$$
\begin{gather}
\langle v, e_j \rangle = \left\langle \sum_{k=1}^m a_k e_k, \, e_j \right\rangle = \sum_{k=1}^m a_k \langle e_k, e_j \rangle = a_j. \tag{6}
\end{gather}
$$
  Substituting step 6 into step 1 gives $u = \sum_{j=1}^m a_j e_j = v$, whence $w = v - u = 0_V$, $\|w\|^2 = 0$, and step 4 reduces to $\sum_{k=1}^m |\langle v, e_k \rangle|^2 = \|v\|^2$.
$$\textbf{Q.E.D.}$$