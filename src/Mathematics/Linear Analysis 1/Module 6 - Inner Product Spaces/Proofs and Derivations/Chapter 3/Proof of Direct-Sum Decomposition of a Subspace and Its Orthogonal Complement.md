---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be an arbitrary (not necessarily finite-dimensional) inner product space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$ and [[Chapter 1 - Inner Products and Norms|inner product]] $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$, and let $U$ be a finite-dimensional [[Chapter 3 - Subspaces, Sums, and Direct Sums|subspace]] of $V$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ (a vector space by the [[Proof of Algebraic Properties of Fn|algebraic properties of coordinate spaces]]) with the [[Chapter 1 - Inner Products and Norms|Euclidean inner product]] and $U := \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}))$—for which $U^\perp = \operatorname{span}((0_{\mathbb{F}}, 1_{\mathbb{F}}))$ and every $(z_1, z_2) \in \mathbb{F}^2$ admits the unique decomposition $(z_1, z_2) = (z_1, 0_{\mathbb{F}}) + (0_{\mathbb{F}}, z_2)$ with $(z_1, 0_{\mathbb{F}}) \in U$ and $(0_{\mathbb{F}}, z_2) \in U^\perp$—supplies an explicit **Non-Vacuity Witness** satisfying all hypotheses.

By part (a) of the [[Proof of Elementary Properties of Orthogonal Complements|elementary properties of orthogonal complements]], $U^\perp$ is a subspace of $V$, so the [[Chapter 3 - Subspaces, Sums, and Direct Sums|sum and direct sum]] $U + U^\perp$ and $U \oplus U^\perp$ are well-defined.

---
### Boundary Case ($\dim U = 0$, $U = \{0_V\}$)
Suppose $\dim U = 0$. By the [[Chapter 3 - Dimension|definition of dimension]] (together with [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]]), $U$ admits a basis of length $0$—necessarily the empty list $()$—so [[Proof that Span is the Smallest Containing Subspace|the span of the empty list]] yields $U = \operatorname{span}(()) = \{0_V\}$, and by part (b) of the [[Proof of Elementary Properties of Orthogonal Complements|elementary properties of orthogonal complements]], $U^\perp = \{0_V\}^\perp = V$. Consequently:
- Every $v \in V$ satisfies $v = 0_V + v$ with $0_V \in U$ and $v \in U^\perp$, while the [[Proof that Sum of Subspaces is the Smallest Containing Subspace|smallest containing subspace property of sums]] gives $U + U^\perp \subseteq V$, so $V = U + U^\perp$.
- Moreover, $U \cap U^\perp = \{0_V\} \cap V = \{0_V\}$.

By the [[Proof of Intersection Criterion for Direct Sums of Two Subspaces|intersection criterion for direct sums]], $V = \{0_V\} \oplus V = U \oplus U^\perp$. (This argument covers the zero-dimensional ambient space $V = \{0_V\}$ as well.) Assume henceforth that $m := \dim U \ge 1$.

---
### General Case ($\dim U = m \ge 1$)
1. **Existence of an Orthonormal Basis of $U$:** Equipped with the restriction of $\langle \cdot, \cdot \rangle$ to $U \times U$, the subspace $U$ is an $m$-dimensional [[Chapter 1 - Inner Products and Norms|inner product space]] over $\mathbb{F}$. By the [[Proof of Existence of an Orthonormal Basis in Finite-Dimensional Spaces|existence of orthonormal bases in finite-dimensional spaces]], $U$ possesses an orthonormal basis $e_1, \dots, e_m$.
2. **Decomposition $V = U + U^\perp$:** Because $U$ and $U^\perp$ are subspaces of $V$, the [[Proof that Sum of Subspaces is the Smallest Containing Subspace|smallest containing subspace property of sums]] gives $U + U^\perp \subseteq V$. To prove the reverse inclusion, let $v \in V$ be arbitrary, and define vectors $u, w \in V$ by:
$$
\begin{gather}
u := \sum_{k=1}^m \langle v, e_k \rangle e_k, \qquad w := v - u = v - \sum_{k=1}^m \langle v, e_k \rangle e_k. \tag{1}
\end{gather}
$$
   By construction in step 1, $v = u + w$, and because $e_1, \dots, e_m$ is a basis of $U$ and each $\langle v, e_k \rangle \in \mathbb{F}$, $u \in \operatorname{span}(e_1, \dots, e_m) = U$ by the [[Proof that Span is the Smallest Containing Subspace|definition of span]]. Next, fix an arbitrary index $j \in \{1, \dots, m\}$. Applying [[Chapter 1 - Inner Products and Norms|additivity and homogeneity in the first slot]] (equivalently, linearity of $x \mapsto \langle x, e_j \rangle$ by part (a) of the [[Proof of Elementary Algebraic Properties of an Inner Product|elementary algebraic properties of an inner product]]) together with the [[Chapter 2 - Orthonormal Bases|orthonormality relations]] $\langle e_k, e_j \rangle = 1_{\mathbb{F}}$ when $k = j$ and $\langle e_k, e_j \rangle = 0_{\mathbb{F}}$ when $k \neq j$ yields:
$$
\begin{align}
\langle w, e_j \rangle &= \left\langle v - \sum_{k=1}^m \langle v, e_k \rangle e_k,\, e_j \right\rangle \\[2mm]
&= \langle v, e_j \rangle - \sum_{k=1}^m \langle v, e_k \rangle \langle e_k, e_j \rangle \\[2mm]
&= \langle v, e_j \rangle - \langle v, e_j \rangle \cdot 1_{\mathbb{F}} = 0_{\mathbb{F}}. \tag{2}
\end{align}
$$
   By [[Chapter 1 - Inner Products and Norms|conjugate symmetry]] of the inner product, step 2 gives $\langle e_j, w \rangle = \overline{\langle w, e_j \rangle} = \overline{0_{\mathbb{F}}} = 0_{\mathbb{F}}$ for every $j \in \{1, \dots, m\}$, so $w \in \{e_1, \dots, e_m\}^\perp$. Applying part (f) of the [[Proof of Elementary Properties of Orthogonal Complements|elementary properties of orthogonal complements]] gives:
$$
\begin{gather}
\{e_1, \dots, e_m\}^\perp = (\operatorname{span}(e_1, \dots, e_m))^\perp = U^\perp, \tag{3}
\end{gather}
$$
   whence $w \in U^\perp$. Therefore $v = u + w \in U + U^\perp$. Because $v \in V$ was arbitrary, $V = U + U^\perp$.
3. **Intersection Criterion and Direct Sum:** Because both $U$ and $U^\perp$ are subspaces of $V$, the [[Proof of the Subspace Criterion|subspace criterion]] ensures $0_V \in U$ and $0_V \in U^\perp$, so $\{0_V\} \subseteq U \cap U^\perp$. Combining this inclusion with part (d) of the [[Proof of Elementary Properties of Orthogonal Complements|elementary properties of orthogonal complements]] ($U \cap U^\perp \subseteq \{0_V\}$) gives $U \cap U^\perp = \{0_V\}$. Because $U$ and $U^\perp$ are subspaces of $V$ satisfying $V = U + U^\perp$ and $U \cap U^\perp = \{0_V\}$, the [[Proof of Intersection Criterion for Direct Sums of Two Subspaces|intersection criterion for direct sums]] establishes that $V = U \oplus U^\perp$.
$$\textbf{Q.E.D.}$$