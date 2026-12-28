---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product space]] over $\mathbb{F}$ with dimension $n := \dim V \ge 0$, [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$, and let $U$ be a [[Chapter 3 - Subspaces, Sums, and Direct Sums|subspace]] of $V$ (with [[Chapter 3 - Orthogonal Complements and Minimization Problems|orthogonal complement]] $U^\perp$). Taking $V = \mathbb{F}^3$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn|a finite-dimensional vector space]] with $\dim V = 3$) with the Euclidean inner product and $U := \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}, 0_{\mathbb{F}}), (0_{\mathbb{F}}, 1_{\mathbb{F}}, 0_{\mathbb{F}}))$ ($\dim U = 2$)—where $U^\perp = \operatorname{span}((0_{\mathbb{F}}, 0_{\mathbb{F}}, 1_{\mathbb{F}}))$ satisfies $\dim U^\perp = 1 = 3 - 2 = \dim V - \dim U$—supplies an explicit **Non-Vacuity Witness** satisfying all hypotheses.

---
### Boundary Cases ($\dim V = 0$, $\dim U = 0$, and $U = V$)
1. **Zero-Dimensional Ambient Space ($\dim V = 0$):** If $\dim V = 0$, then the empty list $()$ is a basis of $V$, so [[Proof that Span is the Smallest Containing Subspace|the span of the empty list]] yields $V = \operatorname{span}(()) = \{0_V\}$, forcing $U = \{0_V\}$ and $\dim U = 0$. By [[Proof of Elementary Properties of Orthogonal Complements|the orthogonal complement of the zero subspace]], $U^\perp = \{0_V\}^\perp = V = \{0_V\}$, whence $\dim U^\perp = 0 = 0 - 0 = \dim V - \dim U$.
2. **Zero-Dimensional Subspace ($\dim U = 0$):** For any finite-dimensional $V$, if $\dim U = 0$, then $U = \{0_V\}$ and [[Proof of Elementary Properties of Orthogonal Complements|the orthogonal complement of the zero subspace]] gives $U^\perp = V$, yielding $\dim U^\perp = \dim V = \dim V - 0 = \dim V - \dim U$.
3. **Full Space ($U = V$):** If $U = V$, then [[Proof of Elementary Properties of Orthogonal Complements|the orthogonal complement of the full space]] gives $U^\perp = V^\perp = \{0_V\}$, yielding $\dim U^\perp = 0 = \dim V - \dim V = \dim V - \dim U$.

---
### General Dimension Calculation
Let $U$ be any subspace of the finite-dimensional inner product space $V$.

1. **Finite-Dimensionality of $U$ and $U^\perp$:** Because $U$ is a subspace of the finite-dimensional space $V$, [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|every subspace of a finite-dimensional vector space is finite-dimensional]], so $U$ is finite-dimensional. Likewise, by [[Proof of Elementary Properties of Orthogonal Complements|the subspace property of orthogonal complements]], $U^\perp$ is a subspace of $V$, and therefore $U^\perp$ is also finite-dimensional.
2. **Direct-Sum Decomposition:** Because $U$ is a finite-dimensional subspace of $V$, [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement|the direct-sum decomposition of a subspace and its orthogonal complement]] yields:
$$
\begin{gather}
V = U \oplus U^\perp. \tag{1}
\end{gather}
$$
3. **Dimension Identity:** By item 1 above, $U$ and $U^\perp$ are finite-dimensional subspaces of $V$ whose sum $U + U^\perp$ is the direct sum $V$ in step 1. Applying [[Proof of Subadditivity of Dimension and Direct-Sum Equality Criterion|the direct-sum dimension equality criterion]] (with $m = 2$, $V_1 = U$, and $V_2 = U^\perp$) produces:
$$
\begin{gather}
\dim V = \dim(U + U^\perp) = \dim U + \dim U^\perp. \tag{2}
\end{gather}
$$
Subtracting $\dim U$ from both sides of step 2 establishes $\dim U^\perp = \dim V - \dim U$.
$$\textbf{Q.E.D.}$$