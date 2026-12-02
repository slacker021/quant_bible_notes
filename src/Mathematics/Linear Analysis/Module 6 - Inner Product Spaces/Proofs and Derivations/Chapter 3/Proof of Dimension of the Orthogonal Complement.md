---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional inner product space over $\mathbb{F}$ with dimension $n := \dim V \ge 0$, unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$ ([[Chapter 1 - Inner Products and Norms]]), and let $U$ be a subspace of $V$ ([[Chapter 3 - Subspaces, Sums, and Direct Sums]], [[Chapter 3 - Orthogonal Complements and Minimization Problems]]). Taking $V = \mathbb{F}^3$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]], $\dim V = 3$) with the Euclidean inner product and $U := \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}, 0_{\mathbb{F}}), (0_{\mathbb{F}}, 1_{\mathbb{F}}, 0_{\mathbb{F}}))$ ($\dim U = 2$)—where $U^\perp = \operatorname{span}((0_{\mathbb{F}}, 0_{\mathbb{F}}, 1_{\mathbb{F}}))$ satisfies $\dim U^\perp = 1 = 3 - 2 = \dim V - \dim U$—supplies an explicit **Non-Vacuity Witness** satisfying all hypotheses.

---
### Boundary Cases ($\dim V = 0$, $\dim U = 0$, and $U = V$)
1. **Zero-Dimensional Ambient Space ($\dim V = 0$):** If $\dim V = 0$, then $V = \{0_V\}$ ([[Proof of Uniqueness of Basis Classification]]), forcing $U = \{0_V\}$. By part (b) of [[Proof of Elementary Properties of Orthogonal Complements]], $U^\perp = \{0_V\}^\perp = V = \{0_V\}$, whence $\dim U^\perp = 0 = 0 - 0 = \dim V - \dim U$.
2. **Zero-Dimensional Subspace ($\dim U = 0$):** For any finite-dimensional $V$, if $\dim U = 0$, then $U = \{0_V\}$ and $U^\perp = V$ by part (b) of [[Proof of Elementary Properties of Orthogonal Complements]], giving $\dim U^\perp = \dim V = \dim V - 0 = \dim V - \dim U$.
3. **Full Space ($U = V$):** If $U = V$, then $U^\perp = V^\perp = \{0_V\}$ by part (c) of [[Proof of Elementary Properties of Orthogonal Complements]], giving $\dim U^\perp = 0 = \dim V - \dim V = \dim V - \dim U$.

---
### General Dimension Calculation
Let $U$ be any subspace of the finite-dimensional inner product space $V$.

1. **Finite-Dimensionality of $U$ and $U^\perp$:** Because $U$ is a subspace of the finite-dimensional space $V$, [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]] guarantees that $U$ is finite-dimensional. Likewise, by part (a) of [[Proof of Elementary Properties of Orthogonal Complements]], $U^\perp$ is a subspace of $V$, so [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]] ensures that $U^\perp$ is also finite-dimensional.
2. **Direct-Sum Decomposition:** Because $U$ is a finite-dimensional subspace of $V$, [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement]] yields:
$$
\begin{gather}
V = U \oplus U^\perp. \tag{1}
\end{gather}
$$
3. **Dimension Identity:** By step 1, $U$ and $U^\perp$ are finite-dimensional subspaces of $V$ whose sum $U + U^\perp$ is the direct sum $V$ in step 1. Applying Proposition 2 of [[Proof of Subadditivity of Dimension and Direct-Sum Equality Criterion]] (with $m = 2$, $V_1 = U$, and $V_2 = U^\perp$) produces:
$$
\begin{gather}
\dim V = \dim(U + U^\perp) = \dim U + \dim U^\perp. \tag{2}
\end{gather}
$$
Subtracting $\dim U$ from both sides of step 2 establishes $\dim U^\perp = \dim V - \dim U$.
$$\textbf{Q.E.D.}$$