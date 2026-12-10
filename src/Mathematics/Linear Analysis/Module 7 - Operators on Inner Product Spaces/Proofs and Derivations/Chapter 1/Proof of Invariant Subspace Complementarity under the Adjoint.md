---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$, let $V$ be a nonzero finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product space]] over $\mathbb{F}$ with inner product $\langle \cdot, \cdot \rangle$, let $T \in \mathcal{L}(V)$ be an operator with [[Proof of Linearity of the Adjoint Map|adjoint]] $T^* \in \mathcal{L}(V)$, and let $U$ be a [[Chapter 3 - Subspaces, Sums, and Direct Sums|subspace]] of $V$. Taking $V = \mathbb{R}^2$ with the Euclidean inner product, $T(x_1, x_2) := (x_1 + x_2, 0)$ (so $T^*(y_1, y_2) = (y_1, y_1)$), and $U := \operatorname{span}((1, 0))$ gives $T(1, 0) = (1, 0) \in U$ and $T^*(0, 1) = (0, 0) \in U^\perp = \operatorname{span}((0, 1))$, so $U$ is [[Chapter 1 - Invariant Subspaces|$T$-invariant]] and $U^\perp$ is $T^*$-invariant simultaneously, providing an explicit **Non-Vacuity Witness**.

---
### Forward Direction ($U$ is $T$-invariant $\implies$ $U^\perp$ is $T^*$-invariant)
Suppose $U$ is [[Chapter 1 - Invariant Subspaces|invariant under $T$]], meaning $Tu \in U$ for every $u \in U$. Let $w \in U^\perp$ be arbitrary. For every $u \in U$, the invariance of $U$ under $T$ gives $Tu \in U$, and because $w \in U^\perp$ in the [[Chapter 3 - Orthogonal Complements and Minimization Problems|orthogonal complement]], $\langle Tu, w \rangle = 0_{\mathbb{F}}$. By the defining property of the adjoint $T^*$:
$$
\begin{gather}
\langle u, T^*w \rangle = \langle Tu, w \rangle = 0_{\mathbb{F}} \qquad \forall u \in U. \tag{1}
\end{gather}
Step 1 states that $T^*w$ is orthogonal to every vector $u \in U$, which by definition means $T^*w \in U^\perp$. Because $w \in U^\perp$ was arbitrary, $U^\perp$ is invariant under $T^*$.

---
### Reverse Direction ($U^\perp$ is $T^*$-invariant $\implies$ $U$ is $T$-invariant)
Suppose $U^\perp$ is invariant under $T^*$. Since $U^\perp$ is a [[Proof of Elementary Properties of Orthogonal Complements|subspace of $V$]] and $T^* \in \mathcal{L}(V)$ is a [[Proof of Linearity of the Adjoint Map|linear operator]], applying the forward direction to $T^*$ and $U^\perp$ shows that $(U^\perp)^\perp$ is invariant under $(T^*)^*$:
$$
\begin{gather}
(T^*)^*(v) \in (U^\perp)^\perp \qquad \forall v \in (U^\perp)^\perp. \tag{2}
\end{gather}
Because $U$ is a subspace of the [[Chapter 2 - Finite-Dimensional Vector Spaces|finite-dimensional]] inner product space $V$, $U$ is finite-dimensional, so [[Proof of Double Orthogonal Complement Recovery|double orthogonal complement recovery]] applies and yields $(U^\perp)^\perp = U$. Moreover, the [[Proof of Algebraic Properties of the Adjoint|algebraic properties of the adjoint]] (part (c)) give $(T^*)^* = T$. Substituting both identities into step 2 yields $Tv \in U$ for every $v \in U$, which means $U$ is invariant under $T$.
$$\textbf{Q.E.D.}$$