---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be an arbitrary (not necessarily finite-dimensional) inner product space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$ ([[Chapter 1 - Inner Products and Norms]]), and let $U$ be a finite-dimensional subspace of $V$ ([[Chapter 3 - Subspaces, Sums, and Direct Sums]], [[Chapter 3 - Orthogonal Complements and Minimization Problems]]). Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with the Euclidean inner product ([[Chapter 1 - Inner Products and Norms]]) and $U := \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}))$—for which $U^\perp = \operatorname{span}((0_{\mathbb{F}}, 1_{\mathbb{F}}))$ and every $(z_1, z_2) \in \mathbb{F}^2$ admits the unique decomposition $(z_1, z_2) = (z_1, 0_{\mathbb{F}}) + (0_{\mathbb{F}}, z_2)$ with $(z_1, 0_{\mathbb{F}}) \in U$ and $(0_{\mathbb{F}}, z_2) \in U^\perp$—supplies an explicit **Non-Vacuity Witness** satisfying all hypotheses.

By part (a) of [[Proof of Elementary Properties of Orthogonal Complements]], $U^\perp$ is a subspace of $V$, so the sum $U + U^\perp$ and direct sum $U \oplus U^\perp$ are well-defined ([[Chapter 3 - Subspaces, Sums, and Direct Sums]]).

---
### Boundary Case ($\dim U = 0$, $U = \{0_V\}$)
Suppose $\dim U = 0$. By [[Proof of Uniqueness of Basis Classification]], $U = \{0_V\}$, and by part (b) of [[Proof of Elementary Properties of Orthogonal Complements]], $U^\perp = \{0_V\}^\perp = V$. Consequently:
- Every $v \in V$ satisfies $v = 0_V + v$ with $0_V \in U$ and $v \in U^\perp$, while $U + U^\perp \subseteq V$ ([[Proof that Sum of Subspaces is the Smallest Containing Subspace]]), so $V = U + U^\perp$.
- Moreover, $U \cap U^\perp = \{0_V\} \cap V = \{0_V\}$.

By [[Proof of Intersection Criterion for Direct Sums of Two Subspaces]], $V = \{0_V\} \oplus V = U \oplus U^\perp$. (This argument covers the zero-dimensional ambient space $V = \{0_V\}$ as well.) Assume henceforth that $m := \dim U \ge 1$.

---
### General Case ($\dim U = m \ge 1$)
1. **Existence of an Orthonormal Basis of $U$:** Equipped with the restriction of $\langle \cdot, \cdot \rangle$ to $U \times U$, the subspace $U$ is an $m$-dimensional inner product space over $\mathbb{F}$ ([[Chapter 1 - Inner Products and Norms]]). By [[Proof of Existence of an Orthonormal Basis in Finite-Dimensional Spaces]], $U$ possesses an orthonormal basis $e_1, \dots, e_m$.
2. **Decomposition $V = U + U^\perp$:** Because $U$ and $U^\perp$ are subspaces of $V$, [[Proof that Sum of Subspaces is the Smallest Containing Subspace]] gives $U + U^\perp \subseteq V$. To prove the reverse inclusion, let $v \in V$ be arbitrary, and define vectors $u, w \in V$ by:
$$
\begin{gather}
u := \sum_{k=1}^m \langle v, e_k \rangle e_k, \qquad w := v - u = v - \sum_{k=1}^m \langle v, e_k \rangle e_k. \tag{1}
\end{gather}
$$
   By construction in step 1, $v = u + w$, and because each $e_k \in U$ while $U$ is a subspace of $V$, $u \in \operatorname{span}(e_1, \dots, e_m) = U$ ([[Proof that Span is the Smallest Containing Subspace]]). Next, fix an arbitrary index $j \in \{1, \dots, m\}$. Applying additivity and homogeneity in the first slot ([[Chapter 1 - Inner Products and Norms]], [[Proof of Elementary Algebraic Properties of an Inner Product]]) together with the orthonormality relations $\langle e_k, e_j \rangle = 1_{\mathbb{F}}$ when $k = j$ and $\langle e_k, e_j \rangle = 0_{\mathbb{F}}$ when $k \neq j$ ([[Chapter 2 - Orthonormal Bases]]) yields:
$$
\begin{align}
\langle w, e_j \rangle &= \left\langle v - \sum_{k=1}^m \langle v, e_k \rangle e_k,\, e_j \right\rangle \\[2mm]
&= \langle v, e_j \rangle - \sum_{k=1}^m \langle v, e_k \rangle \langle e_k, e_j \rangle \\[2mm]
&= \langle v, e_j \rangle - \langle v, e_j \rangle \cdot 1_{\mathbb{F}} = 0_{\mathbb{F}}. \tag{2}
\end{align}
$$
   By conjugate symmetry of the inner product ([[Chapter 1 - Inner Products and Norms]]), step 2 gives $\langle e_j, w \rangle = \overline{\langle w, e_j \rangle} = \overline{0_{\mathbb{F}}} = 0_{\mathbb{F}}$ for every $j \in \{1, \dots, m\}$, so $w \in \{e_1, \dots, e_m\}^\perp$. Applying part (f) of [[Proof of Elementary Properties of Orthogonal Complements]] gives:
$$
\begin{gather}
\{e_1, \dots, e_m\}^\perp = (\operatorname{span}(e_1, \dots, e_m))^\perp = U^\perp, \tag{3}
\end{gather}
$$
   whence $w \in U^\perp$. Therefore $v = u + w \in U + U^\perp$. Because $v \in V$ was arbitrary, $V = U + U^\perp$.
3. **Intersection Criterion and Direct Sum:** Because both $U$ and $U^\perp$ are subspaces of $V$, [[Proof of the Subspace Criterion]] ensures $0_V \in U$ and $0_V \in U^\perp$, so $\{0_V\} \subseteq U \cap U^\perp$. Combining this inclusion with part (d) of [[Proof of Elementary Properties of Orthogonal Complements]] ($U \cap U^\perp \subseteq \{0_V\}$) gives $U \cap U^\perp = \{0_V\}$. Because $U$ and $U^\perp$ are subspaces of $V$ satisfying $V = U + U^\perp$ and $U \cap U^\perp = \{0_V\}$, [[Proof of Intersection Criterion for Direct Sums of Two Subspaces]] establishes that $V = U \oplus U^\perp$.
$$\textbf{Q.E.D.}$$