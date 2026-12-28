---
dg-publish: true
---
Let $V$ be a finite-dimensional [[Chapter 1 - Scalar Fields and Coordinate Spaces|complex]] inner product space ($\mathbb{F} = \mathbb{C}$) with dimension $n := \dim V \ge 0$, [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, [[Chapter 1 - Inner Products and Norms|inner product]] $\langle \cdot, \cdot \rangle$, and induced norm $\|\cdot\|$, and let $\mathcal{E} \subseteq \mathcal{L}(V)$ be an arbitrary (possibly empty or infinite) pairwise commuting family of [[Chapter 1 - Vector Space of Linear Maps|linear operators]] on $V$, meaning $ST = TS$ for all $S, T \in \mathcal{E}$. Taking $V = \mathbb{C}^2$ over $\mathbb{C}$ with its [[Proof of Algebraic Properties of Fn|coordinate-space structure]] and the Euclidean inner product, standard orthonormal basis $(e_1, e_2)$, $S(z_1, z_2) := (2z_1 + z_2, 2z_2)$, $T(z_1, z_2) := (z_1 + 3z_2, z_2)$, and $\mathcal{E} := \{S, T\}$—where $ST(z_1, z_2) = (2z_1 + 7z_2, 2z_2) = TS(z_1, z_2)$ and both $\mathcal{M}\big(S, (e_1, e_2)\big) = \begin{pmatrix} 2 & 1 \\ 0 & 2 \end{pmatrix}$ and $\mathcal{M}\big(T, (e_1, e_2)\big) = \begin{pmatrix} 1 & 3 \\ 0 & 1 \end{pmatrix}$ are upper triangular—supplies an explicit non-degenerate **Non-Vacuity Witness** satisfying all hypotheses.

---
### Boundary Cases ($\dim V = 0$ or $\mathcal{E} = \emptyset$)
1. **Zero-Dimensional Space ($\dim V = 0$):** Here $V = \operatorname{span}(()) = \{0_V\}$ (by the [[Chapter 3 - Dimension|definition of dimension]] and [[Proof that Span is the Smallest Containing Subspace|the span of the empty list]]). With respect to the [[Chapter 2 - Orthonormal Bases|empty orthonormal basis]] $()$ of $\{0_V\}$, every $T \in \mathcal{E}$ has the empty $0$-by-$0$ matrix, which is vacuously [[Chapter 3 - Upper-Triangular Matrices|upper triangular]].
2. **Empty Family in Positive Dimension ($\dim V = n \ge 1$ and $\mathcal{E} = \emptyset$):** By [[Proof of Existence of an Orthonormal Basis in Finite-Dimensional Spaces|the existence of an orthonormal basis in finite-dimensional spaces]], $V$ possesses an orthonormal basis, with respect to which every operator $T \in \emptyset$ vacuously has an upper-triangular matrix.

Assume henceforth that $n := \dim V \ge 1$ and $\mathcal{E} \neq \emptyset$.

---
### Orthonormalization of a Simultaneous Triangularizing Flag ($n \ge 1$, $\mathcal{E} \neq \emptyset$)
1. By [[Proof of Simultaneous Upper-Triangularizability over C|simultaneous upper-triangularizability]] over $\mathbb{C}$, there exists a basis $v_1, \dots, v_n$ of $V$ with respect to which [[Chapter 3 - Matrices|the matrix]] $\mathcal{M}\big(T, (v_1, \dots, v_n)\big)$ is upper triangular for every $T \in \mathcal{E}$.
2. Applying [[Proof of Equivalent Flag Conditions for Upper-Triangular Matrices|the equivalent flag conditions for upper-triangular matrices]] to each operator $T \in \mathcal{E}$ and the basis $v_1, \dots, v_n$ shows that for every $T \in \mathcal{E}$ and every $k \in \{1, \dots, n\}$,
$$
\begin{gather}
\operatorname{span}(v_1, \dots, v_k) \text{ is invariant under } T. \tag{1}
\end{gather}
$$
3. Because $v_1, \dots, v_n$ is a basis of $V$, it is [[Chapter 2 - Bases|linearly independent]] in $V$. Applying [[Proof of the Gram-Schmidt Procedure|the Gram-Schmidt procedure]] to $v_1, \dots, v_n$ yields an orthonormal list $e_1, \dots, e_n$ in $V$ satisfying
$$
\begin{gather}
\operatorname{span}(e_1, \dots, e_k) = \operatorname{span}(v_1, \dots, v_k) \qquad \text{for every } k \in \{1, \dots, n\}. \tag{2}
\end{gather}
$$
4. Because $e_1, \dots, e_n$ is an orthonormal list of length $n = \dim V$, the fact that [[Proof of Full-Length Orthonormal Lists Are Orthonormal Bases|full-length orthonormal lists are orthonormal bases]] establishes that $e_1, \dots, e_n$ is an orthonormal basis of $V$.
5. Combining step 1 and step 2 shows that $\operatorname{span}(e_1, \dots, e_k)$ is invariant under every $T \in \mathcal{E}$ for each $k \in \{1, \dots, n\}$. Applying [[Proof of Equivalent Flag Conditions for Upper-Triangular Matrices|the equivalent flag conditions for upper-triangular matrices]] to the basis $e_1, \dots, e_n$ and each $T \in \mathcal{E}$ proves that $\mathcal{M}\big(T, (e_1, \dots, e_n)\big)$ is upper triangular for every $T \in \mathcal{E}$.
$$\textbf{Q.E.D.}$$
