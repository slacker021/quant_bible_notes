---
dg-publish: true
---
Let $V$ be a finite-dimensional complex vector space with $n := \dim V \ge 0$ and additive identity $0_V \in V$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]], [[Proof of Uniqueness of Additive Identity and Inverses]]), and let $S, T \in \mathcal{L}(V)$ be commuting linear operators ($ST = TS$; [[Chapter 1 - Vector Space of Linear Maps]]) such that $S$ is diagonalizable ([[Chapter 4 - Diagonalizable Operators]]). Taking $V = \mathbb{C}^3$ over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $S(z_1, z_2, z_3) := (2z_1, 2z_2, 5z_3)$ and $T(z_1, z_2, z_3) := (3z_1 + z_2, 3z_2, 4z_3)$—where $ST = TS$, $S$ is diagonalizable, $T$ is non-diagonalizable, and in the standard basis $(e_1, e_2, e_3)$ the matrix $\mathcal{M}(S) = \operatorname{diag}(2, 2, 5)$ is diagonal while $\mathcal{M}(T) = \begin{pmatrix} 3 & 1 & 0 \\ 0 & 3 & 0 \\ 0 & 0 & 4 \end{pmatrix}$ is upper triangular—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($\dim V = 0$)
If $n = \dim V = 0$, then $V = \{0_V\}$ ([[Proof of Uniqueness of Basis Classification]]) has the empty basis $()$, with respect to which both $S$ and $T$ are represented by the empty $0$-by-$0$ matrix, which is vacuously both diagonal ([[Chapter 4 - Diagonalizable Operators]]) and upper triangular ([[Chapter 3 - Upper-Triangular Matrices]]).

Assume henceforth that $n \ge 1$.

---
### Eigenspace Direct-Sum Decomposition for $S$ and Invariant Triangularization for $T$
Because $S \in \mathcal{L}(V)$ is diagonalizable on the nonzero space $V$, [[Proof of Equivalent Geometric Characterizations of Diagonalizability]] provides distinct eigenvalues $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ ($m \ge 1$) of $S$ such that:
$$
\begin{gather}
V = E(\lambda_1, S) \oplus E(\lambda_2, S) \oplus \cdots \oplus E(\lambda_m, S). \tag{1}
\end{gather}
Fix an arbitrary index $k \in \{1, \dots, m\}$, and set $U_k := E(\lambda_k, S)$. Because $\lambda_k \in \sigma(S)$, $U_k \neq \{0_V\}$, and by [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]], $U_k$ is a finite-dimensional nonzero complex vector space with $d_k := \dim U_k \ge 1$. Because $S$ and $T$ commute ($ST = TS$), Part 1 of [[Proof of Subspace Invariance under Commuting Operators]] guarantees that $U_k$ is invariant under $T$. Hence $T|_{U_k} \in \mathcal{L}(U_k)$ by item 1 of [[Proof of Canonical Invariant Subspaces of a Linear Operator]].

Applying Part 1 of [[Proof of Complex Upper- and Lower-Triangularizability]] to $T|_{U_k} \in \mathcal{L}(U_k)$ yields a basis
$$
\begin{gather}
B_k := (v_{k, 1}, \dots, v_{k, d_k}) \tag{2}
\end{gather}
$$
of $U_k$ with respect to which $\mathcal{M}\big(T|_{U_k}, B_k\big)$ is upper triangular. By [[Proof of Equivalent Flag Conditions for Upper-Triangular Matrices]] applied to $T|_{U_k}$ and $B_k$ in step 2:
$$
\begin{gather}
T v_{k, j} = T|_{U_k} v_{k, j} \in \operatorname{span}(v_{k, 1}, \dots, v_{k, j}) \qquad \text{for every } j \in \{1, \dots, d_k\}. \tag{3}
\end{gather}

---
### Concatenated Basis Yielding Diagonal $S$ and Upper-Triangular $T$
By step 1 and [[Proof of Concatenation of Bases for Direct Sums]], the concatenated list
$$
\begin{gather}
B := (v_{1, 1}, \dots, v_{1, d_1},\; v_{2, 1}, \dots, v_{2, d_2},\; \dots,\; v_{m, 1}, \dots, v_{m, d_m}) \tag{4}
\end{gather}
$$
is a basis of $V$ (with $d_1 + \cdots + d_m = n$).

1. **Diagonality of $\mathcal{M}(S, B)$:** Every vector $v_{k, j}$ in $B$ (step 4) belongs to a basis $B_k$ of $U_k = E(\lambda_k, S)$ and is therefore nonzero ([[Proof of Elementary Characterizations of Linear Independence]]). Hence $S v_{k, j} = \lambda_k v_{k, j}$, so every vector in $B$ is an eigenvector of $S$. By [[Proof of Equivalent Geometric Characterizations of Diagonalizability]] (equivalence $(a) \iff (b)$), $\mathcal{M}(S, B)$ is diagonal.
2. **Upper Triangularity of $\mathcal{M}(T, B)$:** For every $k \in \{1, \dots, m\}$ and every $j \in \{1, \dots, d_k\}$, monotonicity of span ([[Chapter 1 - Span and Linear Independence]]) combined with step 3 gives:
$$
\begin{gather}
T v_{k, j} \in \operatorname{span}(v_{k, 1}, \dots, v_{k, j}) \subseteq \operatorname{span}(v_{1, 1}, \dots, v_{1, d_1}, \dots, v_{k, 1}, \dots, v_{k, j}). \tag{5}
\end{gather}
   Because step 5 holds at every index of the ordered basis $B$ in step 4, [[Proof of Equivalent Flag Conditions for Upper-Triangular Matrices]] certifies that $\mathcal{M}(T, B)$ is upper triangular.
$$\textbf{Q.E.D.}$$
