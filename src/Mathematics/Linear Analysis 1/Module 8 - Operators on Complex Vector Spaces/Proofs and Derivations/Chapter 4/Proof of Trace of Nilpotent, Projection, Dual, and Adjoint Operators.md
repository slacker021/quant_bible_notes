---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|additive identity]] $0_V \in V$ and [[Chapter 3 - Dimension|dimension]] $n := \dim V \ge 0$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$. Taking $V = \mathbb{F}^2$ ($n = 2$) with its [[Proof of Algebraic Properties of Fn|standard vector space structure]], standard basis $\mathcal{E} = (e_1, e_2)$, and standard [[Chapter 1 - Inner Products and Norms|inner product]] supplies explicit non-degenerate witnesses satisfying every hypothesis: the nilpotent shift $N(x_1, x_2) := (x_2, 0_{\mathbb{F}})$ ($\operatorname{tr}(N) = 0_{\mathbb{F}}$); the projection $P(x_1, x_2) := (x_1, 0_{\mathbb{F}})$ ($\operatorname{rank} P = 1$, $\operatorname{tr}(P) = 1_{\mathbb{F}} = (\operatorname{rank} P) \cdot 1_{\mathbb{F}}$); over $\mathbb{C}$, $T(x_1, x_2) := (ix_1 + x_2, 2x_2)$ with $T$-invariant subspace $U := \operatorname{span}(e_1)$ ($\operatorname{tr}(T|_U) + \operatorname{tr}(T/U) = i + 2 = \operatorname{tr}(T)$, $\operatorname{tr}(T') = i + 2 = \operatorname{tr}(T)$ with $\mathcal{M}(T', \mathcal{E}') \neq \mathcal{M}(T, \mathcal{E})$, and $\operatorname{tr}(T^*) = 2 - i = \overline{\operatorname{tr}(T)}$); and the skew-adjoint operators $S_{\mathbb{C}}(x_1, x_2) := (ix_1, 0_{\mathbb{C}})$ over $\mathbb{C}$ ($\operatorname{tr}(S_{\mathbb{C}}) = i \in i\mathbb{R}$) and $S_{\mathbb{R}}(x_1, x_2) := (-x_2, x_1)$ over $\mathbb{R}$ ($\operatorname{tr}(S_{\mathbb{R}}) = 0_{\mathbb{R}}$).

If $n = 0$, then $V = \{0_V\}$ ([[Chapter 3 - Dimension]]), so $\mathcal{L}(V) = \{0_{\mathcal{L}(V)}\}$ and $V' = \{0_{V'}\}$. By definition of the operator trace on a zero-dimensional space ([[Proof of Equality of Operator Trace and Matrix Trace]]), every operator on $\{0_V\}$ has trace $0_{\mathbb{F}}$:
- Any nilpotent $N \in \mathcal{L}(V)$ satisfies $\operatorname{tr}(N) = 0_{\mathbb{F}}$.
- Any projection $P \in \mathcal{L}(V)$ has $\operatorname{range} P = \{0_V\}$, so $\operatorname{rank} P = \dim\operatorname{range} P = 0$ and $\operatorname{tr}(P) = 0_{\mathbb{F}} = 0 \cdot 1_{\mathbb{F}} = (\operatorname{rank} P) \cdot 1_{\mathbb{F}} = (\dim\operatorname{range} P) \cdot 1_{\mathbb{F}}$.
- For any $T$-invariant subspace $U$ of $V$, $U = \{0_V\}$ and $V/U = \{0_{V/U}\}$ both have dimension $0$, so $\operatorname{tr}(T) = 0_{\mathbb{F}} = 0_{\mathbb{F}} + 0_{\mathbb{F}} = \operatorname{tr}(T|_U) + \operatorname{tr}(T/U)$; similarly, if $V = U_1 \oplus \cdots \oplus U_s$ with each $U_j$ $T$-invariant, every $U_j = \{0_V\}$ and $\operatorname{tr}(T) = 0_{\mathbb{F}} = \sum_{j=1}^s 0_{\mathbb{F}} = \sum_{j=1}^s \operatorname{tr}(T|_{U_j})$.
- The dual operator $T' \in \mathcal{L}(V')$ satisfies $\operatorname{tr}(T') = 0_{\mathbb{F}} = \operatorname{tr}(T)$.
- When $V$ carries the trivial inner product, $T^* = 0_{\mathcal{L}(V)}$ satisfies $\operatorname{tr}(T^*) = 0_{\mathbb{F}} = \overline{0_{\mathbb{F}}} = \overline{\operatorname{tr}(T)}$ (equal to $\operatorname{tr}(T)$ when $\mathbb{F} = \mathbb{R}$ or $T$ is self-adjoint), and if $T^* = -T$ then $\operatorname{tr}(T) = 0_{\mathbb{F}}$, which lies in $i\mathbb{R}$ when $\mathbb{F} = \mathbb{C}$ and equals $0_{\mathbb{R}}$ when $\mathbb{F} = \mathbb{R}$.

Assume henceforth that $n \ge 1$.

---
# Proposition 1
Suppose $N \in \mathcal{L}(V)$ is nilpotent ([[Chapter 1 - Generalized Eigenvectors and Nilpotent Operators]]). Because $n \ge 1$, [[Proof of Strictly Upper-Triangular Matrix Representation of a Nilpotent Operator]] yields a basis $\mathcal{B} = (v_1, \dots, v_n)$ of $V$ with respect to which the matrix $\mathcal{M}(N, \mathcal{B}) \in \mathbb{F}^{n, n}$ ([[Chapter 3 - Matrices]]) is strictly upper triangular; in particular,
$$
\begin{gather}
\mathcal{M}(N, \mathcal{B})_{k, k} = 0_{\mathbb{F}} \quad \text{for all } k \in \{1, \dots, n\}. \tag{1}
\end{gather}
By [[Proof of Equality of Operator Trace and Matrix Trace]] and step 1,
$$
\begin{gather}
\operatorname{tr}(N) = \sum_{k=1}^n \mathcal{M}(N, \mathcal{B})_{k, k} = \sum_{k=1}^n 0_{\mathbb{F}} = 0_{\mathbb{F}}. \tag{2}
\end{gather}
$$

---
# Proposition 2
Suppose $P \in \mathcal{L}(V)$ is a projection, meaning $P^2 = P$. For any $u \in \operatorname{range} P$, writing $u = P v$ for some $v \in V$ gives $P u = P^2 v = P v = u$. For any $v \in V$, the decomposition $v = P v + (v - P v)$ satisfies $P v \in \operatorname{range} P$ and, by linearity of $P$ ([[Chapter 1 - Vector Space of Linear Maps]]), $P(v - P v) = P v - P^2 v = 0_V$, so $v - P v \in \operatorname{null} P$. Moreover, if $w \in \operatorname{range} P \cap \operatorname{null} P$, then $w = P w = 0_V$. Since $\operatorname{range} P$ and $\operatorname{null} P$ are subspaces of $V$ ([[Chapter 2 - Null Spaces and Ranges]]), the [[Proof of Intersection Criterion for Direct Sums of Two Subspaces|intersection criterion for direct sums]] establishes
$$
\begin{gather}
V = \operatorname{range} P \oplus \operatorname{null} P. \tag{3}
\end{gather}
$$

Both $\operatorname{range} P$ and $\operatorname{null} P$ are finite-dimensional because [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|every subspace of a finite-dimensional vector space is finite-dimensional]]. Set $r := \operatorname{rank} P = \dim\operatorname{range} P$ ([[Chapter 2 - Null Spaces and Ranges]]) and $m := \dim\operatorname{null} P$; by step 3 and [[Proof of Subadditivity of Dimension and Direct-Sum Equality Criterion|dimension additivity for direct sums]], $r + m = n$. Choose a basis $(u_1, \dots, u_r)$ of $\operatorname{range} P$ and a basis $(w_1, \dots, w_m)$ of $\operatorname{null} P$ (allowing either tuple to be empty when $r = 0$ or $m = 0$). By step 3 and Proposition 1 of [[Proof of Concatenation of Bases for Direct Sums|concatenation of bases for direct sums]], the concatenated tuple $\mathcal{B} := (u_1, \dots, u_r, w_1, \dots, w_m)$ is a basis of $V$. Because $P u_j = u_j$ for every $j \in \{1, \dots, r\}$ and $P w_\ell = 0_V$ for every $\ell \in \{1, \dots, m\}$, the definition of the [[Chapter 3 - Matrices|matrix of a linear operator]] implies that the diagonal entries of $\mathcal{M}(P, \mathcal{B}) \in \mathbb{F}^{n, n}$ are $1_{\mathbb{F}}$ in the first $r$ positions and $0_{\mathbb{F}}$ in the last $m$ positions. By [[Proof of Equality of Operator Trace and Matrix Trace]],
$$
\begin{gather}
\operatorname{tr}(P) = \sum_{j=1}^r 1_{\mathbb{F}} + \sum_{\ell=1}^m 0_{\mathbb{F}} = r \cdot 1_{\mathbb{F}} = (\operatorname{rank} P) \cdot 1_{\mathbb{F}} = (\dim\operatorname{range} P) \cdot 1_{\mathbb{F}}. \tag{4}
\end{gather}
$$

---
# Proposition 3
Let $U$ be a $T$-invariant subspace of $V$ ([[Chapter 1 - Invariant Subspaces]]). Then $U$ is finite-dimensional ([[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]]), $V/U$ is finite-dimensional with $\dim(V/U) = \dim V - \dim U$ ([[Proof of Dimension of a Quotient Space]]), and the quotient operator $T/U \in \mathcal{L}(V/U)$ defined by $(T/U)(v + U) := Tv + U$ is well-defined and linear, intertwining the canonical quotient map $\pi : V \to V/U$ ($\pi(v) := v + U$) via $(T/U) \circ \pi = \pi \circ T$ ([[Proof of Well-Definedness, Linearity, and Spectral Inclusion of Quotient Operators]]). Set $r := \dim U$ and $m := \dim(V/U) = n - r$.

- If $r = 0$, then $U = \{0_V\}$ ([[Chapter 3 - Dimension]]), so $\operatorname{tr}(T|_U) = 0_{\mathbb{F}}$ by [[Proof of Equality of Operator Trace and Matrix Trace]]. Meanwhile $\pi : V \to V/U$ is surjective with $\operatorname{null}\pi = U = \{0_V\}$ and is therefore an isomorphism satisfying $T/U = \pi T \pi^{-1}$; by item 2 of [[Proof of Linearity, Cyclic Invariance, and Non-Commutator Identity Obstruction of Operator Trace]], $\operatorname{tr}(T/U) = \operatorname{tr}(T)$, whence $\operatorname{tr}(T) = 0_{\mathbb{F}} + \operatorname{tr}(T) = \operatorname{tr}(T|_U) + \operatorname{tr}(T/U)$.
- If $r = n$, then $U = V$ ([[Chapter 3 - Dimension]]), so $T|_U = T$ and $m = 0$, giving $V/U = \{0_{V/U}\}$ and $\operatorname{tr}(T/U) = 0_{\mathbb{F}}$ by [[Proof of Equality of Operator Trace and Matrix Trace]]; hence $\operatorname{tr}(T) = \operatorname{tr}(T) + 0_{\mathbb{F}} = \operatorname{tr}(T|_U) + \operatorname{tr}(T/U)$.
- If $1 \le r < n$, then $m \ge 1$. Fix a basis $\mathcal{B}_U = (u_1, \dots, u_r)$ of $U$ and a basis $\mathcal{B}_{V/U} = (w_1 + U, \dots, w_m + U)$ of $V/U$ (with representatives $w_1, \dots, w_m \in V$). By Proposition 3 of [[Proof of Quotient-Complement Splitting and Basis Lifting]], the tuple $\mathcal{B} := (w_1, \dots, w_m, u_1, \dots, u_r)$ is a basis of $V$. Write $A := \mathcal{M}(T|_U, \mathcal{B}_U) \in \mathbb{F}^{r, r}$, so that $T u_j = \sum_{p=1}^r A_{p, j} u_p$ for each $j \in \{1, \dots, r\}$ (using $T$-invariance of $U$), and expand each $T w_\ell$ in $\mathcal{B}$ as
$$
\begin{gather}
T w_\ell = \sum_{q=1}^m C_{q, \ell} w_q + \sum_{p=1}^r B_{p, \ell} u_p \qquad (\ell \in \{1, \dots, m\}) \tag{5}
\end{gather}
$$
for scalars $C_{q, \ell}, B_{p, \ell} \in \mathbb{F}$. Applying $\pi$ to step 5 and noting that $\pi(u_p) = u_p + U = 0_{V/U}$ for every $p$ yields
$$
\begin{gather}
(T/U)(w_\ell + U) = T w_\ell + U = \sum_{q=1}^m C_{q, \ell} (w_q + U) \qquad (\ell \in \{1, \dots, m\}), \tag{6}
\end{gather}
$$
showing that $C = (C_{q, \ell}) = \mathcal{M}(T/U, \mathcal{B}_{V/U}) \in \mathbb{F}^{m, m}$ ([[Chapter 3 - Matrices]]). From step 5 and the expansion of $T u_j$, the diagonal entries of $\mathcal{M}(T, \mathcal{B})$ are $C_{1, 1}, \dots, C_{m, m}$ followed by $A_{1, 1}, \dots, A_{r, r}$. Applying [[Proof of Equality of Operator Trace and Matrix Trace]] to $T$, $T/U$, and $T|_U$ yields
$$
\begin{gather}
\operatorname{tr}(T) = \sum_{\ell=1}^m C_{\ell, \ell} + \sum_{j=1}^r A_{j, j} = \operatorname{tr}(T/U) + \operatorname{tr}(T|_U) = \operatorname{tr}(T|_U) + \operatorname{tr}(T/U). \tag{7}
\end{gather}
$$

For the direct-sum specialization, suppose $V = U_1 \oplus \cdots \oplus U_s$ ($s \ge 1$) with each $U_j$ a $T$-invariant subspace of $V$. Each $U_j$ is finite-dimensional ([[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]]) and admits a basis $\mathcal{B}_j$ of length $n_j := \dim U_j \ge 0$ (empty if $U_j = \{0_V\}$). By Proposition 2 of [[Proof of Concatenation of Bases for Direct Sums|concatenation of bases for direct sums]], concatenating $\mathcal{B}_1, \dots, \mathcal{B}_s$ in order yields a basis $\mathcal{B}$ of $V$. Because each $U_j$ is $T$-invariant, every basis vector $u \in \mathcal{B}_j$ satisfies $Tu = (T|_{U_j})u \in \operatorname{span}(\mathcal{B}_j)$, so the diagonal entries of $\mathcal{M}(T, \mathcal{B})$ along the block corresponding to $\mathcal{B}_j$ are precisely the diagonal entries of $\mathcal{M}(T|_{U_j}, \mathcal{B}_j)$ (contributing the empty sum $0_{\mathbb{F}} = \operatorname{tr}(T|_{U_j})$ when $n_j = 0$). Summing over all $n = \sum_{j=1}^s n_j$ diagonal positions and applying [[Proof of Equality of Operator Trace and Matrix Trace]] gives
$$
\begin{gather}
\operatorname{tr}(T) = \sum_{j=1}^s \operatorname{tr}\!\big(\mathcal{M}(T|_{U_j}, \mathcal{B}_j)\big) = \sum_{j=1}^s \operatorname{tr}(T|_{U_j}). \tag{8}
\end{gather}
$$

---
# Proposition 4
Let $T' \in \mathcal{L}(V')$ denote the dual operator of $T$ on the dual space $V'$ ([[Chapter 6 - Duality]]). Fix any basis $\mathcal{B} = (v_1, \dots, v_n)$ of $V$, and let $\mathcal{B}' = (\varphi_1, \dots, \varphi_n)$ be the corresponding dual basis of $V'$ ([[Chapter 6 - Duality]]), which in particular confirms $\dim V' = n$. By [[Proof that the Matrix of the Dual Map Is the Transpose]],
$$
\begin{gather}
\mathcal{M}(T', \mathcal{B}') = \big(\mathcal{M}(T, \mathcal{B})\big)^{\mathrm{t}}. \tag{9}
\end{gather}
$$
In particular, $\mathcal{M}(T', \mathcal{B}')_{k, k} = \mathcal{M}(T, \mathcal{B})_{k, k}$ for every $k \in \{1, \dots, n\}$. Applying [[Proof of Equality of Operator Trace and Matrix Trace]] to both $T'$ and $T$ with step 9 yields
$$
\begin{gather}
\operatorname{tr}(T') = \sum_{k=1}^n \mathcal{M}(T', \mathcal{B}')_{k, k} = \sum_{k=1}^n \mathcal{M}(T, \mathcal{B})_{k, k} = \operatorname{tr}(T). \tag{10}
\end{gather}
$$

---
# Proposition 5
Suppose $V$ is equipped with an inner product $\langle \cdot, \cdot \rangle$ over $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ ([[Chapter 1 - Inner Products and Norms]]), and let $T^* \in \mathcal{L}(V)$ be the adjoint of $T$ ([[Chapter 1 - Self-Adjoint and Normal Operators]]). By [[Chapter 2 - Orthonormal Bases]], $V$ admits an orthonormal basis $\mathcal{E} = (e_1, \dots, e_n)$. By [[Proof of Matrix Representation of the Adjoint in Orthonormal Bases]], $\mathcal{M}(T^*, \mathcal{E}) = \big(\mathcal{M}(T, \mathcal{E})\big)^*$, so by the definition of the conjugate transpose of a matrix ([[Chapter 1 - Self-Adjoint and Normal Operators]]), each diagonal entry satisfies
$$
\begin{gather}
\mathcal{M}(T^*, \mathcal{E})_{k, k} = \overline{\mathcal{M}(T, \mathcal{E})_{k, k}} \qquad \text{for every } k \in \{1, \dots, n\}. \tag{11}
\end{gather}
$$
Applying [[Proof of Equality of Operator Trace and Matrix Trace]] to $T^*$ and $T$, substituting step 11, and using additivity of complex conjugation gives
$$
\begin{gather}
\operatorname{tr}(T^*) = \sum_{k=1}^n \overline{\mathcal{M}(T, \mathcal{E})_{k, k}} = \overline{\sum_{k=1}^n \mathcal{M}(T, \mathcal{E})_{k, k}} = \overline{\operatorname{tr}(T)}. \tag{12}
\end{gather}
$$
When $\mathbb{F} = \mathbb{R}$, complex conjugation acts as the identity on $\mathbb{R}$, so step 12 reduces to $\operatorname{tr}(T^*) = \operatorname{tr}(T)$. When $T$ is self-adjoint ($T^* = T$), substituting $T^* = T$ immediately gives $\operatorname{tr}(T^*) = \operatorname{tr}(T)$ (and combined with step 12 implies $\operatorname{tr}(T) = \overline{\operatorname{tr}(T)} \in \mathbb{R}$).

Finally, suppose $T$ is skew-adjoint, meaning $T^* = -T$. Combining linearity of the operator trace (item 1 of [[Proof of Linearity, Cyclic Invariance, and Non-Commutator Identity Obstruction of Operator Trace]]) with step 12 yields
$$
\begin{gather}
-\operatorname{tr}(T) = \operatorname{tr}(-T) = \operatorname{tr}(T^*) = \overline{\operatorname{tr}(T)}. \tag{13}
\end{gather}
$$
- If $\mathbb{F} = \mathbb{C}$, write $\operatorname{tr}(T) = a + ib$ with $a, b \in \mathbb{R}$. Then step 13 reads $-a - ib = a - ib$, forcing $2a = 0$, hence $a = 0$ and $\operatorname{tr}(T) = ib \in i\mathbb{R}$.
- If $\mathbb{F} = \mathbb{R}$, then $\overline{\operatorname{tr}(T)} = \operatorname{tr}(T)$, so step 13 reads $-\operatorname{tr}(T) = \operatorname{tr}(T)$, forcing $2\operatorname{tr}(T) = 0_{\mathbb{R}}$ and hence $\operatorname{tr}(T) = 0_{\mathbb{R}}$.
$$\textbf{Q.E.D.}$$
