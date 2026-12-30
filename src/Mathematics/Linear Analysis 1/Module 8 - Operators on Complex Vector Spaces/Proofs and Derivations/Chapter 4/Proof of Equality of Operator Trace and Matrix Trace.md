---
dg-publish: true
---
Let $\mathbb{F}$ denote either the real field $\mathbb{R}$ or the complex field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_{\mathbb{F}} \in \mathbb{F}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), and let $\mathcal{B} = (v_1, \dots, v_n)$ be an arbitrary basis of $V$ ([[Chapter 2 - Bases]]), empty when $n = 0$. For a complex operator $T \in \mathcal{L}(V)$ with distinct eigenvalues $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ ($m = 0$ if $n = 0$) and algebraic multiplicities $d_j := m_a(\lambda_j, T) = \dim G(\lambda_j, T)$, the *operator trace* is defined by
$$
\begin{gather}
\operatorname{tr}(T) := \sum_{j=1}^m d_j \lambda_j \in \mathbb{C}, \tag{1}
\end{gather}
$$
with the empty sum ($m = 0$) equal to $0_{\mathbb{C}}$; for a real operator $T \in \mathcal{L}(V)$, the *operator trace* is defined via complexification by $\operatorname{tr}(T) := \operatorname{tr}(T_{\mathbb{C}})$ ([[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]], [[Proof of Preservation of Linearity Injectivity and Surjectivity under Complexification]]). Taking $\mathbb{F} = \mathbb{C}$, $V = \mathbb{C}^2$ ($n = 2$), $T(z_1, z_2) := (z_1 + z_2, 2z_2)$, and the standard basis $\mathcal{B} = ((1, 0), (0, 1))$—where $\sigma(T) = \{1, 2\}$ with $d_1 = d_2 = 1$, $\mathcal{M}(T, \mathcal{B}) = \begin{pmatrix} 1 & 1 \\ 0 & 2 \end{pmatrix}$ is upper triangular, $\chi_T(z) = (z - 1)(z - 2) = z^2 - 3z + 2$ has $-c_1 = 3$, and $\operatorname{tr}(T) = 1 + 2 = 3 = \operatorname{tr}(\mathcal{M}(T, \mathcal{B}))$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
# Part 1
This part establishes the matrix–operator trace identity $\operatorname{tr}(T) = \operatorname{tr}(\mathcal{M}(T, \mathcal{B}))$ (lying in $\mathbb{R}$ when $\mathbb{F} = \mathbb{R}$).

Suppose first that $\mathbb{F} = \mathbb{C}$. If $n = 0$, then $V = \{0_V\}$ ([[Chapter 3 - Dimension]]), $\mathcal{B} = ()$ is the empty basis, and $T$ has no eigenvalues ($m = 0$). By step 1 and the definition of the matrix trace on $\mathbb{C}^{0, 0}$ ([[Proof of Linearity and Cyclic Commutativity of the Matrix Trace]]), $\operatorname{tr}(T) = 0_{\mathbb{C}} = \operatorname{tr}(\mathcal{M}(T, \mathcal{B}))$.

Assume now that $n \ge 1$. By Part 1 of [[Proof of Complex Upper- and Lower-Triangularizability]], there exists a basis $\mathcal{U}$ of $V$ such that the matrix $\mathcal{M}(T, \mathcal{U}) = (a_{j,k}) \in \mathbb{C}^{n, n}$ is upper triangular. By [[Proof of Determination of Eigenvalues from an Upper-Triangular Matrix]], the spectrum of $T$ is $\sigma(T) = \{a_{1,1}, \dots, a_{n,n}\}$ (so $m \ge 1$). Furthermore, by [[Proof of Diagonal Entry Count in Upper-Triangular Matrices Equals Algebraic Multiplicity]], for every $\lambda \in \mathbb{C}$ the number of indices $k \in \{1, \dots, n\}$ satisfying $a_{k,k} = \lambda$ equals $m_a(\lambda, T) = \dim G(\lambda, T)$. Partitioning the $n$ diagonal entries $a_{1,1}, \dots, a_{n,n}$ according to the distinct eigenvalues $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ of $T$ and applying step 1 gives
$$
\begin{gather}
\operatorname{tr}\!\big(\mathcal{M}(T, \mathcal{U})\big) = \sum_{k=1}^n a_{k,k} = \sum_{j=1}^m d_j \lambda_j = \operatorname{tr}(T). \tag{2}
\end{gather}
$$
Because $\mathcal{B}$ and $\mathcal{U}$ are both bases of $V$, [[Proof of the Change-of-Basis Formula]] provides an invertible change-of-basis matrix $P \in \mathbb{C}^{n, n}$ such that
$$
\begin{gather}
\mathcal{M}(T, \mathcal{B}) = P^{-1} \mathcal{M}(T, \mathcal{U}) P. \tag{3}
\end{gather}
$$
Applying [[Proof of Similarity Invariance of the Matrix Trace]] to step 3 and combining with step 2 yields
$$
\begin{gather}
\operatorname{tr}\!\big(\mathcal{M}(T, \mathcal{B})\big) = \operatorname{tr}\!\big(\mathcal{M}(T, \mathcal{U})\big) = \operatorname{tr}(T). \tag{4}
\end{gather}
$$

Suppose now that $\mathbb{F} = \mathbb{R}$. If $n = 0$, then $V = \{0_V\}$, $V_{\mathbb{C}} = \{0_{V_{\mathbb{C}}}\}$ ([[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]]) so $\dim_{\mathbb{C}} V_{\mathbb{C}} = 0$ ([[Chapter 3 - Dimension]]), and $\mathcal{B} = ()$. Hence the $n = 0$ complex case applied to $T_{\mathbb{C}} \in \mathcal{L}(V_{\mathbb{C}})$ ([[Proof of Preservation of Linearity Injectivity and Surjectivity under Complexification]]) gives $\operatorname{tr}(T) = \operatorname{tr}(T_{\mathbb{C}}) = 0_{\mathbb{C}} = 0_{\mathbb{R}} = \operatorname{tr}(\mathcal{M}(T, \mathcal{B}))$.

Assume now that $n \ge 1$. Let $V_{\mathbb{C}}$ be the complexification of $V$ and let $T_{\mathbb{C}} \in \mathcal{L}(V_{\mathbb{C}})$ be the complexification of $T$, defined by $T_{\mathbb{C}}(u + iv) := Tu + iTv$ for all $u, v \in V$ ([[Proof of Preservation of Linearity Injectivity and Surjectivity under Complexification]]). By [[Proof of Basis Preservation under Complexification]], the lifted tuple $\mathcal{B}_{\mathbb{C}} := (v_1 + i0_V, \dots, v_n + i0_V)$ is a basis of $V_{\mathbb{C}}$ over $\mathbb{C}$ (so $\dim_{\mathbb{C}} V_{\mathbb{C}} = n \ge 1$).

For each $k \in \{1, \dots, n\}$, write $T v_k = \sum_{j=1}^n a_{j,k} v_j$ with $a_{j,k} \in \mathbb{R}$, where $(a_{j,k}) = \mathcal{M}(T, \mathcal{B}) \in \mathbb{R}^{n, n}$ ([[Chapter 3 - Matrices]]). By definition of $T_{\mathbb{C}}$, [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero]] ($T(0_V) = 0_V$), and step 2 of [[Proof of Basis Preservation under Complexification]] applied with real scalars $a_{j,k} = a_{j,k} + 0i$,
$$
\begin{gather}
T_{\mathbb{C}}(v_k + i0_V) = T v_k + i0_V = \sum_{j=1}^n a_{j,k} (v_j + i0_V) \qquad (\forall k \in \{1, \dots, n\}). \tag{5}
\end{gather}
$$
Step 5 shows that $\mathcal{M}(T_{\mathbb{C}}, \mathcal{B}_{\mathbb{C}}) = \mathcal{M}(T, \mathcal{B}) \in \mathbb{R}^{n, n} \subseteq \mathbb{C}^{n, n}$ ([[Chapter 3 - Matrices]]). Because $\mathbb{R}$ is a subfield of $\mathbb{C}$, the diagonal sum of a real matrix agrees identically in $\mathbb{C}$ and in $\mathbb{R}$. Applying step 4 to the complex operator $T_{\mathbb{C}} \in \mathcal{L}(V_{\mathbb{C}})$ and its basis $\mathcal{B}_{\mathbb{C}}$ therefore yields
$$
\begin{gather}
\operatorname{tr}(T) = \operatorname{tr}(T_{\mathbb{C}}) = \operatorname{tr}\!\big(\mathcal{M}(T_{\mathbb{C}}, \mathcal{B}_{\mathbb{C}})\big) = \operatorname{tr}\!\big(\mathcal{M}(T, \mathcal{B})\big) \in \mathbb{R}, \tag{6}
\end{gather}
$$
completing Part 1 over both $\mathbb{C}$ and $\mathbb{R}$.

---
# Part 2
Assume $n \ge 1$. This part proves the characteristic-polynomial coefficient identity $\operatorname{tr}(T) = -c_{n-1} = \operatorname{tr}(\mathcal{M}(T, \mathcal{B}))$.

First prove by induction on $r \ge 1$ that for any scalars $\mu_1, \dots, \mu_r \in \mathbb{C}$, the polynomial $f_r(z) := \prod_{k=1}^r (z - \mu_k) \in \mathcal{P}(\mathbb{C})$ expands as
$$
\begin{gather}
f_r(z) = z^r + b_{r, r-1} z^{r-1} + q_r(z), \tag{7}
\end{gather}
$$
where $b_{r, r-1} = -\sum_{k=1}^r \mu_k$ and $q_r \in \mathcal{P}(\mathbb{C})$ is either $0_{\mathcal{P}(\mathbb{C})}$ or has degree at most $r - 2$ (with $q_1 = 0_{\mathcal{P}(\mathbb{C})}$). For the base case $r = 1$, $f_1(z) = z - \mu_1 = z^1 + (-\mu_1)z^0 + 0_{\mathcal{P}(\mathbb{C})}$ satisfies step 7 with $b_{1,0} = -\mu_1$ and $q_1 = 0_{\mathcal{P}(\mathbb{C})}$. For the inductive step, assume step 7 holds for some $r \ge 1$ and let $\mu_{r+1} \in \mathbb{C}$ be arbitrary. Multiplying step 7 by $(z - \mu_{r+1})$ gives
$$
\begin{align}
f_{r+1}(z) &= \big(z^r + b_{r, r-1} z^{r-1} + q_r(z)\big)(z - \mu_{r+1}) \\[2mm]
&= z^{r+1} + (b_{r, r-1} - \mu_{r+1}) z^r + \big(-\mu_{r+1} b_{r, r-1} z^{r-1} + z q_r(z) - \mu_{r+1} q_r(z)\big). \tag{8}
\end{align}
$$
Here $b_{r, r-1} - \mu_{r+1} = -\sum_{k=1}^r \mu_k - \mu_{r+1} = -\sum_{k=1}^{r+1} \mu_k$, and setting $q_{r+1}(z) := -\mu_{r+1} b_{r, r-1} z^{r-1} + z q_r(z) - \mu_{r+1} q_r(z)$, each summand is either $0_{\mathcal{P}(\mathbb{C})}$ or has degree at most $r - 1 = (r + 1) - 2$ (since if $q_r \neq 0_{\mathcal{P}(\mathbb{C})}$ with $\deg q_r \le r - 2$, then $\deg(z q_r) = \deg q_r + 1 \le r - 1$ and $\deg(-\mu_{r+1} q_r) \le r - 2 < r - 1$). Thus step 8 completes the induction for step 7.

Suppose first that $\mathbb{F} = \mathbb{C}$. By [[Chapter 2 - Generalized Eigenspace Decomposition|the characteristic polynomial of a complex linear operator]], [[Proof of Sum of Algebraic Multiplicities Equals Ambient Dimension]], and [[Proof of Degree, Monicity, and Spectral Zero-Set of the Characteristic Polynomial]], $\chi_T(z) = \prod_{j=1}^m (z - \lambda_j)^{d_j}$ is a monic polynomial in $\mathcal{P}(\mathbb{C})$ of degree $\sum_{j=1}^m d_j = n$. Repeating each distinct eigenvalue $\lambda_j$ exactly $d_j$ times forms a list $\mu_1, \dots, \mu_n \in \mathbb{C}$ satisfying $\chi_T(z) = \prod_{k=1}^n (z - \mu_k)$ and $\sum_{k=1}^n \mu_k = \sum_{j=1}^m d_j \lambda_j = \operatorname{tr}(T)$ by step 1. Applying step 7 at $r = n$ and writing $\chi_T(z) = z^n + c_{n-1} z^{n-1} + \cdots + c_1 z + c_0$, uniqueness of polynomial coefficients ([[Chapter 1 - Polynomials and Factorization]]) yields $c_{n-1} = b_{n, n-1} = -\sum_{k=1}^n \mu_k = -\operatorname{tr}(T)$. Combining this with step 4 gives
$$
\begin{gather}
\operatorname{tr}(T) = -c_{n-1} = \operatorname{tr}\!\big(\mathcal{M}(T, \mathcal{B})\big). \tag{9}
\end{gather}
$$

Suppose now that $\mathbb{F} = \mathbb{R}$. Because $\dim_{\mathbb{C}} V_{\mathbb{C}} = n \ge 1$ by [[Proof of Basis Preservation under Complexification]], applying the complex case just proved to $T_{\mathbb{C}} \in \mathcal{L}(V_{\mathbb{C}})$ with $\chi_{T_{\mathbb{C}}}(z) = z^n + c_{n-1} z^{n-1} + \cdots + c_1 z + c_0$ gives $\operatorname{tr}(T_{\mathbb{C}}) = -c_{n-1}$. Combining this with step 6 gives $\operatorname{tr}(T) = \operatorname{tr}(T_{\mathbb{C}}) = -c_{n-1} = \operatorname{tr}(\mathcal{M}(T, \mathcal{B}))$, establishing Part 2 over both $\mathbb{C}$ and $\mathbb{R}$.

---
# Part 3
Assume now that $\mathcal{M}(T, \mathcal{B}) = (a_{j,k}) \in \mathbb{F}^{n, n}$ is upper triangular. This part verifies that $\operatorname{tr}(T) = \sum_{k=1}^n a_{k,k}$ and that each $\lambda \in \sigma(T)$ appears $m_a(\lambda, T)$ times along the main diagonal of $\mathcal{M}(T, \mathcal{B})$.

If $n = 0$, then $V = \{0_V\}$, $\sigma(T) = \emptyset$, and $\mathcal{M}(T, ()) \in \mathbb{F}^{0, 0}$ is vacuously upper triangular. By Part 1, $\operatorname{tr}(T) = 0_{\mathbb{F}}$ equals the empty sum of diagonal entries, and the multiplicity-count statement holds vacuously over $\sigma(T) = \emptyset$.

Assume now that $n \ge 1$. If $\mathbb{F} = \mathbb{C}$, then the argument leading to step 2 in Part 1 applies directly to the given upper-triangularizing basis $\mathcal{B}$ in place of $\mathcal{U}$: by [[Proof of Determination of Eigenvalues from an Upper-Triangular Matrix]], $\sigma(T) = \{a_{1,1}, \dots, a_{n,n}\}$; by [[Proof of Diagonal Entry Count in Upper-Triangular Matrices Equals Algebraic Multiplicity]], each $\lambda \in \sigma(T)$ appears exactly $m_a(\lambda, T) = \dim G(\lambda, T)$ times among $a_{1,1}, \dots, a_{n,n}$; and by step 4, $\operatorname{tr}(T) = \operatorname{tr}(\mathcal{M}(T, \mathcal{B})) = \sum_{k=1}^n a_{k,k}$. (Moreover, Part 1 of [[Proof of Complex Upper- and Lower-Triangularizability]] ensures that such an upper-triangularizing basis always exists when $\mathbb{F} = \mathbb{C}$.)

If $\mathbb{F} = \mathbb{R}$, let $\mathcal{B}_{\mathbb{C}} = (v_1 + i0_V, \dots, v_n + i0_V)$ be the lifted basis of $V_{\mathbb{C}}$ from Part 1. By step 5, $\mathcal{M}(T_{\mathbb{C}}, \mathcal{B}_{\mathbb{C}}) = \mathcal{M}(T, \mathcal{B}) = (a_{j,k}) \in \mathbb{R}^{n, n} \subseteq \mathbb{C}^{n, n}$ is upper triangular over $\mathbb{C}$ with real main diagonal entries $a_{1,1}, \dots, a_{n,n} \in \mathbb{R}$. By [[Proof of Determination of Eigenvalues from an Upper-Triangular Matrix]], $\sigma(T_{\mathbb{C}}) = \{a_{1,1}, \dots, a_{n,n}\} \subseteq \mathbb{R}$. By Part 1 of [[Proof of Eigenvalue Correspondence under Complexification and Conjugate Symmetry]], $\sigma(T) = \sigma(T_{\mathbb{C}}) = \{a_{1,1}, \dots, a_{n,n}\}$.

Fix an arbitrary $\lambda \in \sigma(T) \subseteq \mathbb{R}$ and set $S := T - \lambda I_V \in \mathcal{L}(V)$. By definition of complexification and $\lambda = \lambda + 0i$, $S_{\mathbb{C}}(u + iv) = (Tu - \lambda u) + i(Tv - \lambda v) = (T_{\mathbb{C}} - \lambda I_{V_{\mathbb{C}}})(u + iv)$ for all $u, v \in V$, so $S_{\mathbb{C}} = T_{\mathbb{C}} - \lambda I_{V_{\mathbb{C}}}$. Induction on $k \ge 1$ shows that
$$
\begin{gather}
(S_{\mathbb{C}})^k(u + iv) = S^k u + i S^k v \qquad (\forall u, v \in V), \tag{10}
\end{gather}
$$
since the base case $k = 1$ holds by definition of $S_{\mathbb{C}}$, and assuming step 10 for $k$ yields $(S_{\mathbb{C}})^{k+1}(u + iv) = S_{\mathbb{C}}(S^k u + i S^k v) = S^{k+1} u + i S^{k+1} v$. Combining Part 1 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]] (over $\mathbb{R}$ and $\mathbb{C}$ with $\dim_{\mathbb{R}} V = \dim_{\mathbb{C}} V_{\mathbb{C}} = n$), step 10 at $k = n$, and step 4 of Proposition 2 in [[Proof of Preservation of Linearity Injectivity and Surjectivity under Complexification]] applied to $S^n \in \mathcal{L}(V)$ gives, for all $u, v \in V$,
$$
\begin{gather}
u + iv \in G(\lambda, T_{\mathbb{C}}) = \operatorname{null}(S_{\mathbb{C}})^n \iff S^n u = 0_V \text{ and } S^n v = 0_V \iff u, v \in \operatorname{null} S^n = G(\lambda, T). \tag{11}
\end{gather}
$$
Step 11 identifies the complex subspace $G(\lambda, T_{\mathbb{C}})$ with the complexification $(G(\lambda, T))_{\mathbb{C}}$ (with the restricted vector-space operations of $V_{\mathbb{C}}$). Applying [[Proof of Basis Preservation under Complexification]] to a basis of $G(\lambda, T)$ over $\mathbb{R}$ yields $m_a(\lambda, T) = \dim_{\mathbb{R}} G(\lambda, T) = \dim_{\mathbb{C}} G(\lambda, T_{\mathbb{C}}) = m_a(\lambda, T_{\mathbb{C}})$. By [[Proof of Diagonal Entry Count in Upper-Triangular Matrices Equals Algebraic Multiplicity]] applied to $\mathcal{M}(T_{\mathbb{C}}, \mathcal{B}_{\mathbb{C}}) = \mathcal{M}(T, \mathcal{B})$, the number of indices $k \in \{1, \dots, n\}$ satisfying $a_{k,k} = \lambda$ equals $m_a(\lambda, T_{\mathbb{C}}) = m_a(\lambda, T)$. Finally, step 6 gives $\operatorname{tr}(T) = \operatorname{tr}(\mathcal{M}(T, \mathcal{B})) = \sum_{k=1}^n a_{k,k}$, completing the proof.
$$\textbf{Q.E.D.}$$
