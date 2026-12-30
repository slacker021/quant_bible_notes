---
dg-publish: true
---
Let $V$ be a finite-dimensional vector space over the complex field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), and let $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ be the distinct eigenvalues of $T$ (with $m = 0$ if $n = 0$), with algebraic multiplicities $d_j := m_a(\lambda_j, T) = \dim G(\lambda_j, T)$ for $j \in \{1, \dots, m\}$. The characteristic polynomial of $T$ is defined by
$$
\begin{gather}
\chi_T(z) := \prod_{j=1}^m (z - \lambda_j)^{d_j} \in \mathcal{P}(\mathbb{C}), \tag{1}
\end{gather}
$$
where the empty product ($m = 0$) denotes the constant polynomial $1_{\mathbb{C}}$. Taking $V = \mathbb{C}^3$ ($n = 3$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with standard basis $(e_1, e_2, e_3)$ and $T(x_1, x_2, x_3) := (x_1 + x_2, x_2, 2x_3)$—whose standard-basis matrix is $A = \begin{pmatrix} 1 & 1 & 0 \\ 0 & 1 & 0 \\ 0 & 0 & 2 \end{pmatrix}$ (upper triangular), with eigenvalues $\lambda_1 = 1_{\mathbb{C}}$ ($G(1_{\mathbb{C}}, T) = \operatorname{span}(e_1, e_2)$, $d_1 = 2$) and $\lambda_2 = 2$ ($G(2, T) = \operatorname{span}(e_3)$, $d_2 = 1$), giving $\chi_T(z) = (z - 1_{\mathbb{C}})^2(z - 2) = \prod_{k=1}^3 (z - A_{k,k})$, and $T$-invariant subspace $U = \operatorname{span}(e_1, e_2)$ giving $\chi_{T|_U}(z) = (z - 1_{\mathbb{C}})^2$ and $\chi_{T/U}(z) = z - 2$ with $\chi_T = \chi_{T|_U}\chi_{T/U}$—supplies an explicit non-degenerate witness satisfying all hypotheses and illustrating all four propositions simultaneously.

---
# Proposition 1
First consider the boundary case $n = 0$, so $V = \{0_V\}$ ([[Chapter 3 - Dimension]]). Because $V$ contains no nonzero vectors, $\sigma(T) = \emptyset$ ($m = 0$), and step 1 gives $\chi_T(z) = 1_{\mathbb{C}}$, which is a monic polynomial of degree $0 = \dim V$ ([[Chapter 1 - Polynomials and Factorization]]).

Assume now that $n \ge 1$. By [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces]] and [[Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues]], $m \ge 1$ is finite. For each $j \in \{1, \dots, m\}$, $G(\lambda_j, T)$ is a subspace of $V$ (Part 2 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]]), hence finite-dimensional ([[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]]), and because $\lambda_j \in \sigma(T)$, Part 3 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]] ensures $G(\lambda_j, T) \neq \{0_V\}$, whence $d_j = \dim G(\lambda_j, T) \ge 1$.

For any two monic polynomials $p, q \in \mathcal{P}(\mathbb{C})$ of nonnegative degrees, item 3 of [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials]] gives $\deg(pq) = \deg p + \deg q$, and the leading coefficient of $pq$ is the product $1_{\mathbb{C}} \cdot 1_{\mathbb{C}} = 1_{\mathbb{C}}$ of their leading coefficients, so $pq$ is monic. Since $z - \lambda_j \in \mathcal{P}(\mathbb{C})$ is monic of degree $1$, induction on $d_j \ge 1$ shows that $(z - \lambda_j)^{d_j}$ is monic of degree $d_j$ for each $j \in \{1, \dots, m\}$, and induction on $m \ge 1$ shows that their product $\chi_T(z)$ in step 1 is monic of degree
$$
\begin{gather}
\deg \chi_T = \sum_{j=1}^m d_j. \tag{2}
\end{gather}
$$
Applying [[Proof of Sum of Algebraic Multiplicities Equals Ambient Dimension]] to step 2 yields $\deg \chi_T = \dim V = n$. Thus $\chi_T$ is a monic polynomial in $\mathcal{P}(\mathbb{C})$ of degree $n = \dim V$.

---
# Proposition 2
Let $\lambda \in \mathbb{C}$ be arbitrary. First consider the boundary case $n = 0$. Then $V = \{0_V\}$, $\sigma(T) = \emptyset$, and $\chi_T(\lambda) = 1_{\mathbb{C}} \neq 0_{\mathbb{C}}$ for every $\lambda \in \mathbb{C}$, so the zero-set of $\chi_T$ in $\mathbb{C}$ is $\emptyset = \sigma(T)$, and the multiplicity of every $\lambda \in \mathbb{C}$ as a zero of $\chi_T$ is $0 = \dim \{0_V\} = \dim G(\lambda, T) = m_a(\lambda, T)$.

Assume now that $n \ge 1$, so $m \ge 1$ and $d_j \ge 1$ for every $j \in \{1, \dots, m\}$. Evaluating step 1 at $\lambda$ gives
$$
\begin{gather}
\chi_T(\lambda) = \prod_{j=1}^m (\lambda - \lambda_j)^{d_j}. \tag{3}
\end{gather}
$$
Because $\mathbb{C}$ is a field and therefore has no zero divisors ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), induction on the number of factors shows that the finite product in step 3 equals $0_{\mathbb{C}}$ if and only if $(\lambda - \lambda_j)^{d_j} = 0_{\mathbb{C}}$ for at least one index $j \in \{1, \dots, m\}$. For each such $j$, induction on $d_j \ge 1$ together with the absence of zero divisors implies $(\lambda - \lambda_j)^{d_j} = 0_{\mathbb{C}}$ if and only if $\lambda - \lambda_j = 0_{\mathbb{C}}$, that is, $\lambda = \lambda_j$. Therefore, $\chi_T(\lambda) = 0_{\mathbb{C}}$ if and only if $\lambda \in \{\lambda_1, \dots, \lambda_m\} = \sigma(T)$.

For the zero-multiplicity assertion, distinguish two cases:
- If $\lambda \notin \sigma(T)$, then $\chi_T(\lambda) \neq 0_{\mathbb{C}}$, so the multiplicity of $\lambda$ as a zero of $\chi_T$ is $0$. By Part 3 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]], $G(\lambda, T) = \{0_V\}$, whence $m_a(\lambda, T) = \dim G(\lambda, T) = 0$.
- If $\lambda \in \sigma(T)$, then because $\lambda_1, \dots, \lambda_m$ are distinct, there exists a unique index $k \in \{1, \dots, m\}$ such that $\lambda = \lambda_k$. By Proposition 1, $\chi_T$ is a nonconstant monic polynomial of degree $n \ge 1$. Factoring step 1 as
$$
\begin{gather}
\chi_T(z) = (z - \lambda_k)^{d_k} q_k(z), \qquad q_k(z) := \prod_{\substack{j=1 \\ j \neq k}}^m (z - \lambda_j)^{d_j}, \tag{4}
\end{gather}
$$
(where the empty product $q_k(z) := 1_{\mathbb{C}}$ when $m = 1$) shows that $(z - \lambda_k)^{d_k}$ divides $\chi_T(z)$ in $\mathcal{P}(\mathbb{C})$. Moreover, because $\lambda_k \neq \lambda_j$ for every $j \neq k$ and $\mathbb{C}$ has no zero divisors, $q_k(\lambda_k) \neq 0_{\mathbb{C}}$. If there existed $h \in \mathcal{P}(\mathbb{C})$ with $\chi_T(z) = (z - \lambda_k)^{d_k + 1} h(z)$, then step 4 would yield $(z - \lambda_k)^{d_k}\big(q_k(z) - (z - \lambda_k) h(z)\big) = 0_{\mathcal{P}(\mathbb{C})}$. Because $(z - \lambda_k)^{d_k}$ is monic of degree $d_k$ and hence nonzero, item 4 of [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials]] would force $q_k(z) = (z - \lambda_k) h(z)$, and evaluating at $z = \lambda_k$ would yield $q_k(\lambda_k) = 0_{\mathbb{C}}$, a contradiction. Thus $d_k$ is the largest integer such that $(z - \lambda_k)^{d_k}$ divides $\chi_T(z)$ in $\mathcal{P}(\mathbb{C})$, meaning the multiplicity of $\lambda_k$ as a zero of $\chi_T$ equals $d_k = m_a(\lambda_k, T) = \dim G(\lambda_k, T)$ (equivalently, step 1 is already the unique linear factorization of $\chi_T$ over $\mathbb{C}$ from [[Proof of Unique Linear Factorization of Complex Polynomials]], in which $(z - \lambda_k)$ appears exactly $d_k$ times).

---
# Proposition 3
Assume $n \ge 1$, and let $(v_1, \dots, v_n)$ be any basis of $V$ with respect to which $A := \mathcal{M}\big(T, (v_1, \dots, v_n)\big)$ is upper triangular. By [[Proof of Determination of Eigenvalues from an Upper-Triangular Matrix]], the spectrum of $T$ coincides with the set of main diagonal entries of $A$:
$$
\begin{gather}
\sigma(T) = \{A_{1,1}, A_{2,2}, \dots, A_{n,n}\}. \tag{5}
\end{gather}
$$
Hence the distinct values occurring among $A_{1,1}, \dots, A_{n,n}$ are precisely the distinct eigenvalues $\lambda_1, \dots, \lambda_m$ of $T$. For each $j \in \{1, \dots, m\}$, define the index set $I_j := \{k \in \{1, \dots, n\} : A_{k,k} = \lambda_j\}$. By step 5 and the distinctness of $\lambda_1, \dots, \lambda_m$, the sets $I_1, \dots, I_m$ are pairwise disjoint and partition $\{1, \dots, n\}$. Moreover, by [[Proof of Diagonal Entry Count in Upper-Triangular Matrices Equals Algebraic Multiplicity]], $\lvert I_j \rvert = m_a(\lambda_j, T) = \dim G(\lambda_j, T) = d_j$ for every $j \in \{1, \dots, m\}$. By commutativity and associativity of multiplication in $\mathcal{P}(\mathbb{C})$, grouping the factors $(z - A_{k,k})$ according to the partition $I_1, \dots, I_m$ and recalling step 1 yields
$$
\begin{gather}
\prod_{k=1}^n (z - A_{k,k}) = \prod_{j=1}^m \prod_{k \in I_j} (z - A_{k,k}) = \prod_{j=1}^m (z - \lambda_j)^{\lvert I_j \rvert} = \prod_{j=1}^m (z - \lambda_j)^{d_j} = \chi_T(z). \tag{6}
\end{gather}
$$

---
# Proposition 4

### Similarity Invariance
Let $S \in \mathcal{L}(V)$ be invertible. If $n = 0$, then $V = \{0_V\}$ forces $STS^{-1} = T$, so step 1 yields $\chi_{STS^{-1}}(z) = 1_{\mathbb{C}} = \chi_T(z)$.

Assume now that $n \ge 1$. By Part 1 of [[Proof of Complex Upper- and Lower-Triangularizability]], there exists a basis $\mathcal{B} = (v_1, \dots, v_n)$ of $V$ such that $A := \mathcal{M}(T, \mathcal{B})$ is upper triangular. Define the list $\mathcal{B}' := (Sv_1, \dots, Sv_n)$. Because $S$ is invertible (hence bijective and linear), $\mathcal{B}'$ is a basis of $V$: if $\sum_{i=1}^n c_i (Sv_i) = 0_V$ for scalars $c_1, \dots, c_n \in \mathbb{C}$, then $S\big(\sum_{i=1}^n c_i v_i\big) = 0_V$ implies $\sum_{i=1}^n c_i v_i = S^{-1}(0_V) = 0_V$, forcing $c_1 = \cdots = c_n = 0_{\mathbb{C}}$; and for any $w \in V$, expanding $S^{-1} w = \sum_{i=1}^n c_i v_i$ yields $w = S(S^{-1} w) = \sum_{i=1}^n c_i (Sv_i)$. For each $k \in \{1, \dots, n\}$, because $A$ is upper triangular, $Tv_k = \sum_{i=1}^k A_{i,k} v_i$, and therefore
$$
\begin{gather}
(STS^{-1})(Sv_k) = S(Tv_k) = S\!\left(\sum_{i=1}^k A_{i,k} v_i\right) = \sum_{i=1}^k A_{i,k} (Sv_i). \tag{7}
\end{gather}
$$
Step 7 shows that $\mathcal{M}(STS^{-1}, \mathcal{B}') = A$ is upper triangular with main diagonal entries $A_{1,1}, \dots, A_{n,n}$. Applying Proposition 3 (step 6) to both $STS^{-1}$ and $T$ gives
$$
\begin{gather}
\chi_{STS^{-1}}(z) = \prod_{k=1}^n (z - A_{k,k}) = \chi_T(z). \tag{8}
\end{gather}
$$

### Invariant-Quotient Factorization
Let $U \subseteq V$ be a $T$-invariant subspace. By [[Proof of Canonical Invariant Subspaces of a Linear Operator]], the restriction $T|_U \in \mathcal{L}(U)$ is a well-defined linear operator, and by [[Proof of Well-Definedness, Linearity, and Spectral Inclusion of Quotient Operators]], the quotient operator $T/U \in \mathcal{L}(V/U)$ given by $(T/U)(v + U) := Tv + U$ is a well-defined linear operator. By [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]], $U$ is finite-dimensional with dimension $r := \dim U \ge 0$, and by [[Proof of Dimension of a Quotient Space]], $V/U$ is finite-dimensional with dimension $s := \dim(V/U) = n - r \ge 0$.

- **Boundary Case ($r = 0$):** Here $U = \{0_V\}$, so $\chi_{T|_U}(z) = 1_{\mathbb{C}}$. If $n = 0$, then $s = 0$ and $\chi_{T/U}(z) = 1_{\mathbb{C}} = \chi_T(z) = \chi_{T|_U}(z)\chi_{T/U}(z)$. If $n \ge 1$, choose a basis $\mathcal{B} = (v_1, \dots, v_n)$ of $V$ such that $A := \mathcal{M}(T, \mathcal{B})$ is upper triangular (Part 1 of [[Proof of Complex Upper- and Lower-Triangularizability]]). Because $V = \{0_V\} \oplus V$, Proposition 2 of [[Proof of Quotient-Complement Splitting and Basis Lifting]] ensures that $\overline{\mathcal{B}} := (v_1 + U, \dots, v_n + U)$ is a basis of $V/U$. For every $k \in \{1, \dots, n\}$,
$$
\begin{gather}
(T/U)(v_k + U) = Tv_k + U = \left(\sum_{i=1}^k A_{i,k} v_i\right) + U = \sum_{i=1}^k A_{i,k} (v_i + U), \tag{9}
\end{gather}
$$
  so $\mathcal{M}(T/U, \overline{\mathcal{B}}) = A$ is upper triangular with diagonal entries $A_{1,1}, \dots, A_{n,n}$. Step 6 applied to $T$ and $T/U$ gives $\chi_{T/U}(z) = \prod_{k=1}^n (z - A_{k,k}) = \chi_T(z)$, whence $\chi_T = 1_{\mathbb{C}} \cdot \chi_{T/U} = \chi_{T|_U}\chi_{T/U}$.

- **Boundary Case ($s = 0$):** Here $V/U = \{0_V + U\}$, so every $v \in V$ satisfies $v + U = 0_V + U$, which gives $v \in U$ and hence $U = V$ and $T|_U = T$. Since $\chi_{T/U}(z) = 1_{\mathbb{C}}$, it follows that $\chi_{T|_U}\chi_{T/U} = \chi_T \cdot 1_{\mathbb{C}} = \chi_T$.

- **General Case ($r \ge 1$ and $s \ge 1$):** By Part 1 of [[Proof of Complex Upper- and Lower-Triangularizability]], select a basis $(u_1, \dots, u_r)$ of $U$ with respect to which $B := \mathcal{M}\big(T|_U, (u_1, \dots, u_r)\big)$ is upper triangular with main diagonal entries $b_1, \dots, b_r \in \mathbb{C}$, and select a basis $(w_1 + U, \dots, w_s + U)$ of $V/U$ (with $w_1, \dots, w_s \in V$) with respect to which $C := \mathcal{M}\big(T/U, (w_1 + U, \dots, w_s + U)\big)$ is upper triangular with main diagonal entries $c_1, \dots, c_s \in \mathbb{C}$. By Proposition 3 of [[Proof of Quotient-Complement Splitting and Basis Lifting]], the list $(w_1, \dots, w_s, u_1, \dots, u_r)$ is a basis of $V$. Reordering the vectors of a basis preserves both span and linear independence, so $\mathcal{B} := (u_1, \dots, u_r, w_1, \dots, w_s)$ is a basis of $V$.

  For each $i \in \{1, \dots, r\}$, upper-triangularity of $B$ yields
$$
\begin{gather}
Tu_i = (T|_U)u_i = \sum_{p=1}^i B_{p,i} u_p \in \operatorname{span}(u_1, \dots, u_i), \tag{10}
\end{gather}
$$
  with the coefficient of $u_i$ equal to $B_{i,i} = b_i$. For each $j \in \{1, \dots, s\}$, upper-triangularity of $C$ yields
$$
\begin{gather}
Tw_j + U = (T/U)(w_j + U) = \sum_{q=1}^j C_{q,j} (w_q + U) = \left(\sum_{q=1}^j C_{q,j} w_q\right) + U. \tag{11}
\end{gather}
$$
  Step 11 implies $Tw_j - \sum_{q=1}^j C_{q,j} w_q \in U = \operatorname{span}(u_1, \dots, u_r)$, so there exist scalars $\alpha_{1,j}, \dots, \alpha_{r,j} \in \mathbb{C}$ such that
$$
\begin{gather}
Tw_j = \sum_{p=1}^r \alpha_{p,j} u_p + \sum_{q=1}^j C_{q,j} w_q \in \operatorname{span}(u_1, \dots, u_r, w_1, \dots, w_j), \tag{12}
\end{gather}
$$
  with the coefficient of $w_j$ equal to $C_{j,j} = c_j$. Together, step 10 and step 12 establish that $\mathcal{M}(T, \mathcal{B})$ is upper triangular with main diagonal entries $b_1, \dots, b_r, c_1, \dots, c_s$. Applying Proposition 3 (step 6) to $T$, $T|_U$, and $T/U$ gives
$$
\begin{gather}
\chi_T(z) = \left(\prod_{i=1}^r (z - b_i)\right)\left(\prod_{j=1}^s (z - c_j)\right) = \chi_{T|_U}(z)\,\chi_{T/U}(z). \tag{13}
\end{gather}
$$
Combining step 8 with all three cases leading to step 13 completes the proof.
$$\textbf{Q.E.D.}$$
