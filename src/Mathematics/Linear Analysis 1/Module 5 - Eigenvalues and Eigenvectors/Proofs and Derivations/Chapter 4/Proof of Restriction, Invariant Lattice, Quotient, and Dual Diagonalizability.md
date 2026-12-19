---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with $n := \dim V \ge 0$ and [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$. Taking [[Proof of Algebraic Properties of Fn|coordinate space]] $V = \mathbb{F}^3$ over $\mathbb{F}$ with $T(x_1, x_2, x_3) := (2x_1, 2x_2, 5x_3)$ and $T$-invariant subspace $U := \operatorname{span}(e_1 + e_2, e_3)$—where $T|_U$ is diagonalizable in $(e_1 + e_2, e_3)$, $U = \operatorname{span}(e_1 + e_2) \oplus \operatorname{span}(e_3) \subseteq E(2, T) \oplus E(5, T)$, $T/U$ is diagonalizable in $(e_1 + U)$, and $T'$ is diagonalizable in the dual basis $(\varphi_1, \varphi_2, \varphi_3)$—supplies an explicit non-degenerate witness satisfying all four parts simultaneously.

If $n = \dim V = 0$, then $V = \{0_V\}$, $U = \{0_V\}$, $V/U \cong \{0_V\}$, and [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|dual space]] $V' = \{0_{V'}\}$ all have dimension $0$, so $T$, $T|_U$, $T/U$, and $T'$ all act on $0$-dimensional spaces and are vacuously [[Chapter 4 - Diagonalizable Operators|diagonalizable]]. Assume henceforth that $n \ge 1$.

---
### Part 1 (Restriction Diagonalizability)
Suppose $T$ is diagonalizable and $U$ is a $T$-invariant subspace of $V$. By [[Proof of Monotonicity of Subspace Dimension|monotonicity of subspace dimension]], $U$ is finite-dimensional, and by item 1 of [[Proof of Canonical Invariant Subspaces of a Linear Operator|canonical invariant subspaces]], $T|_U \in \mathcal{L}(U)$. If $\dim U = 0$, then $T|_U$ is vacuously diagonalizable. Assume $\dim U \ge 1$.

By [[Proof of Minimal-Polynomial Characterization of Diagonalizability|the minimal-polynomial characterization of diagonalizability]], the minimal polynomial $p_T \in \mathcal{P}(\mathbb{F})$ factors as:
$$
\begin{gather}
p_T(z) = (z - \lambda_1)(z - \lambda_2)\cdots(z - \lambda_m) \qquad (z \in \mathbb{F}) \tag{1}
\end{gather}
$$
for distinct scalars $\lambda_1, \dots, \lambda_m \in \mathbb{F}$ ($m \ge 1$). By item 1 of [[Proof of Minimal Polynomial Divisibility for Restrictions and Quotients|minimal polynomial divisibility for restrictions]], $p_{T|_U}$ divides $p_T$ in $\mathcal{P}(\mathbb{F})$, so $p_T = f \, p_{T|_U}$ for some $f \in \mathcal{P}(\mathbb{F})$. Because $\dim U \ge 1$, $\deg p_{T|_U} \ge 1$, and by unique irreducible factorization in $\mathcal{P}(\mathbb{F})$ ([[Proof of Unique Linear Factorization of Complex Polynomials|over $\mathbb{C}$]] or [[Proof of Unique Irreducible Factorization of Polynomials over R|over $\mathbb{R}$]]) applied to step 1, the monic divisor $p_{T|_U}$ of $p_T$ must equal a product of distinct linear factors $(z - \lambda_{k_1})\cdots(z - \lambda_{k_r})$ ($1 \le r \le m$). Applying [[Proof of Minimal-Polynomial Characterization of Diagonalizability|the minimal-polynomial characterization of diagonalizability]] to $T|_U \in \mathcal{L}(U)$ proves that $T|_U$ is diagonalizable.

---
### Part 2 (Invariant Subspace Lattice Decomposition)
Assume $T$ is diagonalizable with distinct eigenvalues $\lambda_1, \dots, \lambda_m \in \mathbb{F}$ ($m \ge 1$), and let $U$ be a subspace of $V$.

- **Sufficiency ($\Longleftarrow$):** Suppose there exist subspaces $U_1, \dots, U_m$ of $V$ such that $U_k \subseteq E(\lambda_k, T)$ for each $k \in \{1, \dots, m\}$ and $U = U_1 \oplus \cdots \oplus U_m$. Let $u \in U$ be arbitrary, and write $u = u_1 + \cdots + u_m$ with $u_k \in U_k \subseteq E(\lambda_k, T)$ for each $k$. By linearity of $T$:
$$
\begin{gather}
Tu = \sum_{k=1}^m T u_k = \sum_{k=1}^m \lambda_k u_k \in U_1 + \cdots + U_m = U, \tag{2}
\end{gather}
$$
  because each $U_k$ is a subspace containing $\lambda_k u_k$. Step 2 proves that $U$ is invariant under $T$.

- **Necessity ($\Longrightarrow$) and Uniqueness:** Assume $U$ is invariant under $T$. By Part 1, $T|_U \in \mathcal{L}(U)$ is diagonalizable.
  - If $\dim U = 0$ (i.e., $U = \{0_V\}$), setting $U_k := \{0_V\} = U \cap E(\lambda_k, T) \subseteq E(\lambda_k, T)$ yields $U = U_1 \oplus \cdots \oplus U_m$.
  - If $\dim U \ge 1$, then by [[Proof of Equivalent Geometric Characterizations of Diagonalizability|the geometric characterization of diagonalizability]] applied to $T|_U$, $U$ is the direct sum of the eigenspaces of $T|_U$. Because $(T|_U)u = Tu$ for all $u \in U$, every eigenvalue $\mu$ of $T|_U$ is an eigenvalue of $T$, so $\sigma(T|_U) \subseteq \sigma(T) = \{\lambda_1, \dots, \lambda_m\}$; moreover, for every $k \in \{1, \dots, m\}$,
$$
\begin{gather}
E(\lambda_k, T|_U) = \{u \in U : Tu = \lambda_k u\} = U \cap E(\lambda_k, T) \subseteq E(\lambda_k, T), \tag{3}
\end{gather}
$$
    where $U \cap E(\lambda_k, T) = \{0_V\}$ whenever $\lambda_k \notin \sigma(T|_U)$. Setting $U_k := U \cap E(\lambda_k, T)$ for $k \in \{1, \dots, m\}$ and noting that [[Proof of Zero-Representation Criterion for Direct Sums|adding $\{0_V\}$ summands preserves direct sums]] yields:
$$
\begin{gather}
U = \bigoplus_{\mu \in \sigma(T|_U)} E(\mu, T|_U) = \bigoplus_{k=1}^m \big(U \cap E(\lambda_k, T)\big) = U_1 \oplus \cdots \oplus U_m. \tag{4}
\end{gather}
$$
  To verify uniqueness of $U_k$, suppose $W_1, \dots, W_m$ are subspaces with $W_k \subseteq E(\lambda_k, T)$ and $U = W_1 \oplus \cdots \oplus W_m$. Immediately $W_k \subseteq U \cap E(\lambda_k, T)$ for each $k$. Conversely, let $u \in U \cap E(\lambda_k, T)$, and write $u = w_1 + \cdots + w_m$ with $w_j \in W_j \subseteq E(\lambda_j, T)$. Because $u$ also writes as $0_V + \cdots + u + \cdots + 0_V$ (with $u$ in position $k$) inside the [[Proof of Direct Sum of Eigenspaces and Geometric Multiplicity Bound|direct sum]] $E(\lambda_1, T) \oplus \cdots \oplus E(\lambda_m, T)$, uniqueness of direct-sum representations forces $w_k = u$ and $w_j = 0_V$ for $j \neq k$, proving $u \in W_k$. Thus $W_k = U \cap E(\lambda_k, T)$ for every $k \in \{1, \dots, m\}$.

---
### Part 3 (Quotient Diagonalizability)
Suppose $T$ is diagonalizable and $U$ is a $T$-invariant subspace of $V$. By [[Proof of Dimension of a Quotient Space|the quotient dimension formula]] and item 2 of [[Proof of Well-Definedness, Linearity, and Spectral Inclusion of Quotient Operators|quotient operator linearity]], $V/U$ is finite-dimensional and $T/U \in \mathcal{L}(V/U)$. If $\dim(V/U) = 0$ (i.e., $U = V$), then $T/U$ acts on a $0$-dimensional space and is vacuously diagonalizable. Assume $\dim(V/U) \ge 1$.

By [[Proof of Minimal-Polynomial Characterization of Diagonalizability|the minimal-polynomial characterization of diagonalizability]], $p_T$ factors as in step 1 into distinct linear factors. By item 2 of [[Proof of Minimal Polynomial Divisibility for Restrictions and Quotients|minimal polynomial divisibility for quotients]], $p_{T/U}$ divides $p_T$ in $\mathcal{P}(\mathbb{F})$. Just as in Part 1, unique irreducible factorization in $\mathcal{P}(\mathbb{F})$ forces the monic polynomial $p_{T/U}$ (of degree $\ge 1$) to equal a product of distinct linear factors over $\mathbb{F}$. Applying [[Proof of Minimal-Polynomial Characterization of Diagonalizability|the minimal-polynomial characterization of diagonalizability]] to $T/U \in \mathcal{L}(V/U)$ proves that $T/U$ is diagonalizable.

---
### Part 4 (Duality Equivalence)
By Proposition 2 of [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|dual space dimension]], $V'$ is finite-dimensional with $\dim V' = \dim V = n \ge 1$, and by Proposition 1 of [[Proof of Algebraic Properties of Dual Maps|dual map linearity]], $T' \in \mathcal{L}(V')$. By item 2 of [[Proof of Minimal Polynomial under Similarity, Duality, and Complexification|minimal polynomial invariance under duality]]:
$$
\begin{gather}
p_{T'} = p_T \qquad \text{in } \mathcal{P}(\mathbb{F}). \tag{5}
\end{gather}
$$
By step 5, $p_T$ equals a product of distinct linear factors over $\mathbb{F}$ if and only if $p_{T'}$ equals a product of distinct linear factors over $\mathbb{F}$. Applying [[Proof of Minimal-Polynomial Characterization of Diagonalizability|the minimal-polynomial characterization of diagonalizability]] to $T \in \mathcal{L}(V)$ and $T' \in \mathcal{L}(V')$ proves that $T$ is diagonalizable if and only if $T'$ is diagonalizable. (Equivalently, since [[Proof that the Matrix of the Dual Map Is the Transpose|the matrix of the dual map is the transpose]] and $D^{\mathrm{t}} = D$ for any diagonal matrix $D$, $\mathcal{M}\big(T, (v_1, \dots, v_n)\big)$ is diagonal if and only if $\mathcal{M}\big(T', (\varphi_1, \dots, \varphi_n)\big)$ is diagonal in the dual basis $\varphi_1, \dots, \varphi_n$ of $V'$, where $\mathcal{M}(T) = \big(\mathcal{M}(T')\big)^{\mathrm{t}}$ via double duality or [[Proof of Algebraic Properties of Matrix Transposition|transpose involution]].)
$$\textbf{Q.E.D.}$$