---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with $n := \dim V \ge 0$ and [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $T \in \mathcal{L}(V)$ be a linear operator on $V$ with [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial|minimal polynomial]] $p_T \in \mathcal{P}(\mathbb{F})$. Taking the coordinate space [[Proof of Algebraic Properties of Fn|$V = \mathbb{F}^3$]] over $\mathbb{F}$ with $T(x_1, x_2, x_3) := (2x_1, 2x_2, 5x_3)$—where $T$ is diagonalizable with distinct eigenvalues $2, 5$ and minimal polynomial $p_T(z) = (z - 2)(z - 5)$—supplies an explicit non-degenerate witness satisfying both directions simultaneously.

---
### Boundary Case ($\dim V = 0$)
If $\dim V = 0$, then $V = \{0_V\}$ and $T = 0_{\mathcal{L}(\{0_V\})}$ is [[Chapter 4 - Diagonalizable Operators|vacuously diagonalizable]] with the empty $0$-by-$0$ matrix, while $p_T = 1_{\mathbb{F}}$ is the empty product ($m = 0$) of distinct linear factors. Assume henceforth that $n := \dim V \ge 1$, so $I_V \neq 0_{\mathcal{L}(V)}$ and $\deg p_T \ge 1$.

---
### Forward Implication ($T$ Diagonalizable $\implies$ $p_T$ Splits into Distinct Linear Factors)
Assume $T$ is diagonalizable. By the [[Proof of Equivalent Geometric Characterizations of Diagonalizability|geometric characterizations of diagonalizability]], $V$ has a basis $v_1, \dots, v_n$ consisting of eigenvectors of $T$. In particular, $T$ has at least one eigenvalue ($v_1 \neq 0_V$ is an eigenvector); let $\lambda_1, \dots, \lambda_m \in \mathbb{F}$ ($m \ge 1$) denote the distinct eigenvalues of $T$. Define the monic polynomial $q \in \mathcal{P}(\mathbb{F})$ by:
$$
\begin{gather}
q(z) := (z - \lambda_1)(z - \lambda_2)\cdots(z - \lambda_m) \qquad (z \in \mathbb{F}). \tag{1}
\end{gather}
Fix any $j \in \{1, \dots, n\}$. Because $v_j$ is an eigenvector of $T$, there exists $k \in \{1, \dots, m\}$ such that $(T - \lambda_k I_V)v_j = 0_V$. Using commutativity and multiplicativity of [[Proof of Algebraic Properties of Operator Polynomial Evaluation|operator polynomial evaluation]], rearrange the factors in $q(T)$ so that $(T - \lambda_k I_V)$ acts first on $v_j$:
$$
\begin{gather}
q(T)v_j = \left(\prod_{\substack{r=1 \\ r \neq k}}^m (T - \lambda_r I_V)\right)(T - \lambda_k I_V)v_j = \left(\prod_{\substack{r=1 \\ r \neq k}}^m (T - \lambda_r I_V)\right)(0_V) = 0_V. \tag{2}
\end{gather}
Because $q(T) \in \mathcal{L}(V)$ vanishes on every vector of the basis $v_1, \dots, v_n$ by step 2, the [[Proof of the Linear Map Lemma|Linear Map Lemma]] (or [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linearity]]) implies $q(T) = 0_{\mathcal{L}(V)}$. By the [[Proof of Divisibility Characterization of Annihilating Polynomials|divisibility characterization of annihilating polynomials]], $p_T$ divides $q$ in $\mathcal{P}(\mathbb{F})$.

Conversely, since [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial|eigenvalues are zeros of the minimal polynomial]], $p_T(\lambda_k) = 0_{\mathbb{F}}$ for every $k \in \{1, \dots, m\}$. Verify by induction on $r \in \{1, \dots, m\}$ that $(z - \lambda_1)\cdots(z - \lambda_r)$ divides $p_T(z)$ in $\mathcal{P}(\mathbb{F})$:
- For $r = 1$, $p_T(\lambda_1) = 0_{\mathbb{F}}$ implies $p_T(z) = (z - \lambda_1)h_1(z)$ for some $h_1 \in \mathcal{P}(\mathbb{F})$ by the [[Proof of the Factor Theorem|Factor Theorem]].
- If $p_T(z) = (z - \lambda_1)\cdots(z - \lambda_r)h_r(z)$ for $1 \le r < m$, evaluating at $z = \lambda_{r+1}$ gives $0_{\mathbb{F}} = (\lambda_{r+1} - \lambda_1)\cdots(\lambda_{r+1} - \lambda_r)h_r(\lambda_{r+1})$. Because $\lambda_1, \dots, \lambda_m$ are distinct, $\prod_{s=1}^r (\lambda_{r+1} - \lambda_s) \neq 0_{\mathbb{F}}$, forcing $h_r(\lambda_{r+1}) = 0_{\mathbb{F}}$; if $\deg h_r = 0$ then $h_r = 0_{\mathcal{P}(\mathbb{F})}$ (impossible since $p_T \neq 0_{\mathcal{P}(\mathbb{F})}$), so the [[Proof of the Factor Theorem|Factor Theorem]] factors $h_r(z) = (z - \lambda_{r+1})h_{r+1}(z)$, advancing the induction.

At $r = m$, $q(z) = (z - \lambda_1)\cdots(z - \lambda_m)$ divides $p_T(z)$. Since $p_T$ divides $q$ and $q$ divides $p_T$, [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|polynomial degree arithmetic]] gives $\deg p_T = \deg q = m$, and comparing leading coefficients of the two monic polynomials forces $p_T = q$.

---
### Converse Implication ($p_T$ Splits into Distinct Linear Factors $\implies$ $T$ Diagonalizable)
Prove by strong induction on $m \ge 1$ (across all finite-dimensional vector spaces $W$ over $\mathbb{F}$ with $\dim W \ge 1$ and all operators $S \in \mathcal{L}(W)$) that if $p_S(z) = (z - \lambda_1)\cdots(z - \lambda_m)$ for distinct scalars $\lambda_1, \dots, \lambda_m \in \mathbb{F}$, then $S$ is diagonalizable.

- **Base Case ($m = 1$):** If $p_S(z) = z - \lambda_1$, then $S - \lambda_1 I_W = p_S(S) = 0_{\mathcal{L}(W)}$, so $S = \lambda_1 I_W$. Choosing any [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|basis]] $w_1, \dots, w_d$ of $W$ gives $S w_k = \lambda_1 w_k$ for all $k$, so $\mathcal{M}\big(S, (w_1, \dots, w_d)\big)$ is diagonal.
- **Inductive Step ($m > 1$):** Fix $m > 1$ and assume the claim holds for every finite-dimensional space $W$ ($\dim W \ge 1$) and every operator $R \in \mathcal{L}(W)$ whose minimal polynomial is a product of $d$ distinct linear factors with $1 \le d < m$. Suppose $S \in \mathcal{L}(W)$ ($\dim W \ge 1$) satisfies:
$$
\begin{gather}
p_S(z) = (z - \lambda_1)(z - \lambda_2)\cdots(z - \lambda_m) \tag{3}
\end{gather}
$$
  for distinct scalars $\lambda_1, \dots, \lambda_m \in \mathbb{F}$. Set $U := \operatorname{range}(S - \lambda_m I_W)$. Since [[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials|ranges of operator polynomials are invariant]] (applied to $z - \lambda_m$), $U$ is invariant under $S$, so $S|_U \in \mathcal{L}(U)$ as a [[Proof of Canonical Invariant Subspaces of a Linear Operator|restricted operator on an invariant subspace]]. Moreover, $U \neq \{0_W\}$ (hence $\dim U \ge 1$), for otherwise $S - \lambda_m I_W = 0_{\mathcal{L}(W)}$ would contradict $\deg p_S = m > 1$.

  Define $r(z) := (z - \lambda_1)\cdots(z - \lambda_{m-1}) \in \mathcal{P}(\mathbb{F})$. For every $u \in U$, writing $u = (S - \lambda_m I_W)w$ ($w \in W$) and using step 3 with [[Proof of Algebraic Properties of Operator Polynomial Evaluation|multiplicativity of operator polynomial evaluation]] yields:
$$
\begin{gather}
r(S|_U)u = (S - \lambda_1 I_W)\cdots(S - \lambda_{m-1} I_W)(S - \lambda_m I_W)w = p_S(S)w = 0_W. \tag{4}
\end{gather}
$$
  Step 4 shows $r(S|_U) = 0_{\mathcal{L}(U)}$, so $p_{S|_U}$ divides $r$ in $\mathcal{P}(\mathbb{F})$ by the [[Proof of Divisibility Characterization of Annihilating Polynomials|divisibility characterization of annihilating polynomials]]. Writing $r = f \, p_{S|_U}$ ($f \in \mathcal{P}(\mathbb{F})$), unique irreducible factorization in $\mathcal{P}(\mathbb{F})$ ([[Proof of Unique Linear Factorization of Complex Polynomials|over $\mathbb{C}$]] or [[Proof of Unique Irreducible Factorization of Polynomials over R|over $\mathbb{R}$]]) forces the monic polynomial $p_{S|_U}$ of degree $d := \deg p_{S|_U} \ge 1$ to be a product of $d$ distinct linear factors from $\{z - \lambda_1, \dots, z - \lambda_{m-1}\}$, with $1 \le d \le m - 1 < m$. By the inductive hypothesis, $S|_U$ is diagonalizable, yielding a [[Proof of Equivalent Geometric Characterizations of Diagonalizability|basis of eigenvectors]] $u_1, \dots, u_M$ of $U$ ($M := \dim U \ge 1$) for $S|_U$ (hence for $S$).

  Next prove $U \cap \operatorname{null}(S - \lambda_m I_W) = \{0_W\}$. Suppose $u \in U \cap \operatorname{null}(S - \lambda_m I_W)$. Then $S u = \lambda_m u$, while $r(S)u = r(S|_U)u = 0_W$ by step 4. If $u \neq 0_W$, then [[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials|evaluating the operator polynomial on an eigenvector]] gives $r(S)u = r(\lambda_m)u$, forcing:
$$
\begin{gather}
0_W = r(\lambda_m)u = (\lambda_m - \lambda_1)\cdots(\lambda_m - \lambda_{m-1})u. \tag{5}
\end{gather}
$$
  Because $\lambda_1, \dots, \lambda_m$ are distinct, $(\lambda_m - \lambda_1)\cdots(\lambda_m - \lambda_{m-1}) \neq 0_{\mathbb{F}}$, so step 5 contradicts $u \neq 0_W$ by [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary vector space arithmetic]]. Thus $U \cap \operatorname{null}(S - \lambda_m I_W) = \{0_W\}$.

  By the [[Proof of Intersection Criterion for Direct Sums of Two Subspaces|intersection criterion for direct sums]], $U + \operatorname{null}(S - \lambda_m I_W)$ is a direct sum. Applying the [[Proof of Subadditivity of Dimension and Direct-Sum Equality Criterion|dimension formula for direct sums]] and the [[Proof of the Fundamental Theorem of Linear Maps|Fundamental Theorem of Linear Maps]] to $S - \lambda_m I_W$ yields:
$$
\begin{gather}
\dim\big(U \oplus \operatorname{null}(S - \lambda_m I_W)\big) = \dim \operatorname{range}(S - \lambda_m I_W) + \dim \operatorname{null}(S - \lambda_m I_W) = \dim W. \tag{6}
\end{gather}
$$
  By step 6, since [[Proof that a Subspace of Full Dimension Equals the Ambient Space|a subspace of full dimension equals the ambient space]], $W = U \oplus \operatorname{null}(S - \lambda_m I_W)$. Let $w_1, \dots, w_N$ be a [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|basis]] of $\operatorname{null}(S - \lambda_m I_W) = E(\lambda_m, S)$ (note $N \ge 1$ since $\lambda_m \in \sigma(S)$ as a [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial|zero of the minimal polynomial]], so every $w_j$ is an eigenvector of $S$). By [[Proof of Concatenation of Bases for Direct Sums|concatenating bases for direct sums]], $u_1, \dots, u_M, w_1, \dots, w_N$ is a basis of $W$ consisting of eigenvectors of $S$. Hence $S$ is [[Proof of Equivalent Geometric Characterizations of Diagonalizability|diagonalizable]], closing the induction.

Applying the inductive conclusion to $W = V$ and $S = T$ completes the proof.
$$\textbf{Q.E.D.}$$