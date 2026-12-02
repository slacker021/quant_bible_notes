---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with $n := \dim V \ge 0$ and additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $T \in \mathcal{L}(V)$ be a linear operator on $V$ with minimal polynomial $p_T \in \mathcal{P}(\mathbb{F})$ ([[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial]]). Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with the standard basis $(e_1, e_2)$ and $T(x_1, x_2) := (2x_1 + x_2, 2x_2)$—where $\mathcal{M}(T) = \begin{pmatrix} 2 & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 2 \end{pmatrix}$ is upper triangular and $p_T(z) = (z - 2)^2$ splits completely over $\mathbb{F}$—supplies an explicit non-degenerate witness satisfying both directions simultaneously.

---
### Boundary Case ($\dim V = 0$)
If $\dim V = 0$, then $V = \{0_V\}$ and $T = 0_{\mathcal{L}(\{0_V\})}$. The constant monic polynomial $1_{\mathbb{F}}$ satisfies $1_{\mathbb{F}}(T) = I_{\{0_V\}} = 0_{\mathcal{L}(\{0_V\})}$, so $p_T = 1_{\mathbb{F}}$ splits vacuously as an empty product of linear factors, while the empty basis of $V$ yields the unique empty $0$-by-$0$ matrix, which is vacuously upper triangular ([[Chapter 3 - Upper-Triangular Matrices]]). Assume henceforth that $n := \dim V \ge 1$, so $I_V \neq 0_{\mathcal{L}(V)}$ and $m := \deg p_T \ge 1$.

---
### Forward Implication (Upper-Triangular Matrix $\implies$ $p_T$ Splits Over $\mathbb{F}$)
Suppose $T$ has an upper-triangular matrix $\mathcal{M}\big(T, (v_1, \dots, v_n)\big)$ with respect to some basis $v_1, \dots, v_n$ of $V$, with main diagonal entries $\alpha_1, \dots, \alpha_n \in \mathbb{F}$. Define the monic polynomial $q \in \mathcal{P}(\mathbb{F})$ by:
$$
\begin{gather}
q(z) := (z - \alpha_1)(z - \alpha_2)\cdots(z - \alpha_n) \qquad (z \in \mathbb{F}). \tag{1}
\end{gather}
By part 2 of [[Proof of Algebraic Properties of Operator Polynomial Evaluation]] and [[Proof of Annihilating Polynomial of an Upper-Triangular Operator]], $q(T) = (T - \alpha_1 I_V)\cdots(T - \alpha_n I_V) = 0_{\mathcal{L}(V)}$. By [[Proof of Divisibility Characterization of Annihilating Polynomials]], $p_T$ divides $q$ in $\mathcal{P}(\mathbb{F})$, so there exists $s \in \mathcal{P}(\mathbb{F})$ such that $q = s\, p_T$. Because $q$ and $p_T$ are monic, comparing leading coefficients ([[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials]]) shows that $s$ is also monic.

- If $\mathbb{F} = \mathbb{C}$, then [[Proof of Unique Linear Factorization of Complex Polynomials]] directly factors $p_T$ as $(z - \lambda_1)\cdots(z - \lambda_m)$ for scalars $\lambda_1, \dots, \lambda_m \in \mathbb{C}$.
- If $\mathbb{F} = \mathbb{R}$, apply [[Proof of Unique Irreducible Factorization of Polynomials over R]] to factor $p_T$ (and $s$, whenever $\deg s \ge 1$) into monic degree-$1$ polynomials and monic irreducible quadratic polynomials over $\mathbb{R}$. Multiplying those factorizations produces a factorization of $q$ into monic irreducibles over $\mathbb{R}$. By uniqueness of irreducible factorization in [[Proof of Unique Irreducible Factorization of Polynomials over R]] applied to step 1, $q$ admits no irreducible quadratic factors over $\mathbb{R}$; hence $p_T$ admits no irreducible quadratic factors either and equals $(z - \lambda_1)\cdots(z - \lambda_m)$ for some $\lambda_1, \dots, \lambda_m \in \mathbb{R}$.

---
### Converse Implication ($p_T$ Splits Over $\mathbb{F}$ $\implies$ Upper-Triangular Matrix)
Prove by strong induction on $m := \deg p_T \ge 1$ (across all finite-dimensional vector spaces $W$ over $\mathbb{F}$ with $\dim W \ge 1$ and all operators $S \in \mathcal{L}(W)$) that if $p_S(z) = (z - \lambda_1)\cdots(z - \lambda_m)$ for some $\lambda_1, \dots, \lambda_m \in \mathbb{F}$, then $S$ has an upper-triangular matrix with respect to some basis of $W$.

- *Base Case ($m = 1$):* If $p_S(z) = z - \lambda_1$, then $S - \lambda_1 I_W = p_S(S) = 0_{\mathcal{L}(W)}$, so $S = \lambda_1 I_W$. Choosing any basis $w_1, \dots, w_d$ of $W$ ([[Chapter 2 - Bases]]), each $k \in \{1, \dots, d\}$ satisfies $S w_k = \lambda_1 w_k \in \operatorname{span}(w_1, \dots, w_k)$. By [[Proof of Equivalent Flag Conditions for Upper-Triangular Matrices]], $\mathcal{M}\big(S, (w_1, \dots, w_d)\big)$ is upper triangular.
- *Inductive Step ($m > 1$):* Fix $m > 1$ and assume the claim holds for every finite-dimensional space $W$ ($\dim W \ge 1$) and every operator $R \in \mathcal{L}(W)$ whose minimal polynomial splits into fewer than $m$ linear factors over $\mathbb{F}$. Let $S \in \mathcal{L}(W)$ ($\dim W \ge 1$) satisfy:
$$
\begin{gather}
p_S(z) = (z - \lambda_1)(z - \lambda_2)\cdots(z - \lambda_m) \qquad (\lambda_1, \dots, \lambda_m \in \mathbb{F}). \tag{2}
\end{gather}
  Define the subspace $U := \operatorname{range}(S - \lambda_m I_W)$ of $W$. By item 2 of [[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials]] (with polynomial $z - \lambda_m$), $U$ is invariant under $S$, so $S|_U \in \mathcal{L}(U)$ by item 1 of [[Proof of Canonical Invariant Subspaces of a Linear Operator]]. Moreover, $U \neq \{0_W\}$ (hence $\dim U \ge 1$): if $U = \{0_W\}$, then $S - \lambda_m I_W = 0_{\mathcal{L}(W)}$, contradicting $\deg p_S = m > 1$.

  Let $u \in U$ be arbitrary. Then $u = (S - \lambda_m I_W)w$ for some $w \in W$. Using step 2 and part 2 of [[Proof of Algebraic Properties of Operator Polynomial Evaluation]]:
$$
\begin{gather}
(S|_U - \lambda_1 I_U)\cdots(S|_U - \lambda_{m-1} I_U)u = (S - \lambda_1 I_W)\cdots(S - \lambda_{m-1} I_W)(S - \lambda_m I_W)w = p_S(S)w = 0_W. \tag{3}
\end{gather}
  Set $r(z) := (z - \lambda_1)\cdots(z - \lambda_{m-1}) \in \mathcal{P}(\mathbb{F})$. Step 3 shows $r(S|_U) = 0_{\mathcal{L}(U)}$, so $p_{S|_U}$ divides $r$ in $\mathcal{P}(\mathbb{F})$ by [[Proof of Divisibility Characterization of Annihilating Polynomials]]. As established in the forward direction via unique irreducible factorization, every monic divisor of $r$ splits completely into linear factors over $\mathbb{F}$; hence $p_{S|_U}$ splits into $d := \deg p_{S|_U}$ linear factors over $\mathbb{F}$ with $1 \le d \le \deg r = m - 1 < m$.

  By the inductive hypothesis applied to $S|_U \in \mathcal{L}(U)$, there exists a basis $u_1, \dots, u_M$ of $U$ ($M := \dim U \ge 1$) with respect to which $\mathcal{M}\big(S|_U, (u_1, \dots, u_M)\big)$ is upper triangular. By [[Proof of Equivalent Flag Conditions for Upper-Triangular Matrices]]:
$$
\begin{gather}
S u_k = (S|_U)(u_k) \in \operatorname{span}(u_1, \dots, u_k) \qquad \text{for every } k \in \{1, \dots, M\}. \tag{4}
\end{gather}
  Because $u_1, \dots, u_M$ is linearly independent in $W$, [[Proof that Every Linearly Independent List Extends to a Basis]] yields vectors $w_1, \dots, w_N \in W$ ($N \ge 0$, possibly empty if $U = W$) such that $u_1, \dots, u_M, w_1, \dots, w_N$ is a basis of $W$. For each $k \in \{1, \dots, N\}$ (when $N \ge 1$), the definition of $U = \operatorname{range}(S - \lambda_m I_W)$ gives $(S - \lambda_m I_W) w_k \in U = \operatorname{span}(u_1, \dots, u_M)$, so:
$$
\begin{gather}
S w_k = (S - \lambda_m I_W) w_k + \lambda_m w_k \in \operatorname{span}(u_1, \dots, u_M, w_1, \dots, w_k). \tag{5}
\end{gather}
  Combining step 4 and step 5 and applying [[Proof of Equivalent Flag Conditions for Upper-Triangular Matrices]] to the basis $u_1, \dots, u_M, w_1, \dots, w_N$ of $W$ proves that $\mathcal{M}\big(S, (u_1, \dots, u_M, w_1, \dots, w_N)\big)$ is upper triangular, closing the induction.

Applying the inductive result to $W = V$ and $S = T$ completes the proof.
$$\textbf{Q.E.D.}$$