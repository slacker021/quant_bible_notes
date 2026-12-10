---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|additive identity]] $0_V \in V$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$. Taking $V = \mathbb{R}^3$ [[Proof of Algebraic Properties of Fn|over]] $\mathbb{R}$ with $T(x_1, x_2, x_3) := (x_1, -x_3, x_2)$—where $\operatorname{span}(e_2, e_3)$ is a two-dimensional $T$-invariant subspace while $\operatorname{span}(e_1)$ is a one-dimensional $T$-invariant subspace—supplies an explicit non-degenerate witness satisfying both parts simultaneously.

---
### Part 1 (Two-Dimensional Invariant Subspace Whenever $\dim V \ge 2$)
Assume $\dim V \ge 2$. If $\dim V = 2$, then $W := V$ is a [[Proof of Canonical Invariant Subspaces of a Linear Operator|canonical $T$-invariant subspace]] of $V$ with $\dim W = 2$. Assume henceforth that $\dim V \ge 3$.

1. **Case $\mathbb{F} = \mathbb{C}$:**
   Because $\dim V \ge 3 \ge 1$, $T$ has an [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces|eigenvalue]] $\lambda_1 \in \mathbb{C}$ and a corresponding eigenvector $v_1 \in V \setminus \{0_V\}$. Set $U := \operatorname{span}(v_1)$. By the [[Proof of One-Dimensional Invariant Subspace Correspondence|one-dimensional invariant subspace correspondence]], $U$ is a $T$-invariant subspace of dimension $1$. By the [[Proof of Dimension of a Quotient Space|dimension formula for quotient spaces]], the quotient space $V/U$ is finite-dimensional with:
$$
\begin{gather}
\dim(V/U) = \dim V - \dim U = \dim V - 1 \ge 2 \ge 1. \tag{1}
\end{gather}
   The [[Proof of Well-Definedness, Linearity, and Spectral Inclusion of Quotient Operators|quotient operator]] $T/U$ belongs to $\mathcal{L}(V/U)$. Applying [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces|existence of eigenvalues on finite-dimensional complex vector spaces]] to $T/U$ on the nonzero finite-dimensional complex space $V/U$ (using step 1) yields an eigenvalue $\lambda_2 \in \mathbb{C}$ of $T/U$ and a nonzero coset $v_2 + U \in V/U \setminus \{0_{V/U}\}$ (meaning $v_2 \notin U$) such that:
$$
\begin{gather}
T v_2 + U = (T/U)(v_2 + U) = \lambda_2(v_2 + U) = \lambda_2 v_2 + U. \tag{2}
\end{gather}
   By the [[Proof of Equality and Disjointness Criterion for Translates|equality criterion for translates]], step 2 implies $T v_2 - \lambda_2 v_2 \in U = \operatorname{span}(v_1)$, so there exists $\alpha \in \mathbb{C}$ such that $T v_2 = \alpha v_1 + \lambda_2 v_2$. Define $W := \operatorname{span}(v_1, v_2)$. Because $v_1 \neq 0_V$ and $v_2 \notin \operatorname{span}(v_1)$, the [[Proof of Elementary Characterizations of Linear Independence|linear independence criterion]] ensures that $v_1, v_2$ is linearly independent, so $\dim W = 2$. Moreover, for any $c_1 v_1 + c_2 v_2 \in W$ ($c_1, c_2 \in \mathbb{C}$):
$$
\begin{gather}
T(c_1 v_1 + c_2 v_2) = c_1 \lambda_1 v_1 + c_2(\alpha v_1 + \lambda_2 v_2) = (c_1 \lambda_1 + c_2 \alpha)v_1 + (c_2 \lambda_2)v_2 \in W, \tag{3}
\end{gather}
   proving that $W$ is $T$-invariant of dimension $2$.

2. **Case $\mathbb{F} = \mathbb{R}$:**
   Let $p_T \in \mathcal{P}(\mathbb{R})$ be the [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial|minimal polynomial]] of $T$. Because $\dim V \ge 3$, $I_V \neq 0_{\mathcal{L}(V)}$, so $\deg p_T \ge 1$. By [[Proof of Unique Irreducible Factorization of Polynomials over R|unique irreducible factorization over $\mathbb{R}$]], $p_T$ factors in $\mathcal{P}(\mathbb{R})$ into monic linear factors and monic irreducible quadratic factors $z^2 + bz + c$ ($b^2 < 4c$). Examine two exhaustive subcases:
   - **Subcase 2a ($p_T$ has an irreducible quadratic factor $z^2 + bz + c$ with $b^2 < 4c$):**
     Write $p_T(z) = q(z)(z^2 + bz + c)$ for a monic polynomial $q \in \mathcal{P}(\mathbb{R})$ of [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|degree]] $\deg p_T - 2 < \deg p_T$. By minimality of $\deg p_T$, $q(T) \neq 0_{\mathcal{L}(V)}$, so there exists $v \in V$ such that $w := q(T)v \neq 0_V$. Using the [[Proof of Algebraic Properties of Operator Polynomial Evaluation|multiplicativity of operator polynomial evaluation]]:
$$
\begin{gather}
(T^2 + bT + cI_V)w = (T^2 + bT + cI_V)q(T)v = p_T(T)v = 0_V, \tag{4}
\end{gather}
     placing $w \in N \setminus \{0_V\}$ where $N := \operatorname{null}(T^2 + bT + cI_V)$. As shown in the [[Proof of Even-Dimensionality of Irreducible Quadratic Null Spaces over R|analysis of irreducible quadratic null spaces]], the restriction $T|_N$ has no real eigenvalues, so $T w$ cannot be a scalar multiple of $w$. Because $w \neq 0_V$, the [[Proof of Elementary Characterizations of Linear Independence|linear independence criterion]] implies that $w, Tw$ is linearly independent, so $W := \operatorname{span}(w, Tw)$ has $\dim W = 2$. Furthermore, step 4 gives $T(Tw) = T^2 w = -b Tw - cw \in W$, so $T(c_1 w + c_2 Tw) = (-c c_2)w + (c_1 - b c_2)Tw \in W$ for all $c_1, c_2 \in \mathbb{R}$, confirming that $W$ is $T$-invariant of dimension $2$.
   - **Subcase 2b ($p_T$ has no irreducible quadratic factors):**
     Then $p_T$ factors completely into monic linear factors over $\mathbb{R}$: $p_T(z) = (z - \mu_1)\cdots(z - \mu_k)$ with $k = \deg p_T \ge 1$ and $\mu_1, \dots, \mu_k \in \mathbb{R}$. By the [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial|identification of eigenvalues with zeros of the minimal polynomial]], $\lambda_1 := \mu_1 \in \sigma(T)$ with eigenvector $v_1 \in V \setminus \{0_V\}$. Set $U := \operatorname{span}(v_1)$, which is $1$-dimensional and $T$-invariant. As in step 1, $\dim(V/U) = \dim V - 1 \ge 2$, so $\deg p_{T/U} \ge 1$. By [[Proof of Minimal Polynomial Divisibility for Restrictions and Quotients|minimal polynomial divisibility for quotients]], $p_{T/U}$ divides $p_T$ in $\mathcal{P}(\mathbb{R})$ (and hence in $\mathcal{P}(\mathbb{C})$). By [[Proof of Unique Linear Factorization of Complex Polynomials|unique linear factorization of complex polynomials]], $p_{T/U}$ has a zero $\lambda_2 \in \mathbb{C}$, which must also satisfy $p_T(\lambda_2) = (\lambda_2 - \mu_1)\cdots(\lambda_2 - \mu_k) = 0_{\mathbb{C}}$, forcing $\lambda_2 = \mu_j \in \mathbb{R}$ for some $j \in \{1, \dots, k\}$. By the [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial|identification of eigenvalues with zeros of the minimal polynomial]] applied to $T/U \in \mathcal{L}(V/U)$, $\lambda_2 \in \sigma(T/U)$, yielding a nonzero coset $v_2 + U$ ($v_2 \notin U$) satisfying step 2 over $\mathbb{R}$. Repeating step 3 produces the $2$-dimensional $T$-invariant subspace $W := \operatorname{span}(v_1, v_2)$.

---
### Part 2 (One- or Two-Dimensional Invariant Subspace Over $\mathbb{R}$ Whenever $\dim V \ge 1$)
Assume $\mathbb{F} = \mathbb{R}$ and $\dim V \ge 1$. If $\dim V = 1$, then $W := V$ is a [[Proof of Canonical Invariant Subspaces of a Linear Operator|canonical $T$-invariant subspace]] of dimension $1$. If $\dim V \ge 2$, Part 1 produces a $T$-invariant subspace $W$ of dimension $2$.
$$\textbf{Q.E.D.}$$
