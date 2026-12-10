---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with $n := \dim V \ge 0$ and [[Proof of Uniqueness of Additive Identity and Inverses|additive identity]] $0_V \in V$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$. Taking [[Proof of Algebraic Properties of Fn|$V = \mathbb{F}^3$]] over $\mathbb{F}$ with $T(x_1, x_2, x_3) := (2x_1 + x_2, 2x_2, 3x_3)$ and $U := \operatorname{span}(e_1, e_2)$—where $T$ is upper triangular in $(e_1, e_2, e_3)$, $T|_U$ is upper triangular in $(e_1, e_2)$, $T/U$ is upper triangular in $(e_3 + U)$, and $T'$ is upper triangular in the reversed dual basis $(\varphi_3, \varphi_2, \varphi_1)$—supplies an explicit non-degenerate witness satisfying all three parts simultaneously.

If $n = \dim V = 0$, then $V = \{0_V\}$, $U = \{0_V\}$, $V/U \cong \{0_V\}$, and [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|$V' = \{0_{V'}\}$]] all have dimension $0$, so every operator on these spaces has the unique empty $0$-by-$0$ matrix, which is vacuously [[Chapter 3 - Upper-Triangular Matrices|upper triangular]]. Assume henceforth that $n \ge 1$.

---
### Part 1 (Restriction and Quotient Inheritance)
Assume $T$ has an upper-triangular matrix with respect to some basis of $V$, and let $U$ be a $T$-invariant subspace of $V$. By [[Proof of Monotonicity of Subspace Dimension|monotonicity of subspace dimension]] and [[Proof of Dimension of a Quotient Space|the quotient dimension formula]], both $U$ and $V/U$ are finite-dimensional, and by [[Proof of Canonical Invariant Subspaces of a Linear Operator|the invariance of $U$]] and [[Proof of Well-Definedness, Linearity, and Spectral Inclusion of Quotient Operators|linearity of quotient operators]], $T|_U \in \mathcal{L}(U)$ and $T/U \in \mathcal{L}(V/U)$.

By [[Proof of Minimal-Polynomial Splitting Criterion for Upper-Triangularizability|the minimal-polynomial splitting criterion]], the minimal polynomial $p_T \in \mathcal{P}(\mathbb{F})$ splits completely into linear factors over $\mathbb{F}$:
$$
\begin{gather}
p_T(z) = (z - \lambda_1)(z - \lambda_2)\cdots(z - \lambda_m) \qquad (\lambda_1, \dots, \lambda_m \in \mathbb{F},\; m := \deg p_T \ge 1). \tag{1}
\end{gather}
By [[Proof of Minimal Polynomial Divisibility for Restrictions and Quotients|minimal polynomial divisibility for restrictions and quotients]], both $p_{T|_U}$ and $p_{T/U}$ divide $p_T$ in $\mathcal{P}(\mathbb{F})$.

- If $\dim U = 0$ (i.e., $U = \{0_V\}$), $T|_U$ acts on a $0$-dimensional space and has the vacuously upper-triangular $0$-by-$0$ matrix. If $\dim U \ge 1$, then $\deg p_{T|_U} \ge 1$, and because $p_{T|_U}$ is a monic divisor of the completely split polynomial in step 1, unique irreducible factorization in $\mathcal{P}(\mathbb{F})$ (by [[Proof of Unique Linear Factorization of Complex Polynomials|unique linear factorization]] over $\mathbb{C}$, or [[Proof of Unique Irreducible Factorization of Polynomials over R|unique irreducible factorization]] over $\mathbb{R}$) forces $p_{T|_U}$ to split completely into linear factors over $\mathbb{F}$. By [[Proof of Minimal-Polynomial Splitting Criterion for Upper-Triangularizability|the minimal-polynomial splitting criterion]] applied to $T|_U$, $T|_U$ has an upper-triangular matrix with respect to some basis of $U$.
- Similarly, if $\dim(V/U) = 0$ (i.e., $U = V$), $T/U$ acts on a $0$-dimensional space and has the vacuously upper-triangular $0$-by-$0$ matrix. If $\dim(V/U) \ge 1$, then $\deg p_{T/U} \ge 1$, and unique irreducible factorization applied to $p_{T/U} \mid p_T$ forces $p_{T/U}$ to split completely into linear factors over $\mathbb{F}$; by [[Proof of Minimal-Polynomial Splitting Criterion for Upper-Triangularizability|the minimal-polynomial splitting criterion]] applied to $T/U$, $T/U$ has an upper-triangular matrix with respect to some basis of $V/U$.

---
### Part 2 (Extension from Subspace and Quotient)
Suppose $U$ is a $T$-invariant subspace of $V$ such that $T|_U \in \mathcal{L}(U)$ has an upper-triangular matrix with respect to a basis $u_1, \dots, u_r$ of $U$ ($r := \dim U \ge 0$, empty if $r = 0$) and $T/U \in \mathcal{L}(V/U)$ has an upper-triangular matrix with respect to a basis $w_1 + U, \dots, w_s + U$ of $V/U$ ($s := \dim(V/U) \ge 0$, empty if $s = 0$, with $w_1, \dots, w_s \in V$). By [[Proof of Quotient-Complement Splitting and Basis Lifting|quotient-complement splitting and basis lifting]], the concatenated list:
$$
\begin{gather}
u_1, \dots, u_r, w_1, \dots, w_s \tag{2}
\end{gather}
is a basis of $V$ (with $r + s = n \ge 1$). Check [[Proof of Equivalent Flag Conditions for Upper-Triangular Matrices|the span-invariance condition]] on the basis in step 2:

1. For each $j \in \{1, \dots, r\}$ (when $r \ge 1$), because $\mathcal{M}\big(T|_U, (u_1, \dots, u_r)\big)$ is upper triangular, [[Proof of Equivalent Flag Conditions for Upper-Triangular Matrices|the equivalent flag conditions]] give:
$$
\begin{gather}
T u_j = (T|_U)(u_j) \in \operatorname{span}(u_1, \dots, u_j). \tag{3}
\end{gather}
2. For each $k \in \{1, \dots, s\}$ (when $s \ge 1$), because $\mathcal{M}\big(T/U, (w_1 + U, \dots, w_s + U)\big)$ is upper triangular, [[Proof of Equivalent Flag Conditions for Upper-Triangular Matrices|the equivalent flag conditions]] give:
$$
\begin{gather}
T w_k + U = (T/U)(w_k + U) \in \operatorname{span}(w_1 + U, \dots, w_k + U). \tag{4}
\end{gather}
   By step 4 and the [[Proof of Vector Space Structure of the Quotient Space|quotient vector space operations]] in $V/U$, there exist scalars $c_1, \dots, c_k \in \mathbb{F}$ such that:
$$
\begin{gather}
T w_k + U = \sum_{i=1}^k c_i (w_i + U) = \left(\sum_{i=1}^k c_i w_i\right) + U. \tag{5}
\end{gather}
   By [[Proof of Equality and Disjointness Criterion for Translates|the equality criterion for translates]], step 5 implies $T w_k - \sum_{i=1}^k c_i w_i \in U = \operatorname{span}(u_1, \dots, u_r)$, so there exist scalars $b_1, \dots, b_r \in \mathbb{F}$ (or $0_V$ if $r = 0$) such that:
$$
\begin{gather}
T w_k = \sum_{j=1}^r b_j u_j + \sum_{i=1}^k c_i w_i \in \operatorname{span}(u_1, \dots, u_r, w_1, \dots, w_k). \tag{6}
\end{gather}
By step 3, step 6, and [[Proof of Equivalent Flag Conditions for Upper-Triangular Matrices|the equivalent flag conditions]], $\mathcal{M}\big(T, (u_1, \dots, u_r, w_1, \dots, w_s)\big)$ is upper triangular.

---
### Part 3 (Duality Equivalence)
By [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|the dimension formula for the dual space]], $V'$ is finite-dimensional with $\dim V' = \dim V = n \ge 1$, and by [[Proof of Algebraic Properties of Dual Maps|linearity of the dual map]], $T' \in \mathcal{L}(V')$. By [[Proof of Minimal Polynomial under Similarity, Duality, and Complexification|invariance of the minimal polynomial under duality]], the minimal polynomials of $T$ and $T'$ coincide:
$$
\begin{gather}
p_{T'} = p_T \qquad \text{in } \mathcal{P}(\mathbb{F}). \tag{7}
\end{gather}
By step 7, $p_T$ splits completely into linear factors over $\mathbb{F}$ if and only if $p_{T'}$ splits completely into linear factors over $\mathbb{F}$. Applying [[Proof of Minimal-Polynomial Splitting Criterion for Upper-Triangularizability|the minimal-polynomial splitting criterion]] to $T \in \mathcal{L}(V)$ and $T' \in \mathcal{L}(V')$ proves that $T$ has an upper-triangular matrix with respect to some basis of $V$ if and only if $T'$ has an upper-triangular matrix with respect to some basis of $V'$. (Explicitly, whenever $v_1, \dots, v_n$ is a basis of $V$ for which $\mathcal{M}(T)$ is upper triangular and $\varphi_1, \dots, \varphi_n$ is the dual basis of $V'$, [[Proof that the Matrix of the Dual Map Is the Transpose|the transpose identity for the dual map]] shows that $\mathcal{M}\big(T', (\varphi_1, \dots, \varphi_n)\big) = \mathcal{M}(T)^{\mathrm{t}}$ is lower triangular, so reversing the dual basis to $\varphi_n, \dots, \varphi_1$ yields an upper-triangular matrix for $T'$.)
$$\textbf{Q.E.D.}$$