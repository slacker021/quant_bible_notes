---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with $n := \dim V \ge 0$ and [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$ having $n = \dim V$ distinct eigenvalues in $\mathbb{F}$. Taking [[Proof of Algebraic Properties of Fn|coordinate space]] $V = \mathbb{F}^3$ over $\mathbb{F}$ with $T(x_1, x_2, x_3) := (x_1, 2x_2, 3x_3)$—where $T$ has $3 = \dim \mathbb{F}^3$ distinct eigenvalues $1, 2, 3$ and standard eigenbasis $(e_1, e_2, e_3)$—supplies an explicit non-degenerate witness satisfying all hypotheses.

---
### Boundary Case ($\dim V = 0$)
If $n = \dim V = 0$, then $V = \{0_V\}$ has the empty basis $()$, with respect to which $T = 0_{\mathcal{L}(\{0_V\})}$ has the empty $0$-by-$0$ matrix, which is vacuously [[Chapter 4 - Diagonalizable Operators|diagonal]]. Thus $T$ is diagonalizable.

---
### Positive-Dimensional Case ($\dim V = n \ge 1$)
Assume $n := \dim V \ge 1$, and let $\lambda_1, \dots, \lambda_n \in \mathbb{F}$ be $n$ distinct eigenvalues of $T$. By the definition of an [[Chapter 1 - Invariant Subspaces|Eigenvalue and Eigenvector of a Linear Operator]], for each $k \in \{1, \dots, n\}$ there exists an eigenvector $v_k \in V \setminus \{0_V\}$ such that $T v_k = \lambda_k v_k$.

Because [[Proof of Linear Independence of Eigenvectors for Distinct Eigenvalues|eigenvectors for distinct eigenvalues are linearly independent]], the list $v_1, \dots, v_n$ is linearly independent in $V$. Because $v_1, \dots, v_n$ is a linearly independent list of length $n = \dim V$, [[Proof that a Linearly Independent List of Full Dimension is a Basis|a linearly independent list of full dimension is a basis]], so $v_1, \dots, v_n$ is a basis of $V$. Consequently, $V$ has a basis consisting of eigenvectors of $T$, which by the [[Proof of Equivalent Geometric Characterizations of Diagonalizability|equivalent geometric characterizations of diagonalizability]] implies that $T$ is diagonalizable (with $\mathcal{M}\big(T, (v_1, \dots, v_n)\big)$ diagonal having entries $\lambda_1, \dots, \lambda_n$).
$$\textbf{Q.E.D.}$$