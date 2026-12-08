---
dg-publish: true
---
Let $m, n \in \mathbb{N}$, let $G \subseteq \mathbb{R}^m$ be an open set, let $x_0 \in G$, and let $f = (f^1, \dots, f^n) : G \to \mathbb{R}^n$ be differentiable everywhere on $G$ such that every first partial derivative $\partial_i f^j : G \to \mathbb{R}$ ($i \in \{1, \dots, m\}$, $j \in \{1, \dots, n\}$) is continuous at $x_0$. (In particular, whenever $f \in C^p(G, \mathbb{R}^n)$ for some $p \in \mathbb{N} \cup \{\infty\}$ with $p \ge 1$, then $f \in C^1(G, \mathbb{R}^n)$, so [[Proof of Continuous Partial Derivatives Imply Differentiability|continuity of the partial derivatives ensures differentiability]] of $f$ everywhere on $G$, and every $\partial_i f^j$ is continuous on $G$ and hence at $x_0$.) Equip $\mathbb{R}^m$ and $\mathbb{R}^n$ with their [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|standard Euclidean structures]] and [[Chapter 1 - The Linear Structure on R^m|standard bases]].

Because $G$ is open in $\mathbb{R}^m$, every point $x \in G$ satisfies $x \in \operatorname{int}(G)$. By the [[Proof of Uniqueness and Jacobian Matrix Representation of the Multivariate Differential|uniqueness and Jacobian matrix representation of the multivariate differential]] at every $x \in G$, all first partial derivatives $\partial_i f^j(x)$ exist in $\mathbb{R}$ and the matrix of $df(x)$ relative to the standard bases of $T_x\mathbb{R}^m \cong \mathbb{R}^m$ and $T_{f(x)}\mathbb{R}^n \cong \mathbb{R}^n$ is $J_f(x) \in \mathbb{R}^{n, m}$. By the [[Chapter 6 - Some Corollaries of the Implicit Function Theorem|definition of the rank of a differentiable mapping at a point]] and the [[Proof of Equality of Range Dimension and Matrix Rank|equality of range dimension and matrix rank]],
$$
\begin{gather}
k_0 := \operatorname{rank} f(x_0) = \operatorname{rank} J_f(x_0), \qquad \text{and} \qquad \operatorname{rank} f(x) = \operatorname{rank} J_f(x) \in \{0, 1, \dots, \min\{m, n\}\} \quad (x \in G). \tag{1}
\end{gather}
$$
(Note that the upper bound $\operatorname{rank} J_f(x) \le \min\{m, n\}$ holds for every $x \in G$ because the column space in $\mathbb{R}^{n, 1}$ is spanned by $m$ columns—giving column rank $\le m$ since [[Proof that Every Spanning List Contains a Basis|every spanning list contains a basis]]—and has dimension at most $\dim \mathbb{R}^{n, 1} = n$ by [[Proof of Monotonicity of Subspace Dimension|monotonicity of subspace dimension]] and the [[Proof of Vector Space Structure and Dimension of Matrix Spaces|dimension of matrix spaces]].)

---
# Proposition 1
First establish the existence of an open neighborhood $U \subseteq G$ of $x_0$ satisfying $\operatorname{rank} f(x) \ge k_0$ for all $x \in U$ across two cases:

- **Boundary Case ($k_0 = 0$):** By step 1, $\operatorname{rank} f(x) \ge 0 = k_0$ holds for every $x \in G$, so taking $U := G$ provides an open neighborhood of $x_0$ on which $\operatorname{rank} f(x) \ge \operatorname{rank} f(x_0)$.
- **General Case ($1 \le k_0 \le \min\{m, n\}$):** Let $c_1, \dots, c_m \in \mathbb{R}^{n, 1}$ denote the $m$ columns of $J_f(x_0)$. By step 1, the column space $C := \operatorname{span}(c_1, \dots, c_m) \subseteq \mathbb{R}^{n, 1}$ has dimension $k_0$. Since [[Proof that Every Spanning List Contains a Basis|every spanning list contains a basis]], the spanning list $c_1, \dots, c_m$ of $C$ admits a basis sublist $c_{i_1}, \dots, c_{i_r}$ ($1 \le i_1 < \dots < i_r \le m$) of $C$, where $r = \dim C = k_0$ by [[Proof of Invariance of Basis Length|invariance of basis length]].

  Form the $n$-by-$k_0$ submatrix $B := (c_{i_1} \;\cdots\; c_{i_{k_0}}) \in \mathbb{R}^{n, k_0}$. Because its columns form a basis of $C$, they are linearly independent in $\mathbb{R}^{n, 1}$, so the column rank of $B$ equals $k_0$. By the [[Proof of Equality of Column Rank and Row Rank|equality of column rank and row rank]], the row space $R_B := \operatorname{span}(r_1, \dots, r_n) \subseteq \mathbb{R}^{1, k_0}$ of $B$ (where $r_1, \dots, r_n \in \mathbb{R}^{1, k_0}$ are the rows of $B$) has dimension $k_0 = \dim \mathbb{R}^{1, k_0}$, matching the [[Proof of Vector Space Structure and Dimension of Matrix Spaces|dimension of the ambient matrix space]]. Since [[Proof that a Subspace of Full Dimension Equals the Ambient Space|a subspace of full dimension equals the ambient space]], $R_B = \mathbb{R}^{1, k_0}$, so extracting a basis from the spanning list (using that [[Proof that Every Spanning List Contains a Basis|every spanning list contains a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]]) yields $k_0$ strictly increasing row indices $1 \le j_1 < \dots < j_{k_0} \le n$ such that $r_{j_1}, \dots, r_{j_{k_0}}$ is a basis of $\mathbb{R}^{1, k_0}$.

  For every $x \in G$, define the $k_0$-by-$k_0$ submatrix function:
  $$
  \begin{gather}
  M(x) := \bigl(\partial_{i_b} f^{j_a}(x)\bigr)_{a, b = 1}^{k_0} \in \mathbb{R}^{k_0, k_0}. \tag{2}
  \end{gather}
  $$
  At $x = x_0$, the rows of $M(x_0)$ are $r_{j_1}, \dots, r_{j_{k_0}}$, which are linearly independent in $\mathbb{R}^{1, k_0}$. Identifying $M(x_0)$ with its linear operator on $\mathbb{R}^{k_0}$ in the standard basis, the [[Proof of Square-Matrix Rank and Injectivity Equivalences|square-matrix rank and injectivity equivalences]], the [[Proof of Equality of Operator Determinant and Matrix Determinant|equality of operator and matrix determinants]], and the [[Proof of Invertibility Criterion and Inverse Determinant Identity|invertibility criterion for determinants]] guarantee that $\det M(x_0) \neq 0$.

  By the [[Proof of Leibniz Permutation Expansion Formula for the Matrix Determinant|Leibniz permutation expansion formula for the matrix determinant]] (developed in [[Chapter 3 - Determinants|the chapter on determinants]]) applied to step 2, for every $x \in G$:
  $$
  \begin{gather}
  \det M(x) = \sum_{(\sigma_1, \dots, \sigma_{k_0}) \in \operatorname{perm}_{k_0}} \operatorname{sign}(\sigma_1, \dots, \sigma_{k_0})\,\prod_{b=1}^{k_0} \partial_{i_b} f^{j_{\sigma_b}}(x). \tag{3}
  \end{gather}
  $$
  Because every partial derivative $\partial_i f^j : G \to \mathbb{R}$ is continuous at $x_0$, repeated application of the [[Proof of the Local Properties of Continuous Mappings in R^m|algebra of scalar continuous functions]] to the finite sum of finite products in step 3 establishes that $x \mapsto \det M(x)$ is continuous at $x_0$. Since $\det M(x_0) \neq 0$, [[Proof of the Local Properties of Continuous Mappings in R^m|local sign preservation]] provides $\delta > 0$ such that $\det M(x) \neq 0$ for all $x \in G \cap B(x_0; \delta)$. Because $G$ is open in $\mathbb{R}^m$ and $x_0 \in G$, there exists $r_0 > 0$ with $B(x_0; r_0) \subseteq G$ by the [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|definition of open sets]]; setting $\rho := \min(\delta, r_0) > 0$ and $U := B(x_0; \rho) \subseteq G$ yields an [[Proof of the Topological Classification of Euclidean Balls, Exteriors, and Spheres|open neighborhood]] of $x_0$ satisfying:
  $$
  \begin{gather}
  \det M(x) \neq 0 \qquad \text{for all } x \in U. \tag{4}
  \end{gather}
  $$

  Fix an arbitrary $x \in U$. By step 4, the [[Proof of Invertibility Criterion and Inverse Determinant Identity|invertibility criterion for determinants]], the [[Proof of Equality of Operator Determinant and Matrix Determinant|equality of operator and matrix determinants]], and the [[Proof of Square-Matrix Rank and Injectivity Equivalences|square-matrix rank and injectivity equivalences]], the $k_0$ columns of $M(x)$ are linearly independent in $\mathbb{R}^{k_0, 1}$. Suppose scalars $\alpha_1, \dots, \alpha_{k_0} \in \mathbb{R}$ satisfy $\sum_{b=1}^{k_0} \alpha_b \bigl(J_f(x)\bigr)_{\cdot, i_b} = 0_{n, 1}$. Reading rows $j_1, \dots, j_{k_0}$ of this vector equality gives $\sum_{b=1}^{k_0} \alpha_b \partial_{i_b} f^{j_a}(x) = 0$ for all $a \in \{1, \dots, k_0\}$, which is $\sum_{b=1}^{k_0} \alpha_b \bigl(M(x)\bigr)_{\cdot, b} = 0_{k_0, 1}$; linear independence of the columns of $M(x)$ forces $\alpha_1 = \cdots = \alpha_{k_0} = 0$. Therefore the $k_0$ columns $\bigl(J_f(x)\bigr)_{\cdot, i_1}, \dots, \bigl(J_f(x)\bigr)_{\cdot, i_{k_0}}$ are linearly independent inside the column space of $J_f(x)$. Since [[Proof that Length of Linearly Independent List is at Most Length of Spanning List|the length of any linearly independent list is at most the length of a spanning list]], comparing against any [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|basis]] of that column space and invoking step 1 yields $\operatorname{rank} f(x) = \operatorname{rank} J_f(x) \ge k_0 = \operatorname{rank} f(x_0)$ for every $x \in U$.

Now suppose $f \in C^1(G, \mathbb{R}^n)$ and let $r \in \mathbb{N}_0$. Set $E_r := \{x \in G \mid \operatorname{rank} f(x) \ge r\}$. If $r = 0$, step 1 gives $E_0 = G$, which is open in $\mathbb{R}^m$. If $r > \min\{m, n\}$, step 1 forces $E_r = \emptyset$, which is vacuously [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|open in $\mathbb{R}^m$]]. If $1 \le r \le \min\{m, n\}$ and $E_r \neq \emptyset$, let $y \in E_r$ be arbitrary. Because $f \in C^1(G, \mathbb{R}^n)$ is differentiable on $G$ and every $\partial_i f^j$ is continuous at $y$, the local rank non-decrease property proved above supplies an open neighborhood $U_y \subseteq G$ of $y$ such that $\operatorname{rank} f(x) \ge \operatorname{rank} f(y) \ge r$ for all $x \in U_y$, placing $U_y \subseteq E_r$; choosing $\delta_y > 0$ with $B(y; \delta_y) \subseteq U_y \subseteq E_r$ confirms that $E_r$ is open in $\mathbb{R}^m$.

---
# Proposition 2
Suppose that $k_0 = \operatorname{rank} f(x_0) = \min\{m, n\}$. By Part 1, there exists an open neighborhood $U \subseteq G$ of $x_0$ such that $\operatorname{rank} f(x) \ge \min\{m, n\}$ for every $x \in U$. Combining this lower bound with the universal upper bound $\operatorname{rank} f(x) \le \min\{m, n\}$ in step 1 forces $\operatorname{rank} f(x) = \min\{m, n\}$ for all $x \in U$.

---
# Proposition 3
To demonstrate that rank may strictly increase in arbitrarily small neighborhoods of $x_0$, take $m = n = 1$, $G = \mathbb{R}$, $x_0 = 0$, and $f : \mathbb{R} \to \mathbb{R}$ defined by $f(x) := x^2$. Then $f \in C^\infty(\mathbb{R}, \mathbb{R})$ has $1$-by-$1$ Jacobi matrix $J_f(x) = (2x) \in \mathbb{R}^{1, 1}$. At $x_0 = 0$, $J_f(0) = (0)$ yields $\operatorname{rank} f(0) = 0$. For every $x \in \mathbb{R} \setminus \{0\}$, $2x \neq 0$ yields $\operatorname{rank} f(x) = 1$. Given any open neighborhood $U \subseteq \mathbb{R}$ of $0$, there exists $r > 0$ with $(-r, r) \subseteq U$, so $r / 2 \in U$ satisfies $\operatorname{rank} f(r / 2) = 1 > 0 = \operatorname{rank} f(0)$, showing that upper semicontinuity of $\operatorname{rank} f$ fails at $0$.
$$\textbf{Q.E.D.}$$
