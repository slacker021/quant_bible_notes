---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), noting that $\operatorname{char}(\mathbb{F}) = 0 \neq 2$. Let $V$ be a finite-dimensional nonzero vector space over $\mathbb{F}$ with $n := \dim V \ge 1$ ([[Chapter 3 - Dimension]]), and let $\rho \in V^{(2)}$ be a bilinear form on $V$.

Taking $V = \mathbb{F}^2$ and $\rho((x_1, x_2), (y_1, y_2)) = x_1 y_2 + x_2 y_1$ supplies an explicit **Non-Vacuity Witness**: $\rho \in V^{(2)}_{\mathrm{sym}}$; with respect to the standard basis $\bigl((1, 0), (0, 1)\bigr)$, $\mathcal{M}(\rho) = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ is symmetric; and with respect to the basis $\bigl((1, 1), (1, -1)\bigr)$, $\mathcal{M}(\rho) = \begin{pmatrix} 2 & 0 \\ 0 & -2 \end{pmatrix}$ is diagonal.

---
### Equivalence of (a), (b), and (c)
- **$(a) \Longrightarrow (b)$.** Suppose $\rho \in V^{(2)}_{\mathrm{sym}}$, and let $\mathcal{B} = (e_1, \dots, e_n)$ be any basis of $V$. For all $j, k \in \{1, \dots, n\}$, symmetry of $\rho$ gives
  $$
  \bigl(\mathcal{M}(\rho, \mathcal{B})^{\mathrm{t}}\bigr)_{j,k} = \mathcal{M}(\rho, \mathcal{B})_{k,j} = \rho(e_k, e_j) = \rho(e_j, e_k) = \mathcal{M}(\rho, \mathcal{B})_{j,k}.
  $$
  Thus $\mathcal{M}(\rho, \mathcal{B})^{\mathrm{t}} = \mathcal{M}(\rho, \mathcal{B})$, so $\mathcal{M}(\rho, \mathcal{B})$ is symmetric.

- **$(b) \Longrightarrow (c)$.** Because $V$ is finite-dimensional, $V$ admits at least one basis $\mathcal{B}$ ([[Chapter 2 - Bases]]). By (b), $\mathcal{M}(\rho, \mathcal{B})$ is symmetric.

- **$(c) \Longrightarrow (a)$.** Suppose there exists a basis $\mathcal{B} = (e_1, \dots, e_n)$ of $V$ such that $\mathcal{M}(\rho, \mathcal{B})$ is symmetric, so $\rho(e_j, e_k) = \rho(e_k, e_j)$ for all $j, k \in \{1, \dots, n\}$. Let $u, w \in V$. Expanding $u = \sum_{j=1}^n a_j e_j$ and $w = \sum_{k=1}^n b_k e_k$ for unique $a_1, \dots, a_n, b_1, \dots, b_n \in \mathbb{F}$ ([[Chapter 2 - Bases]]), bilinearity of $\rho$ yields
  $$
  \begin{aligned}
  \rho(u, w) &= \rho\!\left(\sum_{j=1}^n a_j e_j, \sum_{k=1}^n b_k e_k\right) \\
  &= \sum_{j=1}^n \sum_{k=1}^n a_j b_k \rho(e_j, e_k) \\
  &= \sum_{j=1}^n \sum_{k=1}^n a_j b_k \rho(e_k, e_j) \\
  &= \rho\!\left(\sum_{k=1}^n b_k e_k, \sum_{j=1}^n a_j e_j\right) = \rho(w, u).
  \end{aligned}
  $$
  Thus $\rho \in V^{(2)}_{\mathrm{sym}}$.

---
### Equivalence with (d)
- **$(d) \Longrightarrow (c)$.** Suppose $\mathcal{M}(\rho, \mathcal{B})$ is a diagonal matrix for some basis $\mathcal{B}$ of $V$. Every diagonal matrix equals its transpose, so $\mathcal{M}(\rho, \mathcal{B})$ is symmetric.

- **$(a) \Longrightarrow (d)$.** Proceed by induction on $n = \dim V \ge 1$ over all finite-dimensional nonzero vector spaces $V$ over $\mathbb{F}$ and all $\rho \in V^{(2)}_{\mathrm{sym}}$.

  *Base case ($n = 1$).* If $\dim V = 1$ and $\mathcal{B} = (e_1)$ is any basis of $V$ ([[Chapter 2 - Bases]]), then $\mathcal{M}(\rho, \mathcal{B})$ is a $1$-by-$1$ matrix, and every $1$-by-$1$ matrix is diagonal.

  *Inductive step.* Let $n > 1$ and assume that every symmetric bilinear form on an $(n - 1)$-dimensional vector space over $\mathbb{F}$ has a diagonal matrix with respect to some basis. Let $V$ be an $n$-dimensional vector space over $\mathbb{F}$ and let $\rho \in V^{(2)}_{\mathrm{sym}}$.

  If $\rho = 0$, then $\mathcal{M}(\rho, \mathcal{B})$ is the zero matrix for any basis $\mathcal{B}$ of $V$, and the zero matrix is diagonal. Assume now that $\rho \neq 0$, so there exist $u, w \in V$ such that $\rho(u, w) \neq 0$. Expanding $\rho(u + w, u + w)$ by bilinearity and using $\rho(w, u) = \rho(u, w)$ gives
  $$
  \begin{gather}
  2\rho(u, w) = \rho(u + w, u + w) - \rho(u, u) - \rho(w, w). \tag{1}
  \end{gather}
  $$
  Because $\operatorname{char}(\mathbb{F}) \neq 2$ and $\rho(u, w) \neq 0$, the left-hand side $2\rho(u, w)$ of step 1 is nonzero. Hence the three terms $\rho(u + w, u + w)$, $\rho(u, u)$, and $\rho(w, w)$ on the right-hand side cannot all equal $0$, so there exists $v \in V$ (namely one of $u + w$, $u$, or $w$) such that $\rho(v, v) \neq 0$.

  Define $\varphi : V \to \mathbb{F}$ by $\varphi(x) := \rho(x, v)$ for all $x \in V$. Because $\rho \in V^{(2)}$, $\varphi \in V'$ is a linear functional on $V$, and $\varphi \neq 0$ because $\varphi(v) = \rho(v, v) \neq 0$. Let
  $$
  U := \ker(\varphi) = \{x \in V : \rho(x, v) = 0\}.
  $$
  Because $\varphi \neq 0$, $\operatorname{range}(\varphi) = \mathbb{F}$ has dimension $1$; hence the Fundamental Theorem of Linear Maps ([[Chapter 2 - Null Spaces and Ranges]]) yields
  $$
  \dim U = \dim V - \dim \operatorname{range}(\varphi) = n - 1 \ge 1.
  $$
  The restriction $\rho|_{U \times U}$ belongs to $U^{(2)}_{\mathrm{sym}}$. By the induction hypothesis, there exists a basis $(e_1, \dots, e_{n-1})$ of $U$ such that $\mathcal{M}\bigl(\rho|_{U \times U}, (e_1, \dots, e_{n-1})\bigr)$ is a diagonal matrix.

  Because $v \notin U = \operatorname{span}(e_1, \dots, e_{n-1})$ and $(e_1, \dots, e_{n-1})$ is linearly independent, the appended list $\mathcal{B} := (e_1, \dots, e_{n-1}, v)$ is linearly independent ([[Chapter 1 - Span and Linear Independence]]) and has length $n = \dim V$, so $\mathcal{B}$ is a basis of $V$ ([[Chapter 3 - Dimension]]).

  For every $k \in \{1, \dots, n - 1\}$, $e_k \in U$ gives $\rho(e_k, v) = 0$, and symmetry of $\rho$ gives $\rho(v, e_k) = \rho(e_k, v) = 0$. For all $j, k \in \{1, \dots, n - 1\}$ with $j \neq k$, $\rho(e_j, e_k) = \rho|_{U \times U}(e_j, e_k) = 0$ by the choice of $(e_1, \dots, e_{n-1})$. Therefore $\mathcal{M}(\rho, \mathcal{B})$ is a diagonal matrix.

This completes the induction and establishes the equivalence of (a), (b), (c), and (d).
$$
\textbf{Q.E.D.}
$$
