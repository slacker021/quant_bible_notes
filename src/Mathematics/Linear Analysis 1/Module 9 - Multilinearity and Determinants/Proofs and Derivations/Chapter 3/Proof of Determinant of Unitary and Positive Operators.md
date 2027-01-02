---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]], and let $V$ be a finite-dimensional nonzero inner product space over $\mathbb{F}$ with [[Chapter 1 - Inner Products and Norms|inner product]] $\langle \cdot, \cdot \rangle$, induced norm $\|\cdot\|$, and [[Chapter 3 - Dimension|dimension]] $n := \dim V \ge 1$. Let $S, T \in \mathcal{L}(V)$ be [[Chapter 1 - Vector Space of Linear Maps|linear operators]] on $V$ such that $S$ is [[Chapter 4 - Isometries, Unitary Operators, and Matrix Factorization|unitary]] and $T$ is [[Chapter 3 - Positive Operators|positive]].

Taking $V = \mathbb{F}^2$ ($n = 2$) with the standard inner product, $S_0(z_1, z_2) := (-z_2, z_1)$ (unitary, with $\det S_0 = 1$ and $|\det S_0| = 1$), and $T_0(z_1, z_2) := (4z_1, 9z_2)$ (positive, with $\det T_0 = 36 \ge 0$, $\sqrt{T_0}(z_1, z_2) = (2z_1, 3z_2)$, and $\det \sqrt{T_0} = 6 = \sqrt{\det T_0}$) supplies an explicit **Non-Vacuity Witness** satisfying all hypotheses simultaneously.

---
### Modulus of the Determinant of a Unitary Operator
Because $S \in \mathcal{L}(V)$ is [[Chapter 4 - Isometries, Unitary Operators, and Matrix Factorization|unitary]] on the finite-dimensional inner product space $V$, $S^* S = I_V$. Using $\det I_V = 1$, multiplicativity of the determinant, and the [[Chapter 3 - Determinants|adjoint determinant identity]] $\det(S^*) = \overline{\det S}$,
$$
1 = \det I_V = \det(S^* S) = (\det S^*)(\det S) = (\overline{\det S})(\det S) = |\det S|^2. \tag{1}
$$
(When $\mathbb{F} = \mathbb{R}$, $\overline{\det S} = \det S$ and $(\overline{\det S})(\det S) = (\det S)^2 = |\det S|^2$.) Because $|\det S| \ge 0$, taking the unique nonnegative real square root of step 1 yields
$$
|\det S| = 1.
$$

---
### Nonnegativity of the Determinant of a Positive Operator
Because $T \in \mathcal{L}(V)$ is positive, $T$ is [[Chapter 3 - Positive Operators|self-adjoint]] (and hence normal, since $T^* T = T^2 = T T^*$). By the [[Chapter 2 - The Spectral Theorem|Real or Complex Spectral Theorem]], there exists an orthonormal basis $(e_1, \dots, e_n)$ of $V$ consisting of eigenvectors of $T$, with corresponding eigenvalues $\lambda_1, \dots, \lambda_n \in \mathbb{F}$. For each $k \in \{1, \dots, n\}$, positivity of $T$ and $\|e_k\| = 1$ give
$$
\lambda_k = \lambda_k \langle e_k, e_k \rangle = \langle \lambda_k e_k, e_k \rangle = \langle T e_k, e_k \rangle \ge 0. \tag{2}
$$
By the [[Chapter 3 - Determinants|eigenvector-basis determinant formula]],
$$
\det T = \prod_{k=1}^n \lambda_k. \tag{3}
$$
Since every factor $\lambda_k$ in step 3 is a nonnegative real number by step 2, their finite product satisfies $\det T \ge 0$.

---
### Determinant of the Positive Square Root $\sqrt{T}$
Because $T \in \mathcal{L}(V)$ is a positive operator on the finite-dimensional inner product space $V$, $T$ admits a [[Chapter 3 - Positive Operators|unique positive square root]] $\sqrt{T} \in \mathcal{L}(V)$ satisfying $(\sqrt{T})^2 = T$. By the nonnegativity result proved above, both $\det \sqrt{T} \ge 0$ and $\det T \ge 0$, so the nonnegative real square root $\sqrt{\det T}$ is well-defined. Applying [[Chapter 3 - Determinants|multiplicativity of the determinant]] to $(\sqrt{T})^2 = T$ gives
$$
(\det \sqrt{T})^2 = (\det \sqrt{T})(\det \sqrt{T}) = \det\bigl((\sqrt{T})^2\bigr) = \det T. \tag{4}
$$
Because $\det \sqrt{T} \ge 0$, taking the unique nonnegative real square root of both sides of step 4 establishes
$$
\det \sqrt{T} = \sqrt{\det T}.
$$

$$
\textbf{Q.E.D.}
$$