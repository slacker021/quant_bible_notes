---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional nonzero inner product space over $\mathbb{F}$ with inner product $\langle \cdot, \cdot \rangle$ and dimension $n := \dim V \ge 1$ ([[Chapter 1 - Inner Products and Norms]], [[Chapter 3 - Dimension]]), and let $T \in \mathcal{L}(V)$ ([[Chapter 1 - Vector Space of Linear Maps]]). Let $s_1 \ge \dots \ge s_n \ge 0$ denote the singular values of $T$, defined as the nonnegative square roots of the eigenvalues of the positive operator $T^* T \in \mathcal{L}(V)$, each counted according to its multiplicity ([[Chapter 5 - Singular Value Decomposition]]).

Taking $V = \mathbb{R}^2$ ($n = 2$) with the standard inner product and $T_0(x_1, x_2) := (3x_2, -2x_1)$ supplies an explicit **Non-Vacuity Witness**: $\det T_0 = 6$ gives $|\det T_0| = 6$, while $T_0^* T_0(x_1, x_2) = (4x_1, 9x_2)$ has eigenvalues $9, 4$, yielding singular values $s_1 = 3, s_2 = 2$ and $\sqrt{\det(T_0^* T_0)} = \sqrt{36} = 6 = s_1 s_2$.

---
### Identity $|\det T| = \sqrt{\det(T^* T)}$
Using the adjoint determinant identity $\det(T^*) = \overline{\det T}$ and multiplicativity of the determinant ([[Chapter 3 - Determinants]]),
$$
|\det T|^2 = (\overline{\det T})(\det T) = (\det T^*)(\det T) = \det(T^* T). \tag{1}
$$
Because $T^* T$ is a positive operator on $V$ ([[Chapter 3 - Positive Operators]]), [[Proof of Determinant of Unitary and Positive Operators]] ensures $\det(T^* T) \ge 0$, so $\sqrt{\det(T^* T)}$ is well-defined as a nonnegative real number. Since $|\det T| \ge 0$, taking the unique nonnegative real square root of both sides of step 1 yields
$$
|\det T| = \sqrt{\det(T^* T)}. \tag{2}
$$

---
### Identity $\sqrt{\det(T^* T)} = s_1 \cdots s_n$
Because $T^* T \in \mathcal{L}(V)$ is positive and hence self-adjoint ([[Chapter 3 - Positive Operators]]), the Real or Complex Spectral Theorem ([[Chapter 2 - The Spectral Theorem]]) guarantees the existence of an orthonormal basis $(e_1, \dots, e_n)$ of $V$ consisting of eigenvectors of $T^* T$. By the definition of the singular values of $T$ ([[Chapter 5 - Singular Value Decomposition]]), the eigenvalues of $T^* T$ associated with $(e_1, \dots, e_n)$ (up to ordering) are $s_1^2, \dots, s_n^2 \ge 0$. Applying the eigenvector-basis determinant formula ([[Chapter 3 - Determinants]]) to $T^* T$ gives
$$
\det(T^* T) = \prod_{k=1}^n s_k^2 = \left(\prod_{k=1}^n s_k\right)^2. \tag{3}
$$
Because $s_k \ge 0$ for every $k \in \{1, \dots, n\}$, the product $s_1 \cdots s_n$ is nonnegative. Taking the unique nonnegative real square root of step 3 and combining with step 2 establishes
$$
|\det T| = \sqrt{\det(T^* T)} = s_1 \cdots s_n.
$$

$$
\textbf{Q.E.D.}
$$