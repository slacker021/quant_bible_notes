---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ be a finite-dimensional nonzero [[Chapter 1 - Inner Products and Norms|inner product space]] over $\mathbb{F}$ with inner product $\langle \cdot, \cdot \rangle$ and [[Chapter 3 - Dimension|dimension]] $n := \dim V \ge 1$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]]. Let $s_1 \ge \dots \ge s_n \ge 0$ denote the [[Chapter 5 - Singular Value Decomposition|singular values]] of $T$, defined as the nonnegative square roots of the eigenvalues of the positive operator $T^* T \in \mathcal{L}(V)$, each counted according to its multiplicity.

Taking $V = \mathbb{R}^2$ ($n = 2$) with the standard inner product and $T_0(x_1, x_2) := (3x_2, -2x_1)$ supplies an explicit **Non-Vacuity Witness**: $\det T_0 = 6$ gives $|\det T_0| = 6$, while $T_0^* T_0(x_1, x_2) = (4x_1, 9x_2)$ has eigenvalues $9, 4$, yielding singular values $s_1 = 3, s_2 = 2$ and $\sqrt{\det(T_0^* T_0)} = \sqrt{36} = 6 = s_1 s_2$.

---
### Identity $|\det T| = \sqrt{\det(T^* T)}$
Using the [[Chapter 3 - Determinants|adjoint determinant identity]] $\det(T^*) = \overline{\det T}$ and multiplicativity of the determinant,
$$
|\det T|^2 = (\overline{\det T})(\det T) = (\det T^*)(\det T) = \det(T^* T). \tag{1}
$$
Because $T^* T$ is a [[Chapter 3 - Positive Operators|positive operator]] on $V$, the [[Proof of Determinant of Unitary and Positive Operators|determinant of a positive operator]] is nonnegative ($\det(T^* T) \ge 0$), so $\sqrt{\det(T^* T)}$ is well-defined as a nonnegative real number. Since $|\det T| \ge 0$, taking the unique nonnegative real square root of both sides of step 1 yields
$$
|\det T| = \sqrt{\det(T^* T)}. \tag{2}
$$

---
### Identity $\sqrt{\det(T^* T)} = s_1 \cdots s_n$
Because $T^* T \in \mathcal{L}(V)$ is [[Chapter 3 - Positive Operators|positive and hence self-adjoint]], the [[Chapter 2 - The Spectral Theorem|Real or Complex Spectral Theorem]] guarantees the existence of an orthonormal basis $(e_1, \dots, e_n)$ of $V$ consisting of eigenvectors of $T^* T$. By the definition of the [[Chapter 5 - Singular Value Decomposition|singular values]] of $T$, the eigenvalues of $T^* T$ associated with $(e_1, \dots, e_n)$ (up to ordering) are $s_1^2, \dots, s_n^2 \ge 0$. Applying the [[Chapter 3 - Determinants|eigenvector-basis determinant formula]] to $T^* T$ gives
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