---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional nonzero vector space over $\mathbb{F}$ with $n := \dim V \ge 1$ ([[Chapter 3 - Dimension]]), let $T \in \mathcal{L}(V)$ ([[Chapter 1 - Vector Space of Linear Maps]]), and let $(e_1, \dots, e_n)$ be a basis of $V$ ([[Chapter 2 - Bases]]).

Taking $V = \mathcal{P}_1(\mathbb{F})$ ($n = 2$), the basis $(1, x)$, and $T(p) := p + p'$ supplies an explicit **Non-Vacuity Witness**: $\mathcal{M}(T, (1, x)) = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ has determinant $1$, while for $\alpha \in V^{(2)}_{\mathrm{alt}}$, $\alpha_T(1, x) = \alpha(1, x + 1) = \alpha(1, x) + \alpha(1, 1) = \alpha(1, x)$, so $\det T = 1 = \det \mathcal{M}(T, (1, x))$.

---
### Coordinate Isomorphism to $\mathbb{F}^n$
Let $(f_1, \dots, f_n)$ be the standard basis of $\mathbb{F}^n$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]). By the linear map existence and uniqueness theorem on a basis ([[Chapter 1 - Vector Space of Linear Maps]]), there exists a unique linear map $S \in \mathcal{L}(\mathbb{F}^n, V)$ satisfying $Sf_k = e_k$ for each $k \in \{1, \dots, n\}$. Because $S$ sends the basis $(f_1, \dots, f_n)$ of $\mathbb{F}^n$ onto the basis $(e_1, \dots, e_n)$ of $V$, $S$ is an invertible linear map with $S^{-1}e_k = f_k$ for all $k \in \{1, \dots, n\}$ ([[Chapter 4 - Invertibility and Isomorphisms]]).

By the definition of the matrix of a linear map ([[Chapter 3 - Matrices]]), each $Sf_k = e_k$ has coordinate vector $f_k$ in the basis $(e_1, \dots, e_n)$ and each $S^{-1}e_k = f_k$ has coordinate vector $f_k$ in the basis $(f_1, \dots, f_n)$, so
$$
\mathcal{M}\bigl(S, (f_1, \dots, f_n), (e_1, \dots, e_n)\bigr) = I_n \qquad \text{and} \qquad \mathcal{M}\bigl(S^{-1}, (e_1, \dots, e_n), (f_1, \dots, f_n)\bigr) = I_n,
$$
where $I_n$ denotes the $n \times n$ identity matrix. Applying the multiplicativity of matrix representation under composition ([[Chapter 3 - Matrices]]) twice to $S^{-1}TS \in \mathcal{L}(\mathbb{F}^n)$ gives
$$
\begin{aligned}
\mathcal{M}\bigl(S^{-1}TS, (f_1, \dots, f_n)\bigr)
&= \mathcal{M}\bigl(S^{-1}, (e_1, \dots, e_n), (f_1, \dots, f_n)\bigr)\,\mathcal{M}\bigl(T, (e_1, \dots, e_n)\bigr)\,\mathcal{M}\bigl(S, (f_1, \dots, f_n), (e_1, \dots, e_n)\bigr) \\
&= I_n\,\mathcal{M}\bigl(T, (e_1, \dots, e_n)\bigr)\,I_n \\
&= \mathcal{M}\bigl(T, (e_1, \dots, e_n)\bigr).
\end{aligned}
\tag{1}
$$

---
### Reduction via Similarity Invariance
Applying [[Proof of Similarity Invariance of the Operator Determinant]] to $T \in \mathcal{L}(V)$ and the invertible linear map $S \in \mathcal{L}(\mathbb{F}^n, V)$ yields $\det T = \det(S^{-1}TS)$. Because $(f_1, \dots, f_n)$ is the standard basis of $\mathbb{F}^n$, the definition of the determinant of a square matrix ([[Chapter 3 - Determinants]]) gives $\det(S^{-1}TS) = \det \mathcal{M}\bigl(S^{-1}TS, (f_1, \dots, f_n)\bigr)$. Combining these equalities with step 1 establishes
$$
\det T = \det(S^{-1}TS) = \det \mathcal{M}\bigl(S^{-1}TS, (f_1, \dots, f_n)\bigr) = \det \mathcal{M}\bigl(T, (e_1, \dots, e_n)\bigr).
$$

$$
\textbf{Q.E.D.}
$$
