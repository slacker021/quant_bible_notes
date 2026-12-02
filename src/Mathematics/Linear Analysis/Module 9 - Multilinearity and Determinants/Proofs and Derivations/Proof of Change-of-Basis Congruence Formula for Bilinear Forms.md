---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional nonzero vector space over $\mathbb{F}$ with $n := \dim V \ge 1$ ([[Chapter 3 - Dimension]]), and let $\beta \in V^{(2)}$ be a bilinear form on $V$. Let $(e_1, \dots, e_n)$ and $(f_1, \dots, f_n)$ be bases of $V$ ([[Chapter 2 - Bases]]), and define
$$
A := \mathcal{M}\bigl(\beta, (e_1, \dots, e_n)\bigr), \qquad B := \mathcal{M}\bigl(\beta, (f_1, \dots, f_n)\bigr), \qquad C := \mathcal{M}\bigl(I_V, (e_1, \dots, e_n), (f_1, \dots, f_n)\bigr).
$$

Taking $V = \mathbb{F}^2$, $(f_1, f_2) = ((1, 0), (0, 1))$, $(e_1, e_2) = ((1, 1), (0, 1))$, and $\beta((x_1, x_2), (y_1, y_2)) = x_1 y_1 + 2x_2 y_2$ supplies an explicit **Non-Vacuity Witness**:
$$
B = \begin{pmatrix} 1 & 0 \\ 0 & 2 \end{pmatrix}, \qquad C = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}, \qquad A = \begin{pmatrix} 3 & 2 \\ 2 & 2 \end{pmatrix} = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \begin{pmatrix} 1 & 0 \\ 0 & 2 \end{pmatrix} \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix} = C^{\mathrm{t}} B C.
$$

Because $(f_1, \dots, f_n)$ is a basis of $V$, the Linear Map Lemma ([[Chapter 1 - Vector Space of Linear Maps]]) guarantees the existence of a unique linear operator $T \in \mathcal{L}(V)$ such that
$$
\begin{gather}
T f_k = e_k \quad \text{for every } k \in \{1, \dots, n\}. \tag{1}
\end{gather}
$$
By definition of $C = \mathcal{M}\bigl(I_V, (e_1, \dots, e_n), (f_1, \dots, f_n)\bigr)$ ([[Chapter 3 - Matrices]]), the $k$-th column of $C$ consists of the coordinates of $I_V(e_k) = e_k$ with respect to $(f_1, \dots, f_n)$, meaning that
$$
e_k = \sum_{m=1}^n C_{m,k} f_m \quad \text{for every } k \in \{1, \dots, n\}.
$$
Combining this identity with step 1 gives $T f_k = \sum_{m=1}^n C_{m,k} f_m$ for every $k \in \{1, \dots, n\}$, which by definition of the matrix of an operator with respect to a single basis ([[Chapter 3 - Matrices]]) implies
$$
\begin{gather}
\mathcal{M}\bigl(T, (f_1, \dots, f_n)\bigr) = C. \tag{2}
\end{gather}
$$

Define bilinear forms $\alpha, \rho \in V^{(2)}$ by
$$
\alpha(u, v) := \beta(u, Tv) \quad \text{and} \quad \rho(u, v) := \alpha(Tu, v) = \beta(Tu, Tv)
$$
for all $u, v \in V$ (which lie in $V^{(2)}$ by [[Proof of Matrix of a Bilinear Form Composed with an Operator]]). For all $j, k \in \{1, \dots, n\}$, step 1 gives
$$
\mathcal{M}\bigl(\rho, (f_1, \dots, f_n)\bigr)_{j,k} = \rho(f_j, f_k) = \beta(Tf_j, Tf_k) = \beta(e_j, e_k) = A_{j,k},
$$
so $A = \mathcal{M}\bigl(\rho, (f_1, \dots, f_n)\bigr)$. Applying [[Proof of Matrix of a Bilinear Form Composed with an Operator]] first to $\rho(u, v) = \alpha(Tu, v)$ with respect to the basis $(f_1, \dots, f_n)$ and then to $\alpha(u, v) = \beta(u, Tv)$ with respect to $(f_1, \dots, f_n)$, and substituting step 2, yields
$$
\begin{aligned}
A &= \mathcal{M}\bigl(\rho, (f_1, \dots, f_n)\bigr) \\
&= \mathcal{M}\bigl(T, (f_1, \dots, f_n)\bigr)^{\mathrm{t}} \mathcal{M}\bigl(\alpha, (f_1, \dots, f_n)\bigr) \\
&= C^{\mathrm{t}} \mathcal{M}\bigl(\beta, (f_1, \dots, f_n)\bigr) \mathcal{M}\bigl(T, (f_1, \dots, f_n)\bigr) \\
&= C^{\mathrm{t}} B C.
\end{aligned}
$$
$$
\textbf{Q.E.D.}
$$
