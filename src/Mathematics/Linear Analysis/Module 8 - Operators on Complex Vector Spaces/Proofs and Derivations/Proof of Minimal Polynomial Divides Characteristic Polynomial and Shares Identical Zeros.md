---
dg-publish: true
---
Let $V$ be a finite-dimensional nonzero vector space over $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 1$ ([[Chapter 3 - Dimension]]), and let $T \in \mathcal{L}(V)$ be a complex-linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = \mathbb{C}^3$ ($n = 3$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $T(z_1, z_2, z_3) := (z_1 + z_2, z_2, z_3)$—where $p_T(z) = (z - 1_{\mathbb{C}})^2$ divides $\chi_T(z) = (z - 1_{\mathbb{C}})^3$ and both polynomials have zero set $\{1_{\mathbb{C}}\}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Part 1: Divisibility of $\chi_T$ by $p_T$
Because $V \neq \{0_V\}$ is finite-dimensional, [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial]] guarantees that the minimal polynomial $p_T \in \mathcal{P}(\mathbb{C})$ exists uniquely, is monic, and satisfies $1 \le \deg p_T \le n$. By [[Proof of The Cayley-Hamilton Theorem]], $\chi_T(T) = 0_{\mathcal{L}(V)}$, so $\chi_T$ is an annihilating polynomial of $T$ in $\mathcal{P}(\mathbb{C})$. Applying [[Proof of Divisibility Characterization of Annihilating Polynomials]] in [[Chapter 2 - The Minimal Polynomial]] establishes that $p_T$ divides $\chi_T$ in $\mathcal{P}(\mathbb{C})$; that is, there exists $q \in \mathcal{P}(\mathbb{C})$ such that
$$
\begin{gather}
\chi_T(z) = p_T(z) q(z). \tag{1}
\end{gather}
$$

---
### Part 2: Equality of the Zero Sets of $p_T$ and $\chi_T$
Let $Z(p_T) := \{\lambda \in \mathbb{C} : p_T(\lambda) = 0_{\mathbb{C}}\}$ and $Z(\chi_T) := \{\lambda \in \mathbb{C} : \chi_T(\lambda) = 0_{\mathbb{C}}\}$. By [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial]], the zeros of $p_T$ coincide with the spectrum $\sigma(T)$:
$$
\begin{gather}
Z(p_T) = \sigma(T). \tag{2}
\end{gather}
$$
On the other hand, because $V \neq \{0_V\}$, [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces]] ensures that $\sigma(T)$ is nonempty; let $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ ($m \ge 1$) be the distinct eigenvalues of $T$, so $\sigma(T) = \{\lambda_1, \dots, \lambda_m\}$. By [[Proof of Generalized Eigenspace Decomposition on Complex Vector Spaces]], $V = \bigoplus_{j=1}^m G(\lambda_j, T)$ with $d_j := \dim G(\lambda_j, T) \ge 1$ for every $j \in \{1, \dots, m\}$, and the characteristic polynomial is given by
$$
\begin{gather}
\chi_T(z) = \prod_{j=1}^m (z - \lambda_j)^{d_j}. \tag{3}
\end{gather}
$$
For any $\lambda \in \mathbb{C}$, the zero-product property in the field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) applied to step 3—noting that each exponent satisfies $d_j \ge 1$—implies that $\chi_T(\lambda) = 0_{\mathbb{C}}$ if and only if $\lambda - \lambda_j = 0_{\mathbb{C}}$ for some $j \in \{1, \dots, m\}$, which holds if and only if $\lambda \in \sigma(T)$. Hence
$$
\begin{gather}
Z(\chi_T) = \sigma(T). \tag{4}
\end{gather}
$$
Combining step 2 and step 4 yields $Z(p_T) = Z(\chi_T) = \sigma(T)$, showing that $p_T$ and $\chi_T$ share the exact same zeros in $\mathbb{C}$.
$$\textbf{Q.E.D.}$$
