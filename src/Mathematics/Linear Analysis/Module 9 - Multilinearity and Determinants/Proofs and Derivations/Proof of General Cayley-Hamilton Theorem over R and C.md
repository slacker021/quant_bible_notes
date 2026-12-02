---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with additive identity $0_V \in V$ and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), and let $T \in \mathcal{L}(V)$ ([[Chapter 1 - Vector Space of Linear Maps]]). Define the characteristic polynomial $q \in \mathcal{P}(\mathbb{F})$ of $T$ by
$$
q(z) := \det(z I_V - T) \qquad (z \in \mathbb{F})
$$
([[Chapter 3 - Determinants]]).

Taking $V = \mathbb{R}^2$ ($n = 2$) with $T_0(x_1, x_2) := (-x_2, x_1)$ supplies an explicit **Non-Vacuity Witness** over $\mathbb{R}$: $T_0$ has no real eigenvalues, yet $q(z) = \det \begin{pmatrix} z & 1 \\ -1 & z \end{pmatrix} = z^2 + 1$ satisfies $q(T_0) = T_0^2 + I_{\mathbb{R}^2} = -I_{\mathbb{R}^2} + I_{\mathbb{R}^2} = 0_{\mathcal{L}(\mathbb{R}^2)}$.

---
### Boundary Case $n = 0$
If $n = 0$, then $V = \{0_V\}$, so $\mathcal{L}(V) = \{0_{\mathcal{L}(V)}\}$ and $q(T) = 0_{\mathcal{L}(V)}$ holds identically. Assume henceforth that $n \ge 1$.

---
### Case 1: $\mathbb{F} = \mathbb{C}$
Suppose $\mathbb{F} = \mathbb{C}$. Let $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ ($m \ge 1$) be the distinct eigenvalues of $T$ with algebraic multiplicities $d_1, \dots, d_m \ge 1$ ([[Chapter 2 - The Minimal Polynomial]]). By [[Proof of Determinant Representation of the Complex Characteristic Polynomial]],
$$
q(z) = \det(z I_V - T) = \prod_{j=1}^m (z - \lambda_j)^{d_j} = \chi_T(z) \qquad \text{for all } z \in \mathbb{C}. \tag{1}
$$
Invoking [[Proof of The Cayley-Hamilton Theorem]] directly on step 1 gives $q(T) = \chi_T(T) = 0_{\mathcal{L}(V)}$.

---
### Case 2: $\mathbb{F} = \mathbb{R}$
Suppose now that $\mathbb{F} = \mathbb{R}$. Fix a basis $(e_1, \dots, e_n)$ of $V$ ([[Chapter 2 - Bases]]), and let $A := \mathcal{M}\bigl(T, (e_1, \dots, e_n)\bigr) \in \mathbb{R}^{n,n}$ be the matrix of $T$ with respect to $(e_1, \dots, e_n)$ ([[Chapter 3 - Matrices]]). Because $\mathbb{R} \subseteq \mathbb{C}$, $A$ may be viewed as a matrix in $\mathbb{C}^{n,n}$; let $S \in \mathcal{L}(\mathbb{C}^n)$ be the unique complex-linear operator whose matrix with respect to the standard basis of $\mathbb{C}^n$ equals $A$ ([[Chapter 3 - Matrices]]).

For every $z \in \mathbb{R}$, the matrix of $z I_V - T$ with respect to $(e_1, \dots, e_n)$ is $z I_n - A$, which is identical to the matrix of $z I_{\mathbb{C}^n} - S$ with respect to the standard basis of $\mathbb{C}^n$. Applying the operator-to-matrix determinant equality ([[Chapter 3 - Determinants]]) gives
$$
q(z) = \det(z I_V - T) = \det(z I_n - A) = \det(z I_{\mathbb{C}^n} - S) \qquad \text{for all } z \in \mathbb{R}. \tag{2}
$$
Let $q_{\mathbb{C}} \in \mathcal{P}(\mathbb{C})$ denote the characteristic polynomial of $S$, defined by $q_{\mathbb{C}}(z) := \det(z I_{\mathbb{C}^n} - S)$ for $z \in \mathbb{C}$. By the formula for the determinant of a matrix ([[Chapter 3 - Determinants]]), both $q(z)$ and $q_{\mathbb{C}}(z)$ are polynomials in $z$ of degree $n$, and step 2 shows that $q(z) = q_{\mathbb{C}}(z)$ for all $z \in \mathbb{R}$. Because $\mathbb{R}$ is an infinite subset of $\mathbb{C}$, two polynomials over $\mathbb{C}$ that agree on $\mathbb{R}$ have identical coefficients ([[Chapter 1 - Polynomials]]), so
$$
q(z) = q_{\mathbb{C}}(z) = \sum_{k=0}^n c_k z^k
$$
with $c_0, \dots, c_n \in \mathbb{R}$.

By Case 1 applied to $S \in \mathcal{L}(\mathbb{C}^n)$, $q_{\mathbb{C}}(S) = 0_{\mathcal{L}(\mathbb{C}^n)}$. Because the matrix representation maps $\mathcal{M}\bigl(\cdot, (e_1, \dots, e_n)\bigr) : \mathcal{L}(V) \to \mathbb{R}^{n,n}$ and $\mathcal{M}(\cdot) : \mathcal{L}(\mathbb{C}^n) \to \mathbb{C}^{n,n}$ are algebra isomorphisms preserving sums, scalar multiples, identity, and composition as matrix multiplication ([[Chapter 3 - Matrices]], [[Chapter 4 - Invertibility and Isomorphisms]]),
$$
\mathcal{M}\bigl(q(T), (e_1, \dots, e_n)\bigr) = \sum_{k=0}^n c_k A^k = \mathcal{M}\bigl(q_{\mathbb{C}}(S)\bigr) = 0_{n,n}. \tag{3}
$$
Because $\mathcal{M}\bigl(\cdot, (e_1, \dots, e_n)\bigr)$ is injective ([[Chapter 4 - Invertibility and Isomorphisms]]), step 3 implies $q(T) = 0_{\mathcal{L}(V)}$.

$$
\textbf{Q.E.D.}
$$