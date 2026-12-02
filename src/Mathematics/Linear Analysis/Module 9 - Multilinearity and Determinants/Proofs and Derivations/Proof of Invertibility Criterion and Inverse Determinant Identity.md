---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional nonzero vector space over $\mathbb{F}$ with $n := \dim V \ge 1$ ([[Chapter 3 - Dimension]]), and let $T \in \mathcal{L}(V)$ ([[Chapter 1 - Vector Space of Linear Maps]]).

Taking $V = \mathbb{F}^2$ ($n = 2$) and $T(x_1, x_2) := (2x_1, 3x_2)$ supplies an explicit **Non-Vacuity Witness**: $T$ is invertible with $T^{-1}(x_1, x_2) = (\tfrac{1}{2}x_1, \tfrac{1}{3}x_2)$, $\det T = 6 \neq 0$, and $\det(T^{-1}) = \tfrac{1}{6} = (\det T)^{-1}$.

---
### Invertibility Implies Nonzero Determinant and Inverse Identity
Suppose first that $T$ is invertible, so there exists $T^{-1} \in \mathcal{L}(V)$ satisfying $T T^{-1} = I_V$ ([[Chapter 4 - Invertibility and Isomorphisms]]). Applying [[Proof of Elementary Scaling and Eigenbasis Identities for Operator Determinants]] ($\det I_V = 1$) and [[Proof of Multiplicativity of the Determinant for Operators and Matrices]] gives
$$
1 = \det I_V = \det(T T^{-1}) = (\det T)(\det(T^{-1})). \tag{1}
$$
If $\det T$ were $0$, the right-hand side of step 1 would equal $0$, contradicting $1 \neq 0$ in $\mathbb{F}$. Therefore $\det T \neq 0$, and multiplying both sides of step 1 by $(\det T)^{-1}$ yields $\det(T^{-1}) = (\det T)^{-1}$.

---
### Nonzero Determinant Implies Invertibility
Conversely, suppose $\det T \neq 0$. Because $V$ is finite-dimensional, $T \in \mathcal{L}(V)$ is invertible if and only if $T$ is injective, i.e., $\operatorname{null} T = \{0\}$ ([[Chapter 4 - Invertibility and Isomorphisms]]).

Suppose for contradiction that there exists a nonzero vector $v \in V \setminus \{0\}$ such that $Tv = 0$. Because $(v)$ is a linearly independent list of length $1$ in $V$, it can be extended to a basis $(v, e_2, \dots, e_n)$ of $V$ ([[Chapter 2 - Bases]]; when $n = 1$, $(v)$ is already a basis of $V$).

Because $\dim V^{(n)}_{\mathrm{alt}} = 1$ ([[Proof of One-Dimensionality of Top-Degree Alternating Forms]]), there exists a nonzero alternating $n$-linear form $\alpha \in V^{(n)}_{\mathrm{alt}}$. Because $(v, e_2, \dots, e_n)$ is a basis of $V$, it is linearly independent, so [[Proof of Top-Degree Alternating Form Criterion for Linear Independence]] implies $\alpha(v, e_2, \dots, e_n) \neq 0$. Since $\det T \neq 0$ and $\mathbb{F}$ has no zero divisors,
$$
\alpha_T(v, e_2, \dots, e_n) = (\det T)\,\alpha(v, e_2, \dots, e_n) \neq 0. \tag{2}
$$
On the other hand, because $Tv = 0$ and $\alpha$ is linear in its first slot,
$$
\alpha_T(v, e_2, \dots, e_n) = \alpha(Tv, Te_2, \dots, Te_n) = \alpha(0, Te_2, \dots, Te_n) = 0,
$$
contradicting step 2. Thus $\operatorname{null} T = \{0\}$, so $T$ is injective and therefore invertible ([[Chapter 4 - Invertibility and Isomorphisms]]).

$$
\textbf{Q.E.D.}
$$
