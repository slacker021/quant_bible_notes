---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional nonzero vector space over $\mathbb{F}$ with $n := \dim V \ge 1$ ([[Chapter 3 - Dimension]]), let $\alpha \in V^{(n)}_{\mathrm{alt}}$ be a nonzero alternating $n$-linear form on $V$ ([[Chapter 2 - Alternating Multilinear Forms]]), and let $(e_1, \dots, e_n)$ be a list of $n$ vectors in $V$.

Taking $V = \mathbb{F}^2$ ($n = 2$), $\alpha_0((x_1, x_2), (y_1, y_2)) := x_1 y_2 - x_2 y_1 \in (\mathbb{F}^2)^{(2)}_{\mathrm{alt}}$, and the standard basis $(e_1, e_2)$ supplies an explicit **Non-Vacuity Witness**: $\alpha_0$ is nonzero, $(e_1, e_2)$ is linearly independent, and $\alpha_0(e_1, e_2) = 1 \neq 0$.

---
### Forward Implication: Nonzero Evaluation Implies Linear Independence
Suppose $\alpha(e_1, \dots, e_n) \neq 0$. If $(e_1, \dots, e_n)$ were linearly dependent, then $\alpha(e_1, \dots, e_n) = 0$ because every alternating multilinear form vanishes on every linearly dependent list ([[Chapter 2 - Alternating Multilinear Forms]]). This contradiction establishes that $(e_1, \dots, e_n)$ is linearly independent.

---
### Reverse Implication: Linear Independence Implies Nonzero Evaluation
Conversely, suppose $(e_1, \dots, e_n)$ is linearly independent. Because $n = \dim V$, every linearly independent list of length $n$ in $V$ is a basis of $V$ ([[Chapter 3 - Dimension]]).

Because $\alpha$ is nonzero (not the zero function on $V^n$), there exist vectors $v_1, \dots, v_n \in V$ such that $\alpha(v_1, \dots, v_n) \neq 0$. Expanding each $v_k$ ($1 \le k \le n$) in the basis $(e_1, \dots, e_n)$ as $v_k = \sum_{j=1}^n b_{j,k} e_j$ ($b_{j,k} \in \mathbb{F}$) and applying [[Proof of Coordinate Expansion Formula for Top-Degree Alternating Forms]] yields
$$
0 \neq \alpha(v_1, \dots, v_n) = \alpha(e_1, \dots, e_n) \sum_{(j_1, \dots, j_n) \in \operatorname{perm}_n} \operatorname{sign}(j_1, \dots, j_n)\, b_{j_1, 1} \cdots b_{j_n, n}. \tag{1}
$$
If $\alpha(e_1, \dots, e_n)$ were $0$, the right-hand side of step 1 would equal $0$, contradicting $\alpha(v_1, \dots, v_n) \neq 0$. Therefore $\alpha(e_1, \dots, e_n) \neq 0$.

$$
\textbf{Q.E.D.}
$$
