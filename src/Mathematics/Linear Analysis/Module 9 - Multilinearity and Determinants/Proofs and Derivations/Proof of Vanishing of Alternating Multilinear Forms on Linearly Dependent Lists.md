---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional nonzero vector space over $\mathbb{F}$, and let $m$ be a positive integer. Let $\alpha \in V^{(m)}_{\mathrm{alt}}$ be an alternating $m$-linear form on $V$, and let $v_1, \dots, v_m \in V$ be a linearly dependent list in $V$ ([[Chapter 1 - Span and Linear Independence]]).

Taking $V = \mathbb{F}^2$, $m = 2$, $\alpha\bigl((x_1, x_2), (y_1, y_2)\bigr) := x_1 y_2 - x_2 y_1 \in V^{(2)}_{\mathrm{alt}}$, and the linearly dependent list $v_1 = (1, 2)$, $v_2 = (2, 4) = 2v_1$ supplies an explicit **Non-Vacuity Witness**: $\alpha$ is nonzero (since $\alpha\bigl((1, 0), (0, 1)\bigr) = 1$) and $\alpha(v_1, v_2) = 1 \cdot 4 - 2 \cdot 2 = 0$.

---
### Application of the Linear Dependence Lemma
Because $v_1, \dots, v_m$ is linearly dependent in $V$, by [[Proof of the Linear Dependence Lemma]] ([[Chapter 1 - Span and Linear Independence]]) there exists an index $k \in \{1, \dots, m\}$ such that
$$
v_k \in \operatorname{span}(v_1, \dots, v_{k-1}).
$$

There are two cases depending on whether $k = 1$ or $k \ge 2$:

1. **Case $k = 1$.** By convention, $\operatorname{span}() = \{0\}$ ([[Chapter 1 - Span and Linear Independence]]), so $v_1 = 0$. Because $\alpha \in V^{(m)}$, the map $v \mapsto \alpha(v, v_2, \dots, v_m)$ is a linear functional on $V$. Every linear map sends the additive identity to the additive identity ([[Chapter 1 - Vector Space of Linear Maps]]), so
   $$
   \alpha(v_1, v_2, \dots, v_m) = \alpha(0, v_2, \dots, v_m) = 0.
   $$

2. **Case $k \ge 2$.** Because $v_k \in \operatorname{span}(v_1, \dots, v_{k-1})$, there exist scalars $b_1, \dots, b_{k-1} \in \mathbb{F}$ such that
   $$
   v_k = \sum_{j=1}^{k-1} b_j v_j.
   $$
   By linearity of $\alpha$ in the $k$-th slot (holding $v_1, \dots, v_{k-1}, v_{k+1}, \dots, v_m$ fixed),
   $$
   \begin{aligned}
   \alpha(v_1, \dots, v_m)
   &= \alpha\!\left(v_1, \dots, v_{k-1}, \sum_{j=1}^{k-1} b_j v_j, v_{k+1}, \dots, v_m\right) \\
   &= \sum_{j=1}^{k-1} b_j \alpha(v_1, \dots, v_{k-1}, v_j, v_{k+1}, \dots, v_m).
   \end{aligned}
   $$
   For each $j \in \{1, \dots, k-1\}$, the indices $j$ and $k$ are distinct, and the input list $(v_1, \dots, v_{k-1}, v_j, v_{k+1}, \dots, v_m)$ has the same vector $v_j$ in both slot $j$ and slot $k$. Because $\alpha$ is alternating,
   $$
   \alpha(v_1, \dots, v_{k-1}, v_j, v_{k+1}, \dots, v_m) = 0 \qquad \text{for every } j \in \{1, \dots, k-1\}.
   $$
   Substituting this into the sum yields
   $$
   \alpha(v_1, \dots, v_m) = \sum_{j=1}^{k-1} b_j \cdot 0 = 0.
   $$

In both cases, $\alpha(v_1, \dots, v_m) = 0$.
$$
\textbf{Q.E.D.}
$$