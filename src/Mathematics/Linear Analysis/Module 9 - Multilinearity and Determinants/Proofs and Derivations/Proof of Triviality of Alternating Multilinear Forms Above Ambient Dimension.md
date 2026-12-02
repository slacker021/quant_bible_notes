---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional nonzero vector space over $\mathbb{F}$ with $n := \dim V \ge 1$ ([[Chapter 3 - Dimension]]), and let $m$ be a positive integer satisfying $m > \dim V$.

Taking $V = \mathbb{F}^2$ (so $n = 2$) and $m = 3 > 2$ supplies an explicit **Non-Vacuity Witness**: the zero $3$-linear form $0 : (\mathbb{F}^2)^3 \to \mathbb{F}$ lies in $(\mathbb{F}^2)^{(3)}_{\mathrm{alt}}$, and any $\alpha \in (\mathbb{F}^2)^{(3)}_{\mathrm{alt}}$ vanishes on every triple $(v_1, v_2, v_3) \in (\mathbb{F}^2)^3$, so $(\mathbb{F}^2)^{(3)}_{\mathrm{alt}} = \{0\}$.

---
### Containment $\{0\} \subseteq V^{(m)}_{\mathrm{alt}}$
By [[Proof of Vector Space Structure and Dimension of Multilinear Forms]], the zero function $0 : V^m \to \mathbb{F}$ defined by $0(v_1, \dots, v_m) := 0$ belongs to $V^{(m)}$. Because $0(v_1, \dots, v_m) = 0$ for all $(v_1, \dots, v_m) \in V^m$, it vanishes in particular whenever $v_j = v_k$ for two distinct indices $j, k \in \{1, \dots, m\}$. Hence $0 \in V^{(m)}_{\mathrm{alt}}$, so $\{0\} \subseteq V^{(m)}_{\mathrm{alt}}$.

---
### Containment $V^{(m)}_{\mathrm{alt}} \subseteq \{0\}$
Let $\alpha \in V^{(m)}_{\mathrm{alt}}$ and let $(v_1, \dots, v_m) \in V^m$ be arbitrary. Because $V$ is finite-dimensional with $n = \dim V$, there exists a basis—and hence a spanning list—of $V$ of length $n$ ([[Chapter 2 - Bases]], [[Chapter 3 - Dimension]]). Because $m > n$, [[Proof that Length of Linearly Independent List is at Most Length of Spanning List]] ([[Chapter 1 - Span and Linear Independence]]) implies that the list $v_1, \dots, v_m$ cannot be linearly independent; therefore $v_1, \dots, v_m$ is linearly dependent in $V$.

By [[Proof of Vanishing of Alternating Multilinear Forms on Linearly Dependent Lists]], it follows that
$$
\alpha(v_1, \dots, v_m) = 0.
$$
Because $(v_1, \dots, v_m) \in V^m$ was arbitrary, $\alpha$ is the zero function on $V^m$, so $\alpha = 0$. Thus $V^{(m)}_{\mathrm{alt}} \subseteq \{0\}$, and combining both inclusions gives $V^{(m)}_{\mathrm{alt}} = \{0\}$.
$$
\textbf{Q.E.D.}
$$