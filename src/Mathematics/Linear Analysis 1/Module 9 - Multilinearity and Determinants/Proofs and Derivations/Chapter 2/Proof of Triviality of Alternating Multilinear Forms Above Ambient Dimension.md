---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ be a finite-dimensional nonzero vector space over $\mathbb{F}$ with [[Chapter 3 - Dimension|dimension]] $n := \dim V \ge 1$, and let $m$ be a positive integer satisfying $m > \dim V$.

Taking $V = \mathbb{F}^2$ (so $n = 2$) and $m = 3 > 2$ supplies an explicit **Non-Vacuity Witness**: the zero $3$-linear form $0 : (\mathbb{F}^2)^3 \to \mathbb{F}$ lies in $(\mathbb{F}^2)^{(3)}_{\mathrm{alt}}$, confirming that the hypotheses $n \ge 1$ and $m > n$ are simultaneously satisfiable and $(\mathbb{F}^2)^{(3)}_{\mathrm{alt}}$ is nonempty (with $(\mathbb{F}^2)^{(3)}_{\mathrm{alt}} = \{0\}$ and $\dim (\mathbb{F}^2)^{(3)}_{\mathrm{alt}} = 0$ established by the argument below).

---
### Containment $\{0\} \subseteq V^{(m)}_{\mathrm{alt}}$
By the [[Proof of Vector Space Structure and Dimension of Multilinear Forms|vector space structure of multilinear forms]], the zero function $0 : V^m \to \mathbb{F}$ defined by $0(v_1, \dots, v_m) := 0$ belongs to $V^{(m)}$. Because $0(v_1, \dots, v_m) = 0$ for all $(v_1, \dots, v_m) \in V^m$, it vanishes in particular whenever $v_j = v_k$ for two distinct indices $j, k \in \{1, \dots, m\}$. Hence $0 \in V^{(m)}_{\mathrm{alt}}$, so $\{0\} \subseteq V^{(m)}_{\mathrm{alt}}$.

---
### Containment $V^{(m)}_{\mathrm{alt}} \subseteq \{0\}$
Let $\alpha \in V^{(m)}_{\mathrm{alt}}$ and let $(v_1, \dots, v_m) \in V^m$ be arbitrary. Because $V$ is finite-dimensional with [[Chapter 3 - Dimension|dimension]] $n = \dim V$, there exists a [[Chapter 2 - Bases|basis]]—and hence a spanning list—of $V$ of length $n$. Because $m > n$, the [[Proof that Length of Linearly Independent List is at Most Length of Spanning List|bound on the length of a linearly independent list]] implies that the list $v_1, \dots, v_m$ cannot be [[Chapter 1 - Span and Linear Independence|linearly independent]]; therefore $v_1, \dots, v_m$ is linearly dependent in $V$.

Since [[Proof of Vanishing of Alternating Multilinear Forms on Linearly Dependent Lists|alternating multilinear forms vanish on linearly dependent lists]], it follows that
$$
\alpha(v_1, \dots, v_m) = 0.
$$
Because $(v_1, \dots, v_m) \in V^m$ was arbitrary, $\alpha$ is the zero function on $V^m$, so $\alpha = 0$. Thus $V^{(m)}_{\mathrm{alt}} \subseteq \{0\}$, and combining both inclusions gives $V^{(m)}_{\mathrm{alt}} = \{0\}$. Because $\{0\}$ is the zero vector space, its [[Chapter 3 - Dimension|dimension]] satisfies $\dim V^{(m)}_{\mathrm{alt}} = \dim \{0\} = 0$.
$$
\textbf{Q.E.D.}
$$