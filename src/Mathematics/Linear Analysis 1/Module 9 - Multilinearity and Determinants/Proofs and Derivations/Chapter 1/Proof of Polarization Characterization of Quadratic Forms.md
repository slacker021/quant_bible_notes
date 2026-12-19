---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], noting that $\operatorname{char}(\mathbb{F}) \neq 2$ so that $\frac{1}{2} \in \mathbb{F}$ exists. Let $V$ be a [[Chapter 3 - Dimension|finite-dimensional]] nonzero vector space over $\mathbb{F}$, and let $q : V \to \mathbb{F}$ be a function.

As an explicit **Non-Vacuity Witness**, taking $V = \mathbb{F}^2$ and $q_0(x_1, x_2) := x_1^2 + 4x_1 x_2 - x_2^2$, all four conditions hold simultaneously: $q_0$ is a quadratic form represented by the unique symmetric bilinear form $\rho_0((x_1, x_2), (y_1, y_2)) := x_1 y_1 + 2x_1 y_2 + 2x_2 y_1 - x_2 y_2 \in V^{(2)}_{\mathrm{sym}}$, satisfies $q_0(\lambda v) = \lambda^2 q_0(v)$ and $q_0(2v) = 4q_0(v)$, and satisfies $q_0(u + w) - q_0(u) - q_0(w) = 2\rho_0(u, w) \in V^{(2)}_{\mathrm{sym}}$.

---
### (a) Implies (b)
Suppose $q$ is a quadratic form on $V$. By [[Chapter 1 - Bilinear Forms and Quadratic Forms|definition]], there exists $\beta \in V^{(2)}$ such that $q = q_\beta$. By the [[Proof of Direct-Sum Decomposition of Bilinear Forms into Symmetric and Alternating Parts|direct-sum decomposition of bilinear forms]], $V^{(2)} = V^{(2)}_{\mathrm{sym}} \oplus V^{(2)}_{\mathrm{alt}}$, so there exist $\rho \in V^{(2)}_{\mathrm{sym}}$ and $\alpha \in V^{(2)}_{\mathrm{alt}}$ such that $\beta = \rho + \alpha$. Because $\alpha$ is alternating, $\alpha(v, v) = 0$ for every $v \in V$, and hence
$$
\begin{gather}
q(v) = \beta(v, v) = \rho(v, v) + \alpha(v, v) = \rho(v, v) = q_\rho(v) \qquad \forall v \in V. \tag{1}
\end{gather}
Thus $q = q_\rho$ with $\rho \in V^{(2)}_{\mathrm{sym}}$. To establish uniqueness, suppose $\rho' \in V^{(2)}_{\mathrm{sym}}$ also satisfies $q = q_{\rho'}$. Then for every $v \in V$,
$$(\rho' - \rho)(v, v) = \rho'(v, v) - \rho(v, v) = q_{\rho'}(v) - q_\rho(v) = q(v) - q(v) = 0,$$
so $\rho' - \rho \in V^{(2)}_{\mathrm{alt}}$. Because $V^{(2)}_{\mathrm{sym}}$ is a [[Proof of Direct-Sum Decomposition of Bilinear Forms into Symmetric and Alternating Parts|subspace]] of $V^{(2)}$, $\rho' - \rho \in V^{(2)}_{\mathrm{sym}}$ as well. Therefore $\rho' - \rho \in V^{(2)}_{\mathrm{sym}} \cap V^{(2)}_{\mathrm{alt}} = \{0_{V^{(2)}}\}$ by the [[Proof of Direct-Sum Decomposition of Bilinear Forms into Symmetric and Alternating Parts|direct-sum decomposition]], which yields $\rho' = \rho$.

---
### (b) Implies (c)
Suppose there exists a unique $\rho \in V^{(2)}_{\mathrm{sym}}$ such that $q = q_\rho$. For every $\lambda \in \mathbb{F}$ and $v \in V$, bilinearity of $\rho$ gives
$$
\begin{gather}
q(\lambda v) = \rho(\lambda v, \lambda v) = \lambda \rho(v, \lambda v) = \lambda^2 \rho(v, v) = \lambda^2 q(v). \tag{2}
\end{gather}
Furthermore, for all $u, w \in V$, bilinearity and symmetry of $\rho$ yield
$$
\begin{gather}
q(u + w) - q(u) - q(w) = \rho(u + w, u + w) - \rho(u, u) - \rho(w, w) = \rho(u, w) + \rho(w, u) = 2\rho(u, w). \tag{3}
\end{gather}
Because $V^{(2)}_{\mathrm{sym}}$ is a subspace of $V^{(2)}$, $2\rho \in V^{(2)}_{\mathrm{sym}}$. Thus the function $(u, w) \mapsto q(u + w) - q(u) - q(w)$ belongs to $V^{(2)}_{\mathrm{sym}}$.

---
### (c) Implies (d)
Suppose (c) holds. Setting $\lambda = 2 \in \mathbb{F}$ in $q(\lambda v) = \lambda^2 q(v)$ yields $q(2v) = 2^2 q(v) = 4q(v)$ for all $v \in V$, and the condition that $(u, w) \mapsto q(u + w) - q(u) - q(w)$ belongs to $V^{(2)}_{\mathrm{sym}}$ holds directly by hypothesis.

---
### (d) Implies (a)
Suppose (d) holds, so that $q(2v) = 4q(v)$ for all $v \in V$ and the function $\gamma : V \times V \to \mathbb{F}$ defined by $\gamma(u, w) := q(u + w) - q(u) - q(w)$ belongs to $V^{(2)}_{\mathrm{sym}}$. Because $\operatorname{char}(\mathbb{F}) \neq 2$ and $V^{(2)}_{\mathrm{sym}}$ is a subspace of $V^{(2)}$, the scalar multiple $\rho := \frac{1}{2}\gamma$ belongs to $V^{(2)}_{\mathrm{sym}} \subseteq V^{(2)}$:
$$
\begin{gather}
\rho(u, w) = \frac{q(u + w) - q(u) - q(w)}{2} \qquad \forall u, w \in V. \tag{4}
\end{gather}
$$
For every $v \in V$, setting $u = w = v$ in step 4 and applying $q(2v) = 4q(v)$ yields
$$q_\rho(v) = \rho(v, v) = \frac{q(2v) - q(v) - q(v)}{2} = \frac{4q(v) - 2q(v)}{2} = q(v).$$
Hence $q = q_\rho$ for $\rho \in V^{(2)}$, proving that $q$ is a quadratic form on $V$.

$$
\textbf{Q.E.D.}
$$
