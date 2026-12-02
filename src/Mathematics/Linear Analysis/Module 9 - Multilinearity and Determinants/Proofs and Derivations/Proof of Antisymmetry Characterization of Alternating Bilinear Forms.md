---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), noting that $\operatorname{char}(\mathbb{F}) \neq 2$ (specifically, $1_{\mathbb{F}} + 1_{\mathbb{F}} = 2 \neq 0_{\mathbb{F}}$, so $2$ is invertible in $\mathbb{F}$). Let $V$ be a finite-dimensional nonzero vector space over $\mathbb{F}$ with additive identity $0_V$ ([[Chapter 3 - Dimension]]), and let $\alpha \in V^{(2)}$ be a bilinear form on $V$ ([[Chapter 1 - Bilinear Forms and Quadratic Forms]]).

As an explicit **Non-Vacuity Witness**, if $\dim V \ge 2$ and $(e_1, \dots, e_n)$ is a basis of $V$ with dual basis $(\varphi_1, \dots, \varphi_n)$ of $V'$ ([[Chapter 6 - Duality]]), then the bilinear form $\alpha_0(u, w) := \varphi_1(u)\varphi_2(w) - \varphi_2(u)\varphi_1(w)$ satisfies both $\alpha_0(v, v) = 0$ for all $v \in V$ and $\alpha_0(u, w) = -\alpha_0(w, u)$ for all $u, w \in V$ (with $\alpha_0(e_1, e_2) = 1 \neq 0$); if $\dim V = 1$, the zero bilinear form $0_{V^{(2)}}$ satisfies both conditions.

---
### Alternating Implies Antisymmetry
Suppose $\alpha \in V^{(2)}_{\mathrm{alt}}$, so that $\alpha(v, v) = 0$ for every $v \in V$. Let $u, w \in V$ be arbitrary. Because $u + w \in V$, the alternating property yields $\alpha(u + w, u + w) = 0$. Applying linearity in the first slot (holding $u + w$ fixed in the second slot) and then linearity in the second slot (holding $u$ and $w$ fixed in the first slot) gives
$$
\begin{gather}
0 = \alpha(u + w, u + w) = \alpha(u, u + w) + \alpha(w, u + w) = \alpha(u, u) + \alpha(u, w) + \alpha(w, u) + \alpha(w, w). \tag{1}
\end{gather}
Because $\alpha$ is alternating, $\alpha(u, u) = 0$ and $\alpha(w, w) = 0$. Substituting these values into step 1 yields $\alpha(u, w) + \alpha(w, u) = 0$, and adding $-\alpha(w, u)$ to both sides establishes $\alpha(u, w) = -\alpha(w, u)$.

---
### Antisymmetry Implies Alternating
Conversely, suppose $\alpha(u, w) = -\alpha(w, u)$ for all $u, w \in V$. For an arbitrary $v \in V$, setting $u = w = v$ gives $\alpha(v, v) = -\alpha(v, v)$. Adding $\alpha(v, v)$ to both sides produces
$$
\begin{gather}
2\alpha(v, v) = \alpha(v, v) + \alpha(v, v) = 0. \tag{2}
\end{gather}
Because $\operatorname{char}(\mathbb{F}) \neq 2$, the scalar $2 \in \mathbb{F}$ is nonzero and possesses the multiplicative inverse $\frac{1}{2} \in \mathbb{F}$. Multiplying both sides of step 2 by $\frac{1}{2}$ yields $\alpha(v, v) = 0$. Because $v \in V$ was arbitrary, $\alpha \in V^{(2)}_{\mathrm{alt}}$.

$$
\textbf{Q.E.D.}
$$
