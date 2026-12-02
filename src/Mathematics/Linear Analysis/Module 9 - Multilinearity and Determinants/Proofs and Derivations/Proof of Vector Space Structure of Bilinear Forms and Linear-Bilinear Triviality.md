---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), and let $V$ be a finite-dimensional nonzero vector space over $\mathbb{F}$. Let $V^{(2)}$ denote the set of all bilinear forms $\beta : V \times V \to \mathbb{F}$, meaning functions such that $v \mapsto \beta(v, u)$ and $v \mapsto \beta(u, v)$ are both linear functionals on $V$ for every $u \in V$. Equip $\mathbb{F}^{V \times V}$, the set of all functions from $V \times V$ to $\mathbb{F}$, with the usual pointwise vector space operations ([[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]]): for $f, g \in \mathbb{F}^{V \times V}$, $\lambda \in \mathbb{F}$, and $(u, v) \in V \times V$,
$$
(f + g)(u, v) := f(u, v) + g(u, v), \qquad (\lambda f)(u, v) := \lambda f(u, v).
$$

Taking $V = \mathbb{F}$ (with $\dim \mathbb{F} = 1 > 0$) and $\alpha, \beta : \mathbb{F} \times \mathbb{F} \to \mathbb{F}$ defined by $\alpha(x, y) := xy$ and $\beta(x, y) := 2xy$ supplies an explicit **Non-Vacuity Witness**: both $\alpha$ and $\beta$ are nonzero elements of $V^{(2)}$, their sum $(\alpha + \beta)(x, y) = 3xy$ lies in $V^{(2)}$, neither $\alpha$ nor $\beta$ is linear on $\mathbb{F} \times \mathbb{F}$ (since $\alpha(2, 2) = 4 \neq 2 = 2\alpha(1, 1)$), and the zero bilinear form $0(x, y) := 0$ is both bilinear and linear on $\mathbb{F} \times \mathbb{F}$.

---
### Vector Space Structure of $V^{(2)}$
Because $V^{(2)} \subseteq \mathbb{F}^{V \times V}$ and $\mathbb{F}^{V \times V}$ is a vector space over $\mathbb{F}$ under pointwise addition and scalar multiplication ([[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]]), by the subspace criterion ([[Chapter 3 - Subspaces, Sums, and Direct Sums]]) it suffices to verify that $V^{(2)}$ contains the zero function and is closed under addition and scalar multiplication.

1. **Zero element.** Let $0 : V \times V \to \mathbb{F}$ denote the zero function, $0(u, v) := 0$ for all $(u, v) \in V \times V$. For every $u \in V$, the maps $v \mapsto 0(v, u) = 0$ and $v \mapsto 0(u, v) = 0$ are both the zero linear functional on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). Hence $0 \in V^{(2)}$.

2. **Closure under addition.** Let $\alpha, \beta \in V^{(2)}$ and fix $u \in V$. For all $v_1, v_2 \in V$ and $\lambda \in \mathbb{F}$, linearity of $v \mapsto \alpha(v, u)$ and $v \mapsto \beta(v, u)$ gives
   $$
   \begin{aligned}
   (\alpha + \beta)(v_1 + \lambda v_2, u) &= \alpha(v_1 + \lambda v_2, u) + \beta(v_1 + \lambda v_2, u) \\
   &= \alpha(v_1, u) + \lambda \alpha(v_2, u) + \beta(v_1, u) + \lambda \beta(v_2, u) \\
   &= (\alpha + \beta)(v_1, u) + \lambda (\alpha + \beta)(v_2, u).
   \end{aligned}
   $$
   Thus $v \mapsto (\alpha + \beta)(v, u)$ is a linear functional on $V$. By the identical calculation in the second slot,
   $$
   \begin{aligned}
   (\alpha + \beta)(u, v_1 + \lambda v_2) &= \alpha(u, v_1 + \lambda v_2) + \beta(u, v_1 + \lambda v_2) \\
   &= \alpha(u, v_1) + \lambda \alpha(u, v_2) + \beta(u, v_1) + \lambda \beta(u, v_2) \\
   &= (\alpha + \beta)(u, v_1) + \lambda (\alpha + \beta)(u, v_2),
   \end{aligned}
   $$
   so $v \mapsto (\alpha + \beta)(u, v)$ is also a linear functional on $V$. Hence $\alpha + \beta \in V^{(2)}$.

3. **Closure under scalar multiplication.** Let $\beta \in V^{(2)}$, $\lambda \in \mathbb{F}$, and fix $u \in V$. For all $v_1, v_2 \in V$ and $\mu \in \mathbb{F}$,
   $$
   \begin{aligned}
   (\lambda \beta)(v_1 + \mu v_2, u) &= \lambda \beta(v_1 + \mu v_2, u) \\
   &= \lambda \bigl(\beta(v_1, u) + \mu \beta(v_2, u)\bigr) \\
   &= (\lambda \beta)(v_1, u) + \mu (\lambda \beta)(v_2, u),
   \end{aligned}
   $$
   and similarly
   $$
   \begin{aligned}
   (\lambda \beta)(u, v_1 + \mu v_2) &= \lambda \beta(u, v_1 + \mu v_2) \\
   &= \lambda \bigl(\beta(u, v_1) + \mu \beta(u, v_2)\bigr) \\
   &= (\lambda \beta)(u, v_1) + \mu (\lambda \beta)(u, v_2).
   \end{aligned}
   $$
   Thus $v \mapsto (\lambda \beta)(v, u)$ and $v \mapsto (\lambda \beta)(u, v)$ are both linear functionals on $V$, so $\lambda \beta \in V^{(2)}$.

Therefore $V^{(2)}$ is a subspace of $\mathbb{F}^{V \times V}$, and hence is a vector space over $\mathbb{F}$ under pointwise operations.

---
### Linear-Bilinear Triviality
Suppose $\beta \in V^{(2)}$ is also a linear functional on the product vector space $V \times V$ ([[Chapter 5 - Products and Quotients of Vector Spaces]]). Let $(u, v) \in V \times V$ be arbitrary. By definition of addition in $V \times V$, $(u, v) = (u, 0) + (0, v)$. Because $\beta : V \times V \to \mathbb{F}$ is linear on $V \times V$,
$$
\begin{gather}
\beta(u, v) = \beta\bigl((u, 0) + (0, v)\bigr) = \beta(u, 0) + \beta(0, v). \tag{1}
\end{gather}
$$
On the other hand, because $\beta \in V^{(2)}$:
- Fixing $u \in V$, the map $w \mapsto \beta(u, w)$ is a linear functional on $V$, and every linear map sends the additive identity to the additive identity ([[Chapter 1 - Vector Space of Linear Maps]]); hence $\beta(u, 0) = 0$.
- Fixing $v \in V$, the map $w \mapsto \beta(w, v)$ is a linear functional on $V$, so $\beta(0, v) = 0$.

Substituting $\beta(u, 0) = 0$ and $\beta(0, v) = 0$ into step 1 yields $\beta(u, v) = 0 + 0 = 0$. Because $(u, v) \in V \times V$ was arbitrary, $\beta = 0$.
$$
\textbf{Q.E.D.}
$$
