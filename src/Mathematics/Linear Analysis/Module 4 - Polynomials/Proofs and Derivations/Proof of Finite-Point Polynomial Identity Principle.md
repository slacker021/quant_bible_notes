---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $m \ge 0$ be a nonnegative integer, let $p, q \in \mathcal{P}_m(\mathbb{F})$ be [[Proof of Structure and Dimensionality of Polynomial Spaces|polynomials of degree at most $m$]] in the [[Chapter 1 - Span and Linear Independence|subspace]] $\mathcal{P}_m(\mathbb{F})$, and suppose there exist $m + 1$ distinct scalars $z_1, \dots, z_{m+1} \in \mathbb{F}$ such that $p(z_k) = q(z_k)$ for every $k \in \{1, \dots, m + 1\}$. Taking $m = 2$, $z_1 = -1_{\mathbb{F}}$, $z_2 = 0_{\mathbb{F}}$, $z_3 = 1_{\mathbb{F}}$, and $p(z) = q(z) := z^2 + 1_{\mathbb{F}} \in \mathcal{P}_2(\mathbb{F})$ supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Difference Polynomial and Contradiction via Degree Bound
Define the difference polynomial $h := p - q$. Because [[Proof of Structure and Dimensionality of Polynomial Spaces|$\mathcal{P}_m(\mathbb{F})$ is a subspace of $\mathcal{P}(\mathbb{F})$]], $h \in \mathcal{P}_m(\mathbb{F})$, so $\deg h \le m$, which also follows from the [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|degree of a difference]]. For every $k \in \{1, \dots, m + 1\}$:
$$
\begin{gather}
h(z_k) = p(z_k) - q(z_k) = 0_{\mathbb{F}}. \tag{1}
\end{gather}
$$
Suppose for contradiction that $h \neq 0_{\mathcal{P}_m(\mathbb{F})}$. By the [[Proof of Structure and Dimensionality of Polynomial Spaces|degree bound on $\mathcal{P}_m(\mathbb{F})$]], $\deg h \in \{0, 1, \dots, m\}$.
- **Boundary Case ($\deg h = 0$):** By definition of degree, $h(z) = c_0$ for some constant $c_0 \in \mathbb{F} \setminus \{0_{\mathbb{F}}\}$ and all $z \in \mathbb{F}$. Evaluating at $z_1$ in step 1 forces $c_0 = h(z_1) = 0_{\mathbb{F}}$, contradicting $c_0 \neq 0_{\mathbb{F}}$.
- **Positive-Degree Case ($1 \le \deg h \le m$):** By the [[Proof of Degree Upper Bound on Polynomial Zeros|degree upper bound on polynomial zeros]], $h$ has at most $\deg h \le m$ distinct zeros in $\mathbb{F}$. Yet step 1 exhibits $m + 1$ distinct zeros $z_1, \dots, z_{m+1} \in \mathbb{F}$ of $h$, yielding the contradiction $m + 1 \le \deg h \le m$.

In every case, $h = 0_{\mathcal{P}_m(\mathbb{F})}$, meaning $p - q = 0_{\mathcal{P}_m(\mathbb{F})}$ and therefore $p = q$ identically in $\mathcal{P}_m(\mathbb{F})$.
$$\textbf{Q.E.D.}$$