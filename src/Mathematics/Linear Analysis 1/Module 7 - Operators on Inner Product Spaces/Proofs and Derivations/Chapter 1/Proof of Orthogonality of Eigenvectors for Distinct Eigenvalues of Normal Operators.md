---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field, let $V$ be a nonzero finite-dimensional inner product space over $\mathbb{F}$ with [[Chapter 1 - Inner Products and Norms|inner product]] $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$, let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Self-Adjoint and Normal Operators|normal operator]] ($TT^* = T^*T$), let $\alpha, \beta \in \mathbb{F}$ be distinct eigenvalues of $T$ ($\alpha \neq \beta$), and let $u, v \in V \setminus \{0_V\}$ be corresponding eigenvectors satisfying $Tu = \alpha u$ and $Tv = \beta v$. Taking $V = \mathbb{R}^2$ with the Euclidean inner product, $T(x_1, x_2) := (x_1, 2x_2)$, $\alpha = 1$, $\beta = 2$, $u = (1, 0)$, and $v = (0, 1)$—where $T$ is normal, $\alpha \neq \beta$, and $\langle u, v \rangle = 0$—supplies an explicit **Non-Vacuity Witness** satisfying all hypotheses.

Because $T$ is normal on the nonzero finite-dimensional inner product space $V$ and $Tv = \beta v$, all preconditions of the [[Proof of Null Space, Range, Shift, and Eigenvector Properties of Normal Operators|eigenvector property of normal operators]] are satisfied, yielding:
$$
\begin{gather}
T^*v = \bar{\beta}v. \tag{1}
\end{gather}
$$
Using homogeneity in the first slot, [[Chapter 1 - Inner Products and Norms|conjugate homogeneity]] in the second slot ($\langle u, \bar{\beta}v \rangle = \overline{\bar{\beta}}\langle u, v \rangle = \beta\langle u, v \rangle$), the defining property of the adjoint, and step 1:
$$
\begin{align}
(\alpha - \beta)\langle u, v \rangle &= \langle \alpha u, v \rangle - \langle u, \bar{\beta}v \rangle \\
&= \langle Tu, v \rangle - \langle u, T^*v \rangle \\
&= \langle Tu, v \rangle - \langle Tu, v \rangle = 0_{\mathbb{F}}. \tag{2}
\end{align}
$$
Because $\alpha \neq \beta$, the scalar $\alpha - \beta \in \mathbb{F}$ is nonzero and therefore invertible in $\mathbb{F}$. Multiplying step 2 by $(\alpha - \beta)^{-1}$ gives $\langle u, v \rangle = 0_{\mathbb{F}}$, so $u$ and $v$ are orthogonal.
$$\textbf{Q.E.D.}$$