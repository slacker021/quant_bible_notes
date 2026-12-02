---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ and $W$ be nonzero finite-dimensional inner product spaces over $\mathbb{F}$ with additive identities $0_V \in V$ and $0_W \in W$ ([[Chapter 1 - Inner Products and Norms]]), and let $T \in \mathcal{L}(V, W)$ be a linear map with adjoint $T^* \in \mathcal{L}(W, V)$ ([[Proof of Linearity of the Adjoint Map]]). Taking $V = \mathbb{R}^2$ and $W = \mathbb{R}^3$ with their Euclidean inner products and $T(x_1, x_2) := (x_1, x_2, 0)$ yields $T^*(y_1, y_2, y_3) = (y_1, y_2)$; here $T$ is injective and $T^*$ is surjective, $\dim \operatorname{null} T^* = 1 = 0 + 3 - 2 = \dim \operatorname{null} T + \dim W - \dim V$, and $\dim \operatorname{range} T^* = 2 = \dim \operatorname{range} T$, providing an explicit **Non-Vacuity Witness**.

---
### Rank and Nullity Duality
By part (b) of [[Proof of Four Fundamental Subspace Relations for the Adjoint]], $\operatorname{range} T^* = (\operatorname{null} T)^\perp$. Because $\operatorname{null} T$ is a subspace of the finite-dimensional inner product space $V$ ([[Proof that the Null Space Is a Subspace]]), [[Proof of Dimension of the Orthogonal Complement]] applies and gives:
$$
\begin{gather}
\dim \operatorname{range} T^* = \dim(\operatorname{null} T)^\perp = \dim V - \dim \operatorname{null} T. \tag{1}
\end{gather}
Because the domain $V$ of $T$ is finite-dimensional, [[Proof of the Fundamental Theorem of Linear Maps]] gives $\dim V - \dim \operatorname{null} T = \dim \operatorname{range} T$. Substituting this into step 1 yields:
$$
\begin{gather}
\dim \operatorname{range} T^* = \dim \operatorname{range} T. \tag{2}
\end{gather}
Next, because the domain $W$ of $T^* \in \mathcal{L}(W, V)$ is finite-dimensional, [[Proof of the Fundamental Theorem of Linear Maps]] applied to $T^*$ gives $\dim \operatorname{null} T^* = \dim W - \dim \operatorname{range} T^*$. Combining this with step 2 and $\dim \operatorname{range} T = \dim V - \dim \operatorname{null} T$ yields:
$$
\begin{gather}
\dim \operatorname{null} T^* = \dim W - \dim \operatorname{range} T = \dim W - (\dim V - \dim \operatorname{null} T) = \dim \operatorname{null} T + \dim W - \dim V. \tag{3}
\end{gather}

---
### Injectivity and Surjectivity Duality
To prove that $T$ is injective if and only if $T^*$ is surjective, invoke [[Proof of Null-Space Criterion for Injectivity]], [[Proof of Elementary Properties of Orthogonal Complements]], [[Proof of Trivial Orthogonal Complement Criterion for Full Space]], and part (b) of [[Proof of Four Fundamental Subspace Relations for the Adjoint]]:
$$
\begin{align*}
T \text{ is injective} &\iff \operatorname{null} T = \{0_V\} \\
&\iff (\operatorname{null} T)^\perp = \{0_V\}^\perp = V \\
&\iff \operatorname{range} T^* = V \\
&\iff T^* \text{ is surjective}.
\end{align*}
$$
Note that $(\operatorname{null} T)^\perp = V \implies \operatorname{null} T = \{0_V\}$ holds because $\operatorname{null} T$ is a finite-dimensional subspace of $V$, so [[Proof of Double Orthogonal Complement Recovery]] gives $\operatorname{null} T = ((\operatorname{null} T)^\perp)^\perp = V^\perp = \{0_V\}$.

To prove that $T$ is surjective if and only if $T^*$ is injective, note that $\operatorname{range} T$ is a finite-dimensional subspace of $W$ ([[Proof that the Range Is a Subspace]]), so [[Proof of Double Orthogonal Complement Recovery]] and [[Proof of Elementary Properties of Orthogonal Complements]] imply $\operatorname{range} T = W \iff (\operatorname{range} T)^\perp = \{0_W\}$. Combining this with part (a) of [[Proof of Four Fundamental Subspace Relations for the Adjoint]] and [[Proof of Null-Space Criterion for Injectivity]] for $T^*$ gives:
$$
\begin{align*}
T \text{ is surjective} &\iff \operatorname{range} T = W \\
&\iff (\operatorname{range} T)^\perp = \{0_W\} \\
&\iff \operatorname{null} T^* = \{0_W\} \\
&\iff T^* \text{ is injective}.
\end{align*}
$$
$$\textbf{Q.E.D.}$$