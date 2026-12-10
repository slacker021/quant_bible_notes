---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]], let $V$ and $W$ be nonzero finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product spaces]] over $\mathbb{F}$ with additive identities $0_V \in V$ and $0_W \in W$, and let $T \in \mathcal{L}(V, W)$ be a linear map with [[Proof of Linearity of the Adjoint Map|adjoint]] $T^* \in \mathcal{L}(W, V)$. Taking $V = \mathbb{R}^2$ and $W = \mathbb{R}^3$ with their Euclidean inner products and $T(x_1, x_2) := (x_1, x_2, 0)$ yields $T^*(y_1, y_2, y_3) = (y_1, y_2)$; here $T$ is injective and $T^*$ is surjective, $\dim \operatorname{null} T^* = 1 = 0 + 3 - 2 = \dim \operatorname{null} T + \dim W - \dim V$, and $\dim \operatorname{range} T^* = 2 = \dim \operatorname{range} T$, providing an explicit **Non-Vacuity Witness**.

---
### Rank and Nullity Duality
By part (b) of the [[Proof of Four Fundamental Subspace Relations for the Adjoint|four fundamental subspace relations for the adjoint]], $\operatorname{range} T^* = (\operatorname{null} T)^\perp$. Because $\operatorname{null} T$ is a [[Proof that the Null Space Is a Subspace|subspace]] of the finite-dimensional inner product space $V$, the [[Proof of Dimension of the Orthogonal Complement|dimension formula for the orthogonal complement]] applies and gives:
$$
\begin{gather}
\dim \operatorname{range} T^* = \dim(\operatorname{null} T)^\perp = \dim V - \dim \operatorname{null} T. \tag{1}
\end{gather}
Because the domain $V$ of $T$ is finite-dimensional, the [[Proof of the Fundamental Theorem of Linear Maps|Fundamental Theorem of Linear Maps]] gives $\dim V - \dim \operatorname{null} T = \dim \operatorname{range} T$. Substituting this into step 1 yields:
$$
\begin{gather}
\dim \operatorname{range} T^* = \dim \operatorname{range} T. \tag{2}
\end{gather}
Next, because the domain $W$ of $T^* \in \mathcal{L}(W, V)$ is finite-dimensional, the [[Proof of the Fundamental Theorem of Linear Maps|Fundamental Theorem of Linear Maps]] applied to $T^*$ gives $\dim \operatorname{null} T^* = \dim W - \dim \operatorname{range} T^*$. Combining this with step 2 and $\dim \operatorname{range} T = \dim V - \dim \operatorname{null} T$ yields:
$$
\begin{gather}
\dim \operatorname{null} T^* = \dim W - \dim \operatorname{range} T = \dim W - (\dim V - \dim \operatorname{null} T) = \dim \operatorname{null} T + \dim W - \dim V. \tag{3}
\end{gather}

---
### Injectivity and Surjectivity Duality
To prove that $T$ is injective if and only if $T^*$ is surjective, invoke the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]], [[Proof of Elementary Properties of Orthogonal Complements|elementary properties of orthogonal complements]], the [[Proof of Trivial Orthogonal Complement Criterion for Full Space|trivial orthogonal complement criterion for the full space]], and part (b) of the [[Proof of Four Fundamental Subspace Relations for the Adjoint|four fundamental subspace relations for the adjoint]]:
$$
\begin{align*}
T \text{ is injective} &\iff \operatorname{null} T = \{0_V\} \\
&\iff (\operatorname{null} T)^\perp = \{0_V\}^\perp = V \\
&\iff \operatorname{range} T^* = V \\
&\iff T^* \text{ is surjective}.
\end{align*}
$$
Note that $(\operatorname{null} T)^\perp = V \implies \operatorname{null} T = \{0_V\}$ holds because $\operatorname{null} T$ is a finite-dimensional subspace of $V$, so [[Proof of Double Orthogonal Complement Recovery|double orthogonal complement recovery]] gives $\operatorname{null} T = ((\operatorname{null} T)^\perp)^\perp = V^\perp = \{0_V\}$.

To prove that $T$ is surjective if and only if $T^*$ is injective, note that $\operatorname{range} T$ is a finite-dimensional [[Proof that the Range Is a Subspace|subspace]] of $W$, so [[Proof of Double Orthogonal Complement Recovery|double orthogonal complement recovery]] and [[Proof of Elementary Properties of Orthogonal Complements|elementary properties of orthogonal complements]] imply $\operatorname{range} T = W \iff (\operatorname{range} T)^\perp = \{0_W\}$. Combining this with part (a) of the [[Proof of Four Fundamental Subspace Relations for the Adjoint|four fundamental subspace relations for the adjoint]] and the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]] for $T^*$ gives:
$$
\begin{align*}
T \text{ is surjective} &\iff \operatorname{range} T = W \\
&\iff (\operatorname{range} T)^\perp = \{0_W\} \\
&\iff \operatorname{null} T^* = \{0_W\} \\
&\iff T^* \text{ is injective}.
\end{align*}
$$
$$\textbf{Q.E.D.}$$