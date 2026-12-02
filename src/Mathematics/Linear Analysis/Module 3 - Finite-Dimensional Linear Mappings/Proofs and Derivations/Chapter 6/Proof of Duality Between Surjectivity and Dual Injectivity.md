---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be finite-dimensional vector spaces over $\mathbb{F}$ with unique additive identities $0_V \in V$ and $0_W \in W$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $T \in \mathcal{L}(V, W)$ be a linear map ([[Chapter 1 - Vector Space of Linear Maps]]) with dual map $T' \in \mathcal{L}(W', V')$ ([[Chapter 6 - Duality]], Proposition 1 of [[Proof of Algebraic Properties of Dual Maps]]). Taking $V = \mathbb{F}^3$ and $W = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2, x_3) := (x_1, x_2)$—where $T$ is surjective onto $\mathbb{F}^2$ and $T'(\varphi)$ maps $(x_1, x_2, x_3)$ to $\varphi(x_1, x_2)$, giving $\operatorname{null} T' = \{0_{(\mathbb{F}^2)'}\}$ so $T'$ is injective—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($\dim W = 0$ and $\dim V = 0$ with $\dim W \ge 1$)
1. **Zero Codomain ($\dim W = 0$):** By [[Proof of Uniqueness of Basis Classification]], $W = \{0_W\}$, so $\operatorname{range} T = \{0_W\} = W$ and $T$ is surjective. Simultaneously, Proposition 2 of [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space]] gives $\dim W' = 0$, so $W' = \{0_{W'}\}$, forcing $\operatorname{null} T' = \{0_{W'}\}$ and making $T'$ injective ([[Proof of Null-Space Criterion for Injectivity]]).
2. **Zero Domain with Positive-Dimensional Codomain ($\dim V = 0$ and $\dim W \ge 1$):** Here $V = \{0_V\}$, so $\operatorname{range} T = \{0_W\} \neq W$ and $T$ is not surjective; simultaneously, $\dim V' = 0$ while $\dim W' = \dim W \ge 1$, so $T' = 0_{\mathcal{L}(W', V')}$ has $\operatorname{null} T' = W' \neq \{0_{W'}\}$ and is not injective.

---
### Equivalence Chain via Annihilator and Dual Null Space
Because $\operatorname{range} T$ is a subspace of the finite-dimensional vector space $W$ ([[Proof that the Range Is a Subspace]]), applying the definition of surjectivity ([[Chapter 2 - Null Spaces and Ranges]]), [[Proof of Boundary Characterizations of the Annihilator]](a), Proposition 1 of [[Proof of Null Space and Nullity of the Dual Map]], and [[Proof of Null-Space Criterion for Injectivity]] for $T' \in \mathcal{L}(W', V')$ yields:
$$
\begin{align}
T \text{ is surjective} &\iff \operatorname{range} T = W \tag{1} \\[2mm]
&\iff (\operatorname{range} T)^0 = \{0_{W'}\} \tag{2} \\[2mm]
&\iff \operatorname{null} T' = \{0_{W'}\} \tag{3} \\[2mm]
&\iff T' \text{ is injective} \tag{4}
\end{align}
$$
Here step 2 holds by [[Proof of Boundary Characterizations of the Annihilator]](a) (which uses finite-dimensionality of $W$), step 3 holds because $\operatorname{null} T' = (\operatorname{range} T)^0$ by Proposition 1 of [[Proof of Null Space and Nullity of the Dual Map]], and step 4 holds by [[Proof of Null-Space Criterion for Injectivity]]. Thus $T$ is surjective if and only if $T'$ is injective.
$$\textbf{Q.E.D.}$$