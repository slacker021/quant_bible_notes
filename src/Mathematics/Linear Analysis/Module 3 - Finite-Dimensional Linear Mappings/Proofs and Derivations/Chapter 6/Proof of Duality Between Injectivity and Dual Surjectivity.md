---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be finite-dimensional vector spaces over $\mathbb{F}$ with unique additive identities $0_V \in V$ and $0_W \in W$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $T \in \mathcal{L}(V, W)$ be a linear map ([[Chapter 1 - Vector Space of Linear Maps]]) with dual map $T' \in \mathcal{L}(W', V')$ ([[Chapter 6 - Duality]], Proposition 1 of [[Proof of Algebraic Properties of Dual Maps]]). Taking $V = \mathbb{F}^2$ and $W = \mathbb{F}^3$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2) := (x_1, x_2, 0_{\mathbb{F}})$—where $T$ is injective ($\operatorname{null} T = \{0_{\mathbb{F}^2}\}$) and $T'(c_1\varphi_1 + c_2\varphi_2 + c_3\varphi_3) = c_1\psi_1 + c_2\psi_2$ is surjective onto $(\mathbb{F}^2)'$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($\dim V = 0$ and $\dim W = 0$ with $\dim V \ge 1$)
1. **Zero Domain ($\dim V = 0$):** By [[Proof of Uniqueness of Basis Classification]], $V = \{0_V\}$, so $\operatorname{null} T = \{0_V\}$ and $T$ is injective ([[Proof of Null-Space Criterion for Injectivity]]). Simultaneously, Proposition 2 of [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space]] gives $\dim V' = 0$, so $V' = \{0_{V'}\}$ and $\operatorname{range} T' = \{0_{V'}\} = V'$, making $T'$ surjective.
2. **Zero Codomain with Positive-Dimensional Domain ($\dim W = 0$ and $\dim V \ge 1$):** Here $W = \{0_W\}$, so $\operatorname{null} T = V \neq \{0_V\}$ and $T$ is not injective; simultaneously, $W' = \{0_{W'}\}$, so $\operatorname{range} T' = \{0_{V'}\} \neq V'$ (since $\dim V' = \dim V \ge 1$) and $T'$ is not surjective.

---
### Equivalence Chain via Annihilator and Dual Range
Because $\operatorname{null} T$ is a subspace of the finite-dimensional vector space $V$ ([[Proof that the Null Space Is a Subspace]]), applying [[Proof of Null-Space Criterion for Injectivity]], [[Proof of Boundary Characterizations of the Annihilator]](b), Part (b) of [[Proof of Range and Rank of the Dual Map]], and the definition of surjectivity ([[Chapter 2 - Null Spaces and Ranges]]) yields:
$$
\begin{align}
T \text{ is injective} &\iff \operatorname{null} T = \{0_V\} \tag{1} \\[2mm]
&\iff (\operatorname{null} T)^0 = V' \tag{2} \\[2mm]
&\iff \operatorname{range} T' = V' \tag{3} \\[2mm]
&\iff T' \text{ is surjective} \tag{4}
\end{align}
$$
Here step 1 holds by [[Proof of Null-Space Criterion for Injectivity]], step 2 holds by [[Proof of Boundary Characterizations of the Annihilator]](b) (using finite-dimensionality of $V$), step 3 holds because $\operatorname{range} T' = (\operatorname{null} T)^0$ by [[Proof of Range and Rank of the Dual Map]], and step 4 holds by definition of surjectivity of $T' \in \mathcal{L}(W', V')$. Thus $T$ is injective if and only if $T'$ is surjective.
$$\textbf{Q.E.D.}$$