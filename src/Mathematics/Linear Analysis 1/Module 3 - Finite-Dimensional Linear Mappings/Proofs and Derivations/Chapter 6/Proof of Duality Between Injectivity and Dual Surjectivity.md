---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be finite-dimensional vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$, and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]] with [[Chapter 6 - Duality|dual map]] $T' \in \mathcal{L}(W', V')$, which is [[Proof of Algebraic Properties of Dual Maps|itself a linear map]]. Taking $V = \mathbb{F}^2$ and $W = \mathbb{F}^3$ as [[Proof of Algebraic Properties of Fn|vector spaces]] over $\mathbb{F}$ with $T(x_1, x_2) := (x_1, x_2, 0_{\mathbb{F}})$ and standard coordinate dual bases $\psi_1, \psi_2 \in (\mathbb{F}^2)'$ ($\psi_j(x_1, x_2) := x_j$) and $\varphi_1, \varphi_2, \varphi_3 \in (\mathbb{F}^3)'$ ($\varphi_k(y_1, y_2, y_3) := y_k$)—where $T$ is injective ($\operatorname{null} T = \{0_{\mathbb{F}^2}\}$) and $T'(c_1\varphi_1 + c_2\varphi_2 + c_3\varphi_3) = c_1\psi_1 + c_2\psi_2$ for all $c_1, c_2, c_3 \in \mathbb{F}$, making $T'$ surjective onto $(\mathbb{F}^2)'$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($\dim V = 0$ and $\dim W = 0$ with $\dim V \ge 1$)
1. **Zero Domain ($\dim V = 0$):** By the [[Proof of Uniqueness of Basis Classification|uniqueness of basis classification]], $V = \{0_V\}$, so $\operatorname{null} T = \{0_V\}$ and $T$ is [[Proof of Null-Space Criterion for Injectivity|injective]]. Simultaneously, the [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|dimension of the dual space]] gives $\dim V' = 0$, so $V' = \{0_{V'}\}$ and $\operatorname{range} T' = \{0_{V'}\} = V'$, making $T'$ surjective.
2. **Zero Codomain with Positive-Dimensional Domain ($\dim W = 0$ and $\dim V \ge 1$):** Here $W = \{0_W\}$, so $\operatorname{null} T = V \neq \{0_V\}$ and $T$ is not injective; simultaneously, $W' = \{0_{W'}\}$, so $\operatorname{range} T' = \{0_{V'}\} \neq V'$ (since $\dim V' = \dim V \ge 1$) and $T'$ is not surjective.

---
### Equivalence Chain via Annihilator and Dual Range
Because $\operatorname{null} T$ is a [[Proof that the Null Space Is a Subspace|subspace]] of the finite-dimensional vector space $V$, applying the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]], the [[Proof of Boundary Characterizations of the Annihilator|boundary characterization of the annihilator]], the [[Proof of Range and Rank of the Dual Map|range of the dual map]], and the [[Chapter 2 - Null Spaces and Ranges|definition of surjectivity]] yields:
$$
\begin{align}
T \text{ is injective} &\iff \operatorname{null} T = \{0_V\} \tag{1} \\[2mm]
&\iff (\operatorname{null} T)^0 = V' \tag{2} \\[2mm]
&\iff \operatorname{range} T' = V' \tag{3} \\[2mm]
&\iff T' \text{ is surjective} \tag{4}
\end{align}
$$
Here step 1 holds by the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]], step 2 holds by the [[Proof of Boundary Characterizations of the Annihilator|boundary characterization of the annihilator]] (using finite-dimensionality of $V$), step 3 holds because $\operatorname{range} T' = (\operatorname{null} T)^0$ by the [[Proof of Range and Rank of the Dual Map|range characterization of the dual map]], and step 4 holds by definition of surjectivity of $T' \in \mathcal{L}(W', V')$. Thus $T$ is injective if and only if $T'$ is surjective.
$$\textbf{Q.E.D.}$$