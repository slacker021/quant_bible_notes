---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], and let $V$ and $W$ be [[Chapter 3 - Dimension|finite-dimensional]] vector spaces over $\mathbb{F}$. Let $V' := \mathcal{L}(V, \mathbb{F})$ and $W' := \mathcal{L}(W, \mathbb{F})$ denote the [[Chapter 6 - Duality|dual spaces]] of $V$ and $W$, respectively. By definition, the tensor product $V \otimes W$ is the vector space $\mathcal{B}(V', W')$ of bilinear functionals on $V' \times W'$.

Taking $V = \mathbb{F}^2$ and $W = \mathbb{F}^3$ supplies an explicit **Non-Vacuity Witness**: $\dim (\mathbb{F}^2)' = 2$, $\dim (\mathbb{F}^3)' = 3$, and $\dim(\mathbb{F}^2 \otimes \mathbb{F}^3) = \dim \mathcal{B}\bigl((\mathbb{F}^2)', (\mathbb{F}^3)'\bigr) = 2 \cdot 3 = 6$.

Because $V$ and $W$ are finite-dimensional vector spaces over $\mathbb{F}$, their [[Chapter 6 - Duality|dual spaces]] $V'$ and $W'$ are also finite-dimensional vector spaces over $\mathbb{F}$ satisfying
$$
\dim V' = \dim V \qquad \text{and} \qquad \dim W' = \dim W.
$$
Because $V'$ and $W'$ are finite-dimensional vector spaces over $\mathbb{F}$, the hypotheses for the [[Proof of Dimension of the Vector Space of Bilinear Functionals|dimension of the vector space of bilinear functionals]] are satisfied for the pair $(V', W')$, which yields
$$
\dim(V \otimes W) = \dim \mathcal{B}(V', W') = (\dim V')(\dim W') = (\dim V)(\dim W).
$$
$$
\textbf{Q.E.D.}
$$
