---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be finite-dimensional vector spaces over $\mathbb{F}$ with unique additive identities $0_V \in V$ and $0_W \in W$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) satisfying $\dim V < \dim W$, and let $T \in \mathcal{L}(V, W)$ be an arbitrary linear map ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = \mathbb{F}^2$ and $W = \mathbb{F}^3$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $\dim \mathbb{F}^2 = 2 < 3 = \dim \mathbb{F}^3$ and $T(x_1, x_2) := (x_1, x_2, 0_{\mathbb{F}})$—for which $(0_{\mathbb{F}}, 0_{\mathbb{F}}, 1_{\mathbb{F}}) \notin \operatorname{range} T$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($\dim V = 0$, hence $\dim W \ge 1$)
Suppose first that $\dim V = 0$, so $V = \{0_V\}$ by [[Proof of Uniqueness of Basis Classification]], while $\dim W > 0$ implies $W \neq \{0_W\}$. By Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]], $\operatorname{range} T = \{T(0_V)\} = \{0_W\} \neq W$. Hence $T$ is not surjective ([[Chapter 2 - Null Spaces and Ranges]]).

---
### General Case ($0 \le \dim V < \dim W$)
Because $V$ is finite-dimensional and $T \in \mathcal{L}(V, W)$, [[Proof of the Fundamental Theorem of Linear Maps]] guarantees that $\operatorname{range} T$ is finite-dimensional and satisfies $\dim V = \dim \operatorname{null} T + \dim \operatorname{range} T$. Because $\operatorname{null} T$ is finite-dimensional ([[Proof that the Null Space Is a Subspace]], [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]]), its dimension is a nonnegative integer ($\dim \operatorname{null} T \ge 0$). Rearranging the dimension identity and combining with the hypothesis $\dim V < \dim W$ yields:
$$
\begin{gather}
\dim \operatorname{range} T = \dim V - \dim \operatorname{null} T \le \dim V < \dim W \tag{1}
\end{gather}
$$
Suppose for contradiction that $T$ were surjective ([[Chapter 2 - Null Spaces and Ranges]]). Then $\operatorname{range} T = W$, which would force $\dim \operatorname{range} T = \dim W$, directly contradicting step 1. Therefore $\operatorname{range} T \neq W$, and $T$ is not surjective.
$$\textbf{Q.E.D.}$$