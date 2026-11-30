---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be finite-dimensional vector spaces over $\mathbb{F}$ with unique additive identities $0_V \in V$ and $0_W \in W$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) satisfying $\dim V > \dim W$, and let $T \in \mathcal{L}(V, W)$ be an arbitrary linear map ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = \mathbb{F}^3$ and $W = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $\dim \mathbb{F}^3 = 3 > 2 = \dim \mathbb{F}^2$ and $T(x_1, x_2, x_3) := (x_1, x_2)$—for which $T(0_{\mathbb{F}}, 0_{\mathbb{F}}, 1_{\mathbb{F}}) = (0_{\mathbb{F}}, 0_{\mathbb{F}}) = T(0_{\mathbb{F}}, 0_{\mathbb{F}}, 0_{\mathbb{F}})$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($\dim W = 0$, hence $\dim V \ge 1$)
Suppose first that $\dim W = 0$, so $W = \{0_W\}$ by [[Proof of Uniqueness of Basis Classification]], while $\dim V > 0$ implies $V \neq \{0_V\}$. For every $v \in V$, $Tv \in W = \{0_W\}$ forces $Tv = 0_W$, whence $\operatorname{null} T = V \neq \{0_V\}$. By [[Proof of Null-Space Criterion for Injectivity]], $T$ is not injective ([[Chapter 2 - Null Spaces and Ranges]]).

---
### General Case ($\dim V > \dim W \ge 0$)
Because $V$ is finite-dimensional and $T \in \mathcal{L}(V, W)$, [[Proof of the Fundamental Theorem of Linear Maps]] guarantees that $\operatorname{range} T$ is finite-dimensional and satisfies:
$$
\begin{gather}
\dim V = \dim \operatorname{null} T + \dim \operatorname{range} T \tag{1}
\end{gather}
$$
By [[Proof that the Range Is a Subspace]], $\operatorname{range} T$ is a subspace of the finite-dimensional vector space $W$. Applying [[Proof of Monotonicity of Subspace Dimension]] to $\operatorname{range} T \subseteq W$ yields $\dim \operatorname{range} T \le \dim W$, or equivalently $-\dim \operatorname{range} T \ge -\dim W$. Rearranging step 1 and combining with the hypothesis $\dim V > \dim W$ produces:
$$
\begin{gather}
\dim \operatorname{null} T = \dim V - \dim \operatorname{range} T \ge \dim V - \dim W > 0 \tag{2}
\end{gather}
$$
Step 2 establishes $\dim \operatorname{null} T > 0$. By [[Proof of Uniqueness of Basis Classification]], the zero subspace $\{0_V\}$ has dimension $\dim \{0_V\} = 0$, so $\operatorname{null} T \neq \{0_V\}$. Applying [[Proof of Null-Space Criterion for Injectivity]] forces the conclusion that $T$ is not injective ([[Chapter 2 - Null Spaces and Ranges]]).
$$\textbf{Q.E.D.}$$