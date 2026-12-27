---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be finite-dimensional vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$ satisfying $\dim V > \dim W$, and let $T \in \mathcal{L}(V, W)$ be an arbitrary [[Chapter 1 - Vector Space of Linear Maps|linear map]]. Taking $V = \mathbb{F}^3$ and $W = \mathbb{F}^2$ over $\mathbb{F}$ (by [[Proof of Algebraic Properties of Fn|the algebraic properties]] of $\mathbb{F}^n$), whose [[Chapter 2 - Bases|standard bases]] give $\dim \mathbb{F}^3 = 3 > 2 = \dim \mathbb{F}^2$, together with $T(x_1, x_2, x_3) := (x_1, x_2)$ (additive and homogeneous coordinatewise, hence $T \in \mathcal{L}(\mathbb{F}^3, \mathbb{F}^2)$)—for which $T(0_{\mathbb{F}}, 0_{\mathbb{F}}, 1_{\mathbb{F}}) = (0_{\mathbb{F}}, 0_{\mathbb{F}}) = T(0_{\mathbb{F}}, 0_{\mathbb{F}}, 0_{\mathbb{F}})$ with $1_{\mathbb{F}} \neq 0_{\mathbb{F}}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($\dim W = 0$, hence $\dim V \ge 1$)
Suppose first that $\dim W = 0$, so $W$ has a basis of length $0$—necessarily the empty list $()$—and hence $W = \operatorname{span}(()) = \{0_W\}$ by [[Proof that Span is the Smallest Containing Subspace|the span of the empty list]], while $\dim V > 0$ implies $V \neq \{0_V\}$ because $\{0_V\}$ has unique basis $()$ of length $0$ by the [[Proof of Uniqueness of Basis Classification|uniqueness of basis classification]]. For every $v \in V$, $Tv \in W = \{0_W\}$ forces $Tv = 0_W$, whence $\operatorname{null} T = V \neq \{0_V\}$. By the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]], $T$ is [[Chapter 2 - Null Spaces and Ranges|not injective]].

---
### General Case ($\dim V > \dim W \ge 1$)
Because $V$ is finite-dimensional and $T \in \mathcal{L}(V, W)$, the [[Proof of the Fundamental Theorem of Linear Maps|Fundamental Theorem of Linear Maps]] guarantees that $\operatorname{range} T$ is finite-dimensional and satisfies:
$$
\begin{gather}
\dim V = \dim \operatorname{null} T + \dim \operatorname{range} T \tag{1}
\end{gather}
$$
Since $\operatorname{range} T$ is a [[Proof that the Range Is a Subspace|subspace]] of the finite-dimensional vector space $W$, applying [[Proof of Monotonicity of Subspace Dimension|monotonicity of subspace dimension]] to $\operatorname{range} T \subseteq W$ yields $\dim \operatorname{range} T \le \dim W$, or equivalently $-\dim \operatorname{range} T \ge -\dim W$. Rearranging step 1 and combining with the hypothesis $\dim V > \dim W$ produces:
$$
\begin{gather}
\dim \operatorname{null} T = \dim V - \dim \operatorname{range} T \ge \dim V - \dim W > 0 \tag{2}
\end{gather}
$$
Step 2 establishes $\dim \operatorname{null} T > 0$. By the [[Proof of Uniqueness of Basis Classification|uniqueness of basis classification]], the zero subspace $\{0_V\}$ has unique basis $()$ of length $0$, so $\dim \{0_V\} = 0$ and therefore $\operatorname{null} T \neq \{0_V\}$. Applying the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]] forces the conclusion that $T$ is [[Chapter 2 - Null Spaces and Ranges|not injective]].
$$\textbf{Q.E.D.}$$