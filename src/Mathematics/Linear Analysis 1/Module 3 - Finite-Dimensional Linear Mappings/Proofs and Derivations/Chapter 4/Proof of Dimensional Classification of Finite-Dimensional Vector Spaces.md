---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ and $W$ be finite-dimensional vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$. Taking [[Proof of Algebraic Properties of Fn|the coordinate space]] $V = \mathbb{F}^2$ and [[Proof of Structure and Dimensionality of Polynomial Spaces|the polynomial space]] $W = \mathcal{P}_1(\mathbb{F})$ over $\mathbb{F}$—which both have dimension $2$ and are isomorphic via $T(c_0, c_1) := c_0 + c_1 x$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Forward Direction ($V$ and $W$ Isomorphic $\implies \dim V = \dim W$)
Assume that $V$ and $W$ are [[Chapter 4 - Invertibility and Isomorphisms|isomorphic]]. By definition, there exists an isomorphism (invertible linear map) $T \in \mathcal{L}(V, W)$ from $V$ onto $W$. By [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|the equivalence of invertibility and bijectivity for linear maps]], $T$ is both injective and surjective.

By [[Proof of Null-Space Criterion for Injectivity|the null-space criterion for injectivity]], $\operatorname{null} T = \{0_V\}$, so [[Proof of Uniqueness of Basis Classification|the uniqueness of basis classification]] yields $\dim \operatorname{null} T = 0$. By surjectivity, $\operatorname{range} T = W$, so $\dim \operatorname{range} T = \dim W$. Because $V$ is finite-dimensional, [[Proof of the Fundamental Theorem of Linear Maps|the Fundamental Theorem of Linear Maps]] gives:
$$
\begin{gather}
\dim V = \dim \operatorname{null} T + \dim \operatorname{range} T = 0 + \dim W = \dim W \tag{1}
\end{gather}
$$
Step 1 establishes $\dim V = \dim W$.

---
### Converse Direction ($\dim V = \dim W \implies V$ and $W$ Isomorphic)
Conversely, assume that $\dim V = \dim W$.

- **Boundary Case ($\dim V = \dim W = 0$):** Because $\dim V = \dim W = 0$, the empty list $()$ is a basis of both $V$ and $W$, so [[Proof that Span is the Smallest Containing Subspace|the span of the empty list]] yields $V = \operatorname{span}(()) = \{0_V\}$ and $W = \operatorname{span}(()) = \{0_W\}$. Define $T : V \to W$ by $T(0_V) := 0_W$ and $S : W \to V$ by $S(0_W) := 0_V$. Both $T \in \mathcal{L}(V, W)$ and $S \in \mathcal{L}(W, V)$ are linear by [[Proof of the Linear Map Lemma|the Linear Map Lemma]] in the case $n = 0$; since $0_V$ and $0_W$ are the sole elements of $V$ and $W$, $(ST)(0_V) = 0_V = I_V(0_V)$ and $(TS)(0_W) = 0_W = I_W(0_W)$ force $ST = I_V$ and $TS = I_W$. Thus $T$ is an isomorphism from $V$ onto $W$, so $V$ and $W$ are isomorphic.
- **General Case ($n := \dim V = \dim W \ge 1$):** Because $V$ and $W$ are finite-dimensional of dimension $n \ge 1$, [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|the existence of a basis in finite-dimensional vector spaces]] and [[Proof of Invariance of Basis Length|the invariance of basis length]] furnish a basis $v_1, \dots, v_n$ of $V$ and a basis $w_1, \dots, w_n$ of $W$. By [[Proof of the Linear Map Lemma|the Linear Map Lemma]], define $T \in \mathcal{L}(V, W)$ uniquely by $T v_k := w_k$ for every $k \in \{1, \dots, n\}$, and define $S \in \mathcal{L}(W, V)$ uniquely by $S w_k := v_k$ for every $k \in \{1, \dots, n\}$.

  By [[Proof of Algebraic Properties of Products of Linear Maps|the algebraic properties of products of linear maps]], $ST \in \mathcal{L}(V)$ and $TS \in \mathcal{L}(W)$. Evaluating on the bases gives:
$$
\begin{gather}
(ST)v_k = S(Tv_k) = S w_k = v_k = I_V v_k, \qquad (TS)w_k = T(Sw_k) = T v_k = w_k = I_W w_k \tag{2}
\end{gather}
$$
  for every $k \in \{1, \dots, n\}$. By the uniqueness clause of [[Proof of the Linear Map Lemma|the Linear Map Lemma]], step 2 forces $ST = I_V$ and $TS = I_W$. Therefore $T$ is an [[Chapter 4 - Invertibility and Isomorphisms|isomorphism]] from $V$ onto $W$, proving that $V$ and $W$ are isomorphic.
$$\textbf{Q.E.D.}$$