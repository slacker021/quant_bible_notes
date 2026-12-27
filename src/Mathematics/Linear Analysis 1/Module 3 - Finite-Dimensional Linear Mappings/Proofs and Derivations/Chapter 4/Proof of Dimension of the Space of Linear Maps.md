---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ and $W$ be finite-dimensional vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$. By the [[Proof of Vector Space Structure of the Space of Linear Maps|vector space structure of the space of linear maps]], $\mathcal{L}(V, W)$ is a vector space over $\mathbb{F}$ with additive identity $0_{\mathcal{L}(V, W)}$ (in particular, $0_{\mathcal{L}(V, W)} \in \mathcal{L}(V, W)$). Taking $V = \mathbb{F}^2$ and $W = \mathbb{F}^3$ over $\mathbb{F}$—each a vector space by the [[Proof of Algebraic Properties of Fn|algebraic properties]] of $\mathbb{F}^n$, where $\dim V = 2$, $\dim W = 3$, and $\mathcal{L}(\mathbb{F}^2, \mathbb{F}^3)$ is isomorphic to $\mathbb{F}^{3, 2}$ of dimension $6 = (\dim V)(\dim W)$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($\dim V = 0$ or $\dim W = 0$)
1. **Zero Domain ($\dim V = 0$):** Because $\dim V = 0$, $V$ has a basis of length $0$—the empty list $()$—so $V = \operatorname{span}(()) = \{0_V\}$ by the [[Proof that Span is the Smallest Containing Subspace|span of the empty list]]. For every $T \in \mathcal{L}(V, W)$, [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] forces $T(0_V) = 0_W = 0_{\mathcal{L}(V, W)}(0_V)$, so [[Chapter 4 - Functions and Cardinality|function equality]] gives $T = 0_{\mathcal{L}(V, W)}$. Thus $\mathcal{L}(V, W) = \{0_{\mathcal{L}(V, W)}\}$.
2. **Zero Codomain ($\dim W = 0$):** Likewise, $\dim W = 0$ implies $W = \operatorname{span}(()) = \{0_W\}$. For every $T \in \mathcal{L}(V, W)$ and every $v \in V$, $Tv \in \{0_W\}$ forces $Tv = 0_W = 0_{\mathcal{L}(V, W)} v$, so function equality gives $T = 0_{\mathcal{L}(V, W)}$. Thus $\mathcal{L}(V, W) = \{0_{\mathcal{L}(V, W)}\}$.

In either boundary case, $\mathcal{L}(V, W) = \{0_{\mathcal{L}(V, W)}\}$, which by the [[Proof of Uniqueness of Basis Classification|uniqueness of basis classification]] is finite-dimensional with $\dim \mathcal{L}(V, W) = 0 = (\dim V)(\dim W)$.

---
### General Case ($\dim V \ge 1$ and $\dim W \ge 1$)
Assume henceforth that $n := \dim V \ge 1$ and $m := \dim W \ge 1$. By the [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis in finite-dimensional vector spaces]] and the [[Proof of Invariance of Basis Length|invariance of basis length]], select a basis $v_1, \dots, v_n$ of $V$ and a basis $w_1, \dots, w_m$ of $W$. By the [[Proof of Matrix-Representation Isomorphism|matrix-representation isomorphism]], the matrix assignment $\mathcal{M} : \mathcal{L}(V, W) \to \mathbb{F}^{m, n}$ with respect to these bases is an isomorphism.

By the [[Proof of Vector Space Structure and Dimension of Matrix Spaces|vector space structure and dimension of matrix spaces]], $\mathbb{F}^{m, n}$ is a finite-dimensional vector space over $\mathbb{F}$ of dimension $\dim \mathbb{F}^{m, n} = mn$, with a basis consisting of the $mn$ standard matrix units $E_{j, k}$ ($1 \le j \le m$, $1 \le k \le n$). Because $\mathcal{M}$ is invertible, let $\mathcal{M}^{-1} \in \mathcal{L}(\mathbb{F}^{m, n}, \mathcal{L}(V, W))$ be its [[Proof of Uniqueness and Algebraic Laws of Operator Inverses|unique inverse]], which is itself invertible by involution and therefore both injective and surjective by the [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|equivalence of invertibility and bijectivity for linear maps]]. By [[Proof of Image Preservation of Linear Independence and Spanning Lists|image preservation of linear independence and spanning lists]] applied to $\mathcal{M}^{-1}$ and the basis $(E_{j, k})$ of $\mathbb{F}^{m, n}$, the list of $mn$ maps $\mathcal{M}^{-1}(E_{j, k})$ ($1 \le j \le m$, $1 \le k \le n$) is linearly independent in $\mathcal{L}(V, W)$ and spans $\operatorname{range} \mathcal{M}^{-1} = \mathcal{L}(V, W)$.

Consequently, $\mathcal{L}(V, W)$ admits a finite basis of length $mn$, proving that $\mathcal{L}(V, W)$ is finite-dimensional. Now [[Proof of Dimensional Classification of Finite-Dimensional Vector Spaces|dimensional classification of finite-dimensional vector spaces]] (or the [[Proof of Invariance of Basis Length|invariance of basis length]]) yields:
$$
\begin{gather}
\dim \mathcal{L}(V, W) = \dim \mathbb{F}^{m, n} = mn = (\dim V)(\dim W) \tag{1}
\end{gather}
$$
Step 1 completes the proof.
$$\textbf{Q.E.D.}$$