---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]], let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with $n := \dim V \ge 0$ and [[Proof of Uniqueness of Additive Identity and Inverses|additive identity]] $0_V \in V$, let $S, T \in \mathcal{L}(V)$ be [[Chapter 1 - Vector Space of Linear Maps|linear operators]] on $V$, and let $v_1, \dots, v_n$ be a [[Chapter 2 - Bases|basis]] of $V$ (empty if $n = 0$, with [[Chapter 3 - Dimension|dimension]] $n$). By [[Chapter 6 - Duality|duality]] and the [[Proof of Algebraic Properties of Dual Maps|algebraic properties of dual maps]], the dual operators satisfy $S', T' \in \mathcal{L}(V')$. Taking $V = \mathbb{F}^2$ as a [[Proof of Algebraic Properties of Fn|coordinate space]] over $\mathbb{F}$ with standard basis $(e_1, e_2)$, $S(x_1, x_2) := (2x_1, 3x_2)$, and $T(x_1, x_2) := (4x_1, 5x_2)$—where $ST = TS$, $\mathcal{M}(S)$ and $\mathcal{M}(T)$ commute, and $S'T' = T'S'$—supplies an explicit non-degenerate witness satisfying all three conditions simultaneously.

---
### Boundary Case ($\dim V = 0$)
If $n = \dim V = 0$, then $V = \{0_V\}$ by [[Proof of Uniqueness of Basis Classification|basis classification]] and $\dim V' = \dim V = 0$ by the [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|dichotomy of linear functionals and dimension of the dual space]], so $V' = \{0_{V'}\}$. Because $0_{\mathcal{L}(\{0_V\})}$ is the sole operator on $\{0_V\}$ and $0_{\mathcal{L}(V')}$ is the sole operator on $V'$, $ST = TS$ and $S'T' = T'S'$ hold unconditionally; likewise, the unique empty $0$-by-$0$ [[Chapter 3 - Upper-Triangular Matrices|matrix]] representing both $S$ and $T$ commutes with itself unconditionally. Hence (a), (b), and (c) all hold simultaneously.

Assume henceforth that $n \ge 1$.

---
### Equivalence (a) $\iff$ (b)
Let $\mathcal{M} : \mathcal{L}(V) \to \mathbb{F}^{n, n}$ denote the [[Chapter 3 - Matrices|matrix representation]] map $U \mapsto \mathcal{M}\big(U, (v_1, \dots, v_n)\big)$ with respect to the basis $v_1, \dots, v_n$ (see also [[Chapter 3 - Upper-Triangular Matrices|upper-triangular matrices]]). By the [[Proof of Matrix-Representation Isomorphism|matrix-representation isomorphism]], $\mathcal{M}$ is an isomorphism—and hence [[Chapter 4 - Invertibility and Isomorphisms|injective]]. By the [[Proof of Matrix of a Product of Linear Maps|matrix of a product of linear maps]], $\mathcal{M}(ST) = \mathcal{M}(S)\mathcal{M}(T)$ and $\mathcal{M}(TS) = \mathcal{M}(T)\mathcal{M}(S)$. Combining injectivity of $\mathcal{M}$ with this multiplicativity yields:
$$
\begin{align}
S \text{ and } T \text{ commute} &\iff ST = TS \nonumber \\[2mm]
&\iff \mathcal{M}(ST) = \mathcal{M}(TS) \nonumber \\[2mm]
&\iff \mathcal{M}(S)\mathcal{M}(T) = \mathcal{M}(T)\mathcal{M}(S) \nonumber \\[2mm]
&\iff \mathcal{M}\big(S, (v_1, \dots, v_n)\big) \text{ and } \mathcal{M}\big(T, (v_1, \dots, v_n)\big) \text{ commute}. \tag{1}
\end{align}
$$
Step 1 establishes (a) $\iff$ (b).

---
### Equivalence (a) $\iff$ (c)
Define $\Psi : \mathcal{L}(V) \to \mathcal{L}(V')$ by $\Psi(U) := U'$. Because $V$ is finite-dimensional, the [[Proof of Dual-Map Isomorphism and Invertibility Correspondence|dual-map isomorphism and invertibility correspondence]] certifies that $\Psi$ is an isomorphism—and hence [[Chapter 4 - Invertibility and Isomorphisms|injective]]. By the [[Proof of Algebraic Properties of Dual Maps|algebraic properties of dual maps]], $(ST)' = T'S'$ and $(TS)' = S'T'$. Combining injectivity of $\Psi$ with order-reversal of dual composition yields:
$$
\begin{align}
S \text{ and } T \text{ commute} &\iff ST = TS \nonumber \\[2mm]
&\iff (ST)' = (TS)' \nonumber \\[2mm]
&\iff T'S' = S'T' \nonumber \\[2mm]
&\iff S'T' = T'S' \nonumber \\[2mm]
&\iff S' \text{ and } T' \text{ commute}. \tag{2}
\end{align}
$$
Step 2 establishes (a) $\iff$ (c). Since (a) $\iff$ (b) and (a) $\iff$ (c), all three conditions are equivalent.
$$\textbf{Q.E.D.}$$
