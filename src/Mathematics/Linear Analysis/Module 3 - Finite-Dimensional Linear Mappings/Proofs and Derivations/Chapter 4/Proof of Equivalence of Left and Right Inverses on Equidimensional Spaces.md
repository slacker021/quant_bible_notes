---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be finite-dimensional vector spaces over $\mathbb{F}$ with unique additive identities $0_V \in V$ and $0_W \in W$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) satisfying $\dim V = \dim W$, and let $S \in \mathcal{L}(V, W)$ and $T \in \mathcal{L}(W, V)$ be linear maps ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = W = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $S(x_1, x_2) := (x_1 + x_2, x_2)$ and $T(x_1, x_2) := (x_1 - x_2, x_2)$—where $ST = I_{\mathbb{F}^2} = TS$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($\dim V = \dim W = 0$)
Assume that $\dim V = \dim W = 0$. By [[Proof of Uniqueness of Basis Classification]], $V = \{0_V\}$ and $W = \{0_W\}$. By Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]], $(ST)(0_W) = 0_W = I_W(0_W)$ and $(TS)(0_V) = 0_V = I_V(0_V)$, so $ST = I_W$ and $TS = I_V$ both hold unconditionally. Thus $ST = I_W$ if and only if $TS = I_V$.

---
### Forward Direction ($ST = I_W \implies TS = I_V$)
Assume that $ST = I_W$. Let $w \in \operatorname{null} T$ be arbitrary, so $Tw = 0_V$ ([[Chapter 2 - Null Spaces and Ranges]]). Applying $S$ and Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] yields:
$$
\begin{gather}
w = I_W w = (ST)w = S(Tw) = S(0_V) = 0_W \tag{1}
\end{gather}
$$
Step 1 forces $\operatorname{null} T = \{0_W\}$, so $T \in \mathcal{L}(W, V)$ is injective by [[Proof of Null-Space Criterion for Injectivity]]. Because $W$ and $V$ are finite-dimensional with $\dim W = \dim V$, [[Proof of Equivalence of Invertibility Injectivity and Surjectivity on Equidimensional Spaces]] implies that $T$ is invertible, with unique inverse $T^{-1} \in \mathcal{L}(V, W)$ ([[Proof of Uniqueness and Algebraic Laws of Operator Inverses]]).

Composing $ST = I_W$ on the right with $T^{-1}$ and using Propositions 2 and 3 of [[Proof of Algebraic Properties of Products of Linear Maps]] gives:
$$
\begin{gather}
S = S I_V = S(T T^{-1}) = (ST) T^{-1} = I_W T^{-1} = T^{-1} \tag{2}
\end{gather}
$$
By step 2 and the defining property of $T^{-1}$ ([[Chapter 4 - Invertibility and Isomorphisms]]), $TS = T T^{-1} = I_V$.

---
### Converse Direction ($TS = I_V \implies ST = I_W$)
Assume conversely that $TS = I_V$. The pair $(T, S)$ satisfies the identical hypotheses as $(S, T)$ with the roles of $V$ and $W$ interchanged ($V$ and $W$ are finite-dimensional with $\dim W = \dim V$, $T \in \mathcal{L}(W, V)$, $S \in \mathcal{L}(V, W)$, and $TS = I_V$). Applying the Forward Direction with $T$ in place of $S$ and $S$ in place of $T$ directly yields $ST = I_W$.
$$\textbf{Q.E.D.}$$