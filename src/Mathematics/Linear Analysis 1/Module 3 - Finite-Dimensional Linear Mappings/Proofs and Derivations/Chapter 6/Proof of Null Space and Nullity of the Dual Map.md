---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be vector spaces over $\mathbb{F}$ (arbitrary in Proposition 1, finite-dimensional in Proposition 2) with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$, and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]] with [[Chapter 6 - Duality|dual map]] $T' \in \mathcal{L}(W', V')$ (by [[Proof of Algebraic Properties of Dual Maps|algebraic properties of dual maps]]). Taking [[Proof of Algebraic Properties of Fn|the vector spaces]] $V = \mathbb{F}^2$ and $W = \mathbb{F}^3$ over $\mathbb{F}$ with $T(x_1, x_2) := (x_1, x_2, 0_{\mathbb{F}})$—where $\operatorname{range} T = \{(x_1, x_2, 0_{\mathbb{F}}) : x_1, x_2 \in \mathbb{F}\}$, $\operatorname{null} T' = \operatorname{span}(\varphi_3) = (\operatorname{range} T)^0$ (with $\varphi_3 \in (\mathbb{F}^3)'$ defined by $\varphi_3(x_1, x_2, x_3) := x_3$), and $\dim \operatorname{null} T' = 1 = 0 + 3 - 2 = \dim \operatorname{null} T + \dim W - \dim V$—supplies an explicit non-degenerate witness satisfying the hypotheses of both propositions simultaneously.

---
# Proposition 1

### Boundary Cases ($V = \{0_V\}$, $W = \{0_W\}$, or $T = 0_{\mathcal{L}(V, W)}$)
If $V = \{0_V\}$, $W = \{0_W\}$, or $T = 0_{\mathcal{L}(V, W)}$, then $\operatorname{range} T = \{0_W\}$ by [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] (as $0_V \in V$ gives $T(0_V) = 0_W$ and $Tv = 0_W$ for every $v \in V$). Because every $\varphi \in W'$ satisfies $\varphi(0_W) = 0_{\mathbb{F}}$ by the same result, $(T'(\varphi))(v) = \varphi(Tv) = 0_{\mathbb{F}} = 0_{V'}(v)$ for all $v \in V$, giving $T' = 0_{\mathcal{L}(W', V')}$ by [[Chapter 4 - Functions and Cardinality|function equality]], and $\{0_W\}^0 = W'$. Hence $(\operatorname{range} T)^0 = \{0_W\}^0 = W' = \operatorname{null} 0_{\mathcal{L}(W', V')} = \operatorname{null} T'$.

### General Case (Arbitrary $V$ and $W$)
Notice that no finite-dimensionality hypothesis on $V$ or $W$ is required.

1. **Inclusion $\operatorname{null} T' \subseteq (\operatorname{range} T)^0$:** Suppose $\varphi \in \operatorname{null} T'$, so $T'(\varphi) = \varphi \circ T = 0_{V'}$ by the definition of [[Chapter 2 - Null Spaces and Ranges|the null space]]. Let $w \in \operatorname{range} T$ be arbitrary, so $w = Tv$ for some $v \in V$. Then:
$$
\begin{gather}
\varphi(w) = \varphi(Tv) = (\varphi \circ T)(v) = 0_{V'}(v) = 0_{\mathbb{F}} \tag{1}
\end{gather}
$$
   Because step 1 holds for every $w \in \operatorname{range} T$, $\varphi \in (\operatorname{range} T)^0$ by the definition of [[Chapter 6 - Duality|the annihilator]]. Hence $\operatorname{null} T' \subseteq (\operatorname{range} T)^0$.
2. **Inclusion $(\operatorname{range} T)^0 \subseteq \operatorname{null} T'$:** Conversely, suppose $\varphi \in (\operatorname{range} T)^0$. For every $v \in V$, $Tv \in \operatorname{range} T$, so:
$$
\begin{gather}
(T'(\varphi))(v) = (\varphi \circ T)(v) = \varphi(Tv) = 0_{\mathbb{F}} = 0_{V'}(v) \tag{2}
\end{gather}
$$
   By [[Chapter 4 - Functions and Cardinality|function equality]], step 2 forces $T'(\varphi) = 0_{V'}$, placing $\varphi \in \operatorname{null} T'$. Hence $(\operatorname{range} T)^0 \subseteq \operatorname{null} T'$.

Combining both inclusions establishes $\operatorname{null} T' = (\operatorname{range} T)^0$.

---
# Proposition 2

### Boundary Cases ($\dim V = 0$ or $\dim W = 0$)
If $\dim V = 0$, then $V = \{0_V\}$, $\operatorname{null} T = \{0_V\}$ has dimension $0$, and Proposition 1 gives $\operatorname{null} T' = (\operatorname{range} T)^0 = \{0_W\}^0 = W'$, so [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|the dimension of the dual space]] yields $\dim \operatorname{null} T' = \dim W' = \dim W = 0 + \dim W - 0 = \dim \operatorname{null} T + \dim W - \dim V$. If $\dim W = 0$, then $W = \{0_W\}$, $\operatorname{null} T = V$, and $W' = \{0_{W'}\}$, so $\operatorname{null} T' = \{0_{W'}\}$ and $\dim \operatorname{null} T' = 0 = \dim V + 0 - \dim V = \dim \operatorname{null} T + \dim W - \dim V$.

### General Case ($V, W$ Finite-Dimensional)
Because $\operatorname{range} T$ is a [[Proof that the Range Is a Subspace|subspace]] of the finite-dimensional space $W$ and $\operatorname{null} T' = (\operatorname{range} T)^0$ by Proposition 1, [[Proof of Dimension of the Annihilator|the dimension of the annihilator]] applied to $\operatorname{range} T \subseteq W$ gives:
$$
\begin{gather}
\dim \operatorname{null} T' = \dim(\operatorname{range} T)^0 = \dim W - \dim \operatorname{range} T \tag{3}
\end{gather}
$$
Because $V$ is finite-dimensional, [[Proof of the Fundamental Theorem of Linear Maps|the Fundamental Theorem of Linear Maps]] applied to $T \in \mathcal{L}(V, W)$ gives $\dim \operatorname{range} T = \dim V - \dim \operatorname{null} T$. Substituting this into step 3 yields:
$$
\begin{gather}
\dim \operatorname{null} T' = \dim W - (\dim V - \dim \operatorname{null} T) = \dim \operatorname{null} T + \dim W - \dim V \tag{4}
\end{gather}
$$
Step 4 completes the proof.
$$\textbf{Q.E.D.}$$