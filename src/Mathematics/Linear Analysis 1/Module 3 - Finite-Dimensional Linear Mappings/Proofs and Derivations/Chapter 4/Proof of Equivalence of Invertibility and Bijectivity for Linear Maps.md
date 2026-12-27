---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be arbitrary (not necessarily finite-dimensional) vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$, and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. Taking $V = W = \mathbb{F}^2$ over $\mathbb{F}$ (which satisfies the [[Proof of Algebraic Properties of Fn|algebraic properties]] of $\mathbb{F}^n$) with $T(x_1, x_2) := (x_1 + x_2, x_2)$—which is invertible with inverse $T^{-1}(x_1, x_2) = (x_1 - x_2, x_2)$ and is both injective and surjective—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($V = \{0_V\}$ or $W = \{0_W\}$)
1. **Both Spaces Zero ($V = \{0_V\}$ and $W = \{0_W\}$):** Here $T(0_V) = 0_W$ by [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]], and the zero map $S := 0_{\mathcal{L}(W, V)} \in \mathcal{L}(W, V)$ (given by $S(0_W) = 0_V$) satisfies $ST = I_V$ and $TS = I_W$; simultaneously, $\operatorname{null} T = \{0_V\}$ and $\operatorname{range} T = \{0_W\} = W$, so $T$ is [[Proof of Null-Space Criterion for Injectivity|injective]] and surjective.
2. **One Space Zero and the Other Nonzero:** If $V = \{0_V\}$ and $W \neq \{0_W\}$, then $\operatorname{range} T = \{0_W\} \neq W$, so $T$ is not surjective; likewise, for any $S \in \mathcal{L}(W, V)$, $T(S(w)) = 0_W$ for all $w \in W$, so $TS \neq I_W$ and $T$ is not invertible. If $V \neq \{0_V\}$ and $W = \{0_W\}$, then $\operatorname{null} T = V \neq \{0_V\}$, so $T$ is [[Proof of Null-Space Criterion for Injectivity|not injective]]; likewise, for any $S \in \mathcal{L}(W, V)$, $S(T(v)) = S(0_W) = 0_V$ for all $v \in V$, so $ST \neq I_V$ and $T$ is not invertible. Thus both conditions fail simultaneously.

---
### Forward Direction ($T$ Invertible $\implies T$ Injective and Surjective)
Assume that $T \in \mathcal{L}(V, W)$ is [[Chapter 4 - Invertibility and Isomorphisms|invertible]], and let $T^{-1} \in \mathcal{L}(W, V)$ be its [[Proof of Uniqueness and Algebraic Laws of Operator Inverses|unique inverse]], so that $T^{-1} T = I_V$ and $T T^{-1} = I_W$.

1. **Injectivity:** Let $u, v \in V$ satisfy $T u = T v$. Applying $T^{-1}$ to both sides yields:
$$
\begin{gather}
u = I_V u = (T^{-1} T)u = T^{-1}(T u) = T^{-1}(T v) = (T^{-1} T)v = I_V v = v \tag{1}
\end{gather}
$$
   Step 1 forces $u = v$, proving that $T$ is [[Chapter 2 - Null Spaces and Ranges|injective]].
2. **Surjectivity:** Let $w \in W$ be arbitrary, and set $v := T^{-1} w \in V$. Then:
$$
\begin{gather}
T v = T(T^{-1} w) = (T T^{-1})w = I_W w = w \tag{2}
\end{gather}
$$
   Step 2 places $w \in \operatorname{range} T$ for every $w \in W$, so $\operatorname{range} T = W$ and $T$ is [[Chapter 2 - Null Spaces and Ranges|surjective]].

---
### Converse Direction ($T$ Injective and Surjective $\implies T$ Invertible)
Conversely, assume that $T$ is both injective and surjective. Because $T$ is surjective, for every $w \in W$ there exists at least one $v \in V$ such that $Tv = w$; because $T$ is injective, if $v_1, v_2 \in V$ satisfy $Tv_1 = w = Tv_2$, then $v_1 = v_2$. Therefore, for each $w \in W$, there exists a unique vector $S(w) \in V$ satisfying:
$$
\begin{gather}
T(S(w)) = w \tag{3}
\end{gather}
$$
This defines a function $S : W \to V$. By step 3, $(T \circ S)(w) = T(S(w)) = w = I_W w$ for every $w \in W$, so [[Chapter 4 - Functions and Cardinality|function equality]] gives $T \circ S = I_W$.

To verify that $S \circ T = I_V$, let $v \in V$ be arbitrary. Using $T \circ S = I_W$ yields:
$$
\begin{gather}
T((S \circ T)(v)) = (T \circ S)(T v) = I_W(T v) = T v \tag{4}
\end{gather}
$$
Because $T$ is injective, step 4 forces $(S \circ T)(v) = v = I_V v$ for every $v \in V$, so [[Chapter 4 - Functions and Cardinality|function equality]] gives $S \circ T = I_V$.

It remains to verify that $S \in \mathcal{L}(W, V)$ is a [[Chapter 1 - Vector Space of Linear Maps|linear map]]:

1. **Additivity:** Let $w_1, w_2 \in W$ be arbitrary. By additivity of $T$ and step 3:
$$
\begin{gather}
T(S(w_1) + S(w_2)) = T(S(w_1)) + T(S(w_2)) = w_1 + w_2 \tag{5}
\end{gather}
$$
   By the uniqueness defining $S(w_1 + w_2)$ in step 3, step 5 forces $S(w_1 + w_2) = S(w_1) + S(w_2)$.
2. **Homogeneity:** Let $\lambda \in \mathbb{F}$ and $w \in W$ be arbitrary. By homogeneity of $T$ and step 3:
$$
\begin{gather}
T(\lambda S(w)) = \lambda T(S(w)) = \lambda w \tag{6}
\end{gather}
$$
   By the uniqueness defining $S(\lambda w)$ in step 3, step 6 forces $S(\lambda w) = \lambda S(w)$.

Hence $S \in \mathcal{L}(W, V)$ satisfies $ST = I_V$ and $TS = I_W$, proving that $T$ is [[Chapter 4 - Invertibility and Isomorphisms|invertible]].
$$\textbf{Q.E.D.}$$