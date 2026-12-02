---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $U, V, W$ be arbitrary (not necessarily finite-dimensional) vector spaces over $\mathbb{F}$ with unique additive identities $0_U, 0_V, 0_W$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), let $T \in \mathcal{L}(V, W)$ be a linear map ([[Chapter 1 - Vector Space of Linear Maps]]), and let $\lambda \in \mathbb{F}$. Each dual space $U', V', W'$ carries its pointwise vector space structure over $\mathbb{F}$ ([[Chapter 6 - Duality]], [[Proof of Vector Space Structure of the Space of Linear Maps]]). Recall from [[Chapter 6 - Duality]] that the dual map $T' : W' \to V'$ is defined by $T'(\varphi) := \varphi \circ T$ for each $\varphi \in W'$. Taking $U = V = W = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2) := (x_1 + x_2, 0_{\mathbb{F}})$, $S_1(x_1, x_2) := (0_{\mathbb{F}}, x_1)$, $S_2(x_1, x_2) := (2x_1, x_2)$, and $\lambda := 1_{\mathbb{F}} + 1_{\mathbb{F}}$—where $T' \in \mathcal{L}((\mathbb{F}^2)', (\mathbb{F}^2)')$ is linear, $(S_1 + T)' = S_1' + T'$, $(\lambda T)' = \lambda T'$, $I_{\mathbb{F}^2}' = I_{(\mathbb{F}^2)'}$, and $(S_2 T)' = T' S_2'$—supplies an explicit non-degenerate witness satisfying the hypotheses of both propositions simultaneously.

---
# Proposition 1

### Boundary Cases ($V = \{0_V\}$, $W = \{0_W\}$, or $T = 0_{\mathcal{L}(V, W)}$)
If $V = \{0_V\}$, $W = \{0_W\}$, or $T = 0_{\mathcal{L}(V, W)}$, then Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] forces $\varphi(Tv) = 0_{\mathbb{F}}$ for every $\varphi \in W'$ and every $v \in V$. Hence $T'(\varphi) = \varphi \circ T = 0_{V'}$ for all $\varphi \in W'$, so $T' = 0_{\mathcal{L}(W', V')}$, which is linear.

### Well-Definedness and Linearity of $T'$
Let $\varphi \in W' = \mathcal{L}(W, \mathbb{F})$ be arbitrary. Because $T \in \mathcal{L}(V, W)$ and $\varphi \in \mathcal{L}(W, \mathbb{F})$, [[Chapter 1 - Vector Space of Linear Maps]] (composition of linear maps is linear, verified in [[Proof of Vector Space Structure of the Space of Linear Maps]] and [[Proof of Algebraic Properties of Products of Linear Maps]]) guarantees that $T'(\varphi) = \varphi \circ T \in \mathcal{L}(V, \mathbb{F}) = V'$. Thus $T' : W' \to V'$ is well-defined.

Let $\varphi, \psi \in W'$ and $\lambda \in \mathbb{F}$ be arbitrary. For every $v \in V$, applying the definition of $T'$ and pointwise operations in $W'$ and $V'$ ([[Chapter 1 - Vector Space of Linear Maps]]) gives:
$$
\begin{align}
\big(T'(\varphi + \psi)\big)(v) &= \big((\varphi + \psi) \circ T\big)(v) = (\varphi + \psi)(Tv) = \varphi(Tv) + \psi(Tv) \\[2mm]
&= (\varphi \circ T)(v) + (\psi \circ T)(v) = \big(T'(\varphi) + T'(\psi)\big)(v) \tag{1} \\[3mm]
\big(T'(\lambda \varphi)\big)(v) &= \big((\lambda \varphi) \circ T\big)(v) = (\lambda \varphi)(Tv) = \lambda \big(\varphi(Tv)\big) \\[2mm]
&= \lambda \big((\varphi \circ T)(v)\big) = \big(\lambda T'(\varphi)\big)(v) \tag{2}
\end{align}
$$
Because step 1 and step 2 hold for every $v \in V$, function equality ([[Chapter 4 - Functions and Cardinality]]) yields $T'(\varphi + \psi) = T'(\varphi) + T'(\psi)$ and $T'(\lambda \varphi) = \lambda T'(\varphi)$, proving $T' \in \mathcal{L}(W', V')$.

---
# Proposition 2

1. **Additivity ($(S + T)' = S' + T'$ for $S \in \mathcal{L}(V, W)$):** Let $S \in \mathcal{L}(V, W)$ be arbitrary, so $S + T \in \mathcal{L}(V, W)$ and $(S + T)', S', T' \in \mathcal{L}(W', V')$ by Proposition 1. Fix arbitrary $\varphi \in W'$ and $v \in V$. Applying the definitions of dual maps and pointwise addition in $\mathcal{L}(V, W)$ and $\mathcal{L}(W', V')$ together with additivity of $\varphi$ yields:
$$
\begin{align}
\big((S + T)'(\varphi)\big)(v) &= \big(\varphi \circ (S + T)\big)(v) = \varphi(Sv + Tv) = \varphi(Sv) + \varphi(Tv) \\[2mm]
&= (S'(\varphi))(v) + (T'(\varphi))(v) = \big(S'(\varphi) + T'(\varphi)\big)(v) = \big((S' + T')(\varphi)\big)(v) \tag{3}
\end{align}
$$
   Applying function equality ([[Chapter 4 - Functions and Cardinality]]) to step 3 first over $v \in V$ gives $(S + T)'(\varphi) = (S' + T')(\varphi)$, and then over $\varphi \in W'$ gives $(S + T)' = S' + T'$.
2. **Homogeneity ($(\lambda T)' = \lambda T'$):** Fix arbitrary $\lambda \in \mathbb{F}$, $\varphi \in W'$, and $v \in V$. Applying the definitions of dual maps and pointwise scalar multiplication together with homogeneity of $\varphi$ yields:
$$
\begin{align}
\big((\lambda T)'(\varphi)\big)(v) &= \big(\varphi \circ (\lambda T)\big)(v) = \varphi(\lambda Tv) = \lambda\big(\varphi(Tv)\big) \\[2mm]
&= \lambda\big((T'(\varphi))(v)\big) = \big(\lambda T'(\varphi)\big)(v) = \big((\lambda T')(\varphi)\big)(v) \tag{4}
\end{align}
$$
   Applying function equality ([[Chapter 4 - Functions and Cardinality]]) to step 4 over $v \in V$ and then over $\varphi \in W'$ yields $(\lambda T)' = \lambda T'$.
3. **Identity ($I_V' = I_{V'}$):** Let $I_V \in \mathcal{L}(V, V)$ and $I_{V'} \in \mathcal{L}(V', V')$ denote the respective identity operators ([[Chapter 1 - Vector Space of Linear Maps]]). For every $\varphi \in V'$:
$$
\begin{gather}
I_V'(\varphi) = \varphi \circ I_V = \varphi = I_{V'}(\varphi) \tag{5}
\end{gather}
$$
   By function equality ([[Chapter 4 - Functions and Cardinality]]), step 5 gives $I_V' = I_{V'}$.
4. **Order-Reversal of Composition ($(ST)' = T'S'$ for $S \in \mathcal{L}(W, U)$):** Let $S \in \mathcal{L}(W, U)$ be arbitrary. Then $ST \in \mathcal{L}(V, U)$, so $(ST)' \in \mathcal{L}(U', V')$, while $S' \in \mathcal{L}(U', W')$ and $T' \in \mathcal{L}(W', V')$ give $T'S' \in \mathcal{L}(U', V')$ (Proposition 1 and [[Chapter 1 - Vector Space of Linear Maps]]). For every $\varphi \in U'$, associativity of function composition ([[Chapter 4 - Functions and Cardinality]]) gives:
$$
\begin{gather}
(ST)'(\varphi) = \varphi \circ (ST) = (\varphi \circ S) \circ T = T'(\varphi \circ S) = T'(S'(\varphi)) = (T'S')(\varphi) \tag{6}
\end{gather}
$$
   By function equality ([[Chapter 4 - Functions and Cardinality]]), step 6 establishes $(ST)' = T'S'$.
$$\textbf{Q.E.D.}$$