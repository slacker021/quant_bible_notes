---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be vector spaces over $\mathbb{F}$ with unique additive identities $0_V \in V$ and $0_W \in W$ ([[Proof of Uniqueness of Additive Identity and Inverses]])—where $W$ is finite-dimensional and $V$ is arbitrary in Proposition 1, whereas both $V$ and $W$ are finite-dimensional in Proposition 2 and Proposition 3—and let $T \in \mathcal{L}(V, W)$ be a linear map ([[Chapter 1 - Vector Space of Linear Maps]]) with dual map $T' \in \mathcal{L}(W', V')$ ([[Chapter 6 - Duality]], Proposition 1 of [[Proof of Algebraic Properties of Dual Maps]]). Taking $V = W = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2) := (x_1 + x_2, x_2)$—where $T \neq 0$ and $T' \neq 0$, $T$ is invertible with $(T')^{-1} = (T^{-1})'$, and $T \mapsto T'$ is an isomorphism of $\mathcal{L}(\mathbb{F}^2, \mathbb{F}^2)$ onto $\mathcal{L}((\mathbb{F}^2)', (\mathbb{F}^2)')$—supplies an explicit non-degenerate witness satisfying the hypotheses of all three propositions simultaneously.

---
# Proposition 1

### Boundary Cases ($V = \{0_V\}$ or $W = \{0_W\}$)
If $V = \{0_V\}$ or $W = \{0_W\}$, then Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] forces $T = 0_{\mathcal{L}(V, W)}$ and $T' = 0_{\mathcal{L}(W', V')}$, so both sides of the equivalence hold simultaneously.

### General Case (Finite-Dimensional $W$ and Arbitrary $V$)
1. **Reverse Direction ($T = 0_{\mathcal{L}(V, W)} \implies T' = 0_{\mathcal{L}(W', V')}$):** Suppose $T = 0_{\mathcal{L}(V, W)}$. For every $\varphi \in W'$ and every $v \in V$, $(T'(\varphi))(v) = \varphi(Tv) = \varphi(0_W) = 0_{\mathbb{F}}$ by Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]]. By function equality ([[Chapter 4 - Functions and Cardinality]]), $T'(\varphi) = 0_{V'}$ for all $\varphi \in W'$, whence $T' = 0_{\mathcal{L}(W', V')}$.
2. **Forward Direction ($T' = 0_{\mathcal{L}(W', V')} \implies T = 0_{\mathcal{L}(V, W)}$):** Proceed by contraposition. Suppose $T \neq 0_{\mathcal{L}(V, W)}$. By function equality ([[Chapter 4 - Functions and Cardinality]]), there exists $v \in V$ such that $Tv \neq 0_W$. Because $W$ is finite-dimensional and $Tv \in W \setminus \{0_W\}$, Proposition 1 of [[Proof of Separation by Linear Functionals and Null-Space Proportionality]] guarantees the existence of a linear functional $\varphi \in W'$ such that $\varphi(Tv) = 1_{\mathbb{F}}$. Consequently:
$$
\begin{gather}
(T'(\varphi))(v) = (\varphi \circ T)(v) = \varphi(Tv) = 1_{\mathbb{F}} \neq 0_{\mathbb{F}} \tag{1}
\end{gather}
$$
   Step 1 implies $T'(\varphi) \neq 0_{V'}$, so $T' \neq 0_{\mathcal{L}(W', V')}$.

Thus $T' = 0_{\mathcal{L}(W', V')}$ if and only if $T = 0_{\mathcal{L}(V, W)}$.

---
# Proposition 2

### Boundary Case ($\dim V = 0$ or $\dim W = 0$)
If $\dim V = \dim W = 0$, then $V = \{0_V\}$, $W = \{0_W\}$, $V' = \{0_{V'}\}$, and $W' = \{0_{W'}\}$ ([[Proof of Uniqueness of Basis Classification]], Proposition 2 of [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space]]), so $T$ and $T'$ are both the unique invertible zero map between zero spaces. If exactly one of $\dim V$ or $\dim W$ is $0$, then $\dim V \neq \dim W$ and $\dim W' = \dim W \neq \dim V = \dim V'$, so [[Proof of Dimensional Classification of Finite-Dimensional Vector Spaces]] forbids both $T$ and $T'$ from being invertible.

### General Case ($V, W$ Finite-Dimensional)
1. **Forward Direction ($T$ invertible $\implies T'$ invertible):** Suppose $T \in \mathcal{L}(V, W)$ is invertible, with unique inverse $T^{-1} \in \mathcal{L}(W, V)$ satisfying $T^{-1} T = I_V$ and $T T^{-1} = I_W$ ([[Chapter 4 - Invertibility and Isomorphisms]], [[Proof of Uniqueness and Algebraic Laws of Operator Inverses]]). Applying parts 3 and 4 of Proposition 2 of [[Proof of Algebraic Properties of Dual Maps]] gives $(T^{-1})' \in \mathcal{L}(V', W')$ satisfying:
$$
\begin{gather}
T' (T^{-1})' = (T^{-1} T)' = I_V' = I_{V'} \qquad \text{and} \qquad (T^{-1})' T' = (T T^{-1})' = I_W' = I_{W'} \tag{2}
\end{gather}
$$
   Step 2 establishes that $T'$ is invertible with $(T')^{-1} = (T^{-1})'$.
2. **Reverse Direction ($T'$ invertible $\implies T$ invertible):** Suppose $T' \in \mathcal{L}(W', V')$ is invertible. Then $W'$ and $V'$ are isomorphic, so [[Proof of Dimensional Classification of Finite-Dimensional Vector Spaces]] yields $\dim W' = \dim V'$. By Proposition 2 of [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space]], $\dim V = \dim V' = \dim W' = \dim W$.

   To verify that $T$ is injective, let $v \in \operatorname{null} T$, so $Tv = 0_W$. Because $T'$ is invertible, [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps]] guarantees that $T'$ is surjective. Hence for every $\psi \in V'$, there exists $\varphi \in W'$ such that $T'(\varphi) = \psi$, that is, $\varphi \circ T = \psi$. Evaluating at $v$ and applying Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] gives:
$$
\begin{gather}
\psi(v) = (\varphi \circ T)(v) = \varphi(Tv) = \varphi(0_W) = 0_{\mathbb{F}} \qquad \text{for every } \psi \in V' \tag{3}
\end{gather}
$$
   If $v \neq 0_V$, then Proposition 1 of [[Proof of Separation by Linear Functionals and Null-Space Proportionality]] would produce $\psi \in V'$ with $\psi(v) = 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$, contradicting step 3. Thus $v = 0_V$, so $\operatorname{null} T = \{0_V\}$ and $T$ is injective ([[Proof of Null-Space Criterion for Injectivity]]). Because $T \in \mathcal{L}(V, W)$ is injective and $\dim V = \dim W$, [[Proof of Equivalence of Invertibility Injectivity and Surjectivity on Equidimensional Spaces]] concludes that $T$ is invertible.

---
# Proposition 3

### Boundary Case ($\dim V = 0$ or $\dim W = 0$)
If $\dim V = 0$ or $\dim W = 0$, then Proposition 2 of [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space]] gives $\dim V' = 0$ or $\dim W' = 0$. By [[Proof of Dimension of the Space of Linear Maps]], both $\mathcal{L}(V, W)$ and $\mathcal{L}(W', V')$ are $0$-dimensional zero spaces, and the map $T \mapsto T'$ sends $0_{\mathcal{L}(V, W)}$ to $0_{\mathcal{L}(W', V')}$, which is an isomorphism.

### Definition, Linearity, and Bijectivity of $\Psi$
Define $\Psi : \mathcal{L}(V, W) \to \mathcal{L}(W', V')$ by:
$$
\begin{gather}
\Psi(T) := T' \qquad \text{for every } T \in \mathcal{L}(V, W) \tag{4}
\end{gather}
$$
By Proposition 1 of [[Proof of Algebraic Properties of Dual Maps]], $\Psi$ is well-defined. For arbitrary $S, T \in \mathcal{L}(V, W)$ and $\lambda \in \mathbb{F}$, parts 1 and 2 of Proposition 2 of [[Proof of Algebraic Properties of Dual Maps]] give:
$$
\begin{gather}
\Psi(S + T) = (S + T)' = S' + T' = \Psi(S) + \Psi(T) \qquad \text{and} \qquad \Psi(\lambda T) = (\lambda T)' = \lambda T' = \lambda \Psi(T) \tag{5}
\end{gather}
$$
Step 5 establishes $\Psi \in \mathcal{L}(\mathcal{L}(V, W), \mathcal{L}(W', V'))$ ([[Chapter 1 - Vector Space of Linear Maps]]).

Suppose $T \in \operatorname{null} \Psi$, so $T' = \Psi(T) = 0_{\mathcal{L}(W', V')}$. Because $W$ is finite-dimensional, Proposition 1 forces $T = 0_{\mathcal{L}(V, W)}$. Hence $\operatorname{null} \Psi = \{0_{\mathcal{L}(V, W)}\}$, so $\Psi$ is injective ([[Proof of Null-Space Criterion for Injectivity]]).

Finally, because $V$ and $W$ are finite-dimensional, Proposition 2 of [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space]] certifies that $V'$ and $W'$ are finite-dimensional with $\dim V' = \dim V$ and $\dim W' = \dim W$. Applying [[Proof of Dimension of the Space of Linear Maps]] to both $\mathcal{L}(V, W)$ and $\mathcal{L}(W', V')$ shows that both spaces are finite-dimensional with:
$$
\begin{gather}
\dim \mathcal{L}(V, W) = (\dim V)(\dim W) = (\dim W')(\dim V') = \dim \mathcal{L}(W', V') \tag{6}
\end{gather}
$$
Because $\Psi \in \mathcal{L}(\mathcal{L}(V, W), \mathcal{L}(W', V'))$ is injective between finite-dimensional spaces of equal dimension (step 6), [[Proof of Equivalence of Invertibility Injectivity and Surjectivity on Equidimensional Spaces]] certifies that $\Psi$ is invertible, and hence an isomorphism of $\mathcal{L}(V, W)$ onto $\mathcal{L}(W', V')$ ([[Chapter 4 - Invertibility and Isomorphisms]]).
$$\textbf{Q.E.D.}$$