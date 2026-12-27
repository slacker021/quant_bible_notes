---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$—where $W$ is finite-dimensional and $V$ is arbitrary in Proposition 1, whereas both $V$ and $W$ are finite-dimensional in Proposition 2 and Proposition 3—and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]] with [[Chapter 6 - Duality|dual map]] $T' \in \mathcal{L}(W', V')$ by [[Proof of Algebraic Properties of Dual Maps|the algebraic properties of dual maps]]. Taking $V = W = \mathbb{F}^2$ over $\mathbb{F}$ with [[Proof of Algebraic Properties of Fn|its standard vector space structure]] and $T(x_1, x_2) := (x_1 + x_2, x_2)$—where $T \neq 0$ and $T' \neq 0$, $T$ is invertible with $(T')^{-1} = (T^{-1})'$, and $T \mapsto T'$ is an isomorphism of $\mathcal{L}(\mathbb{F}^2, \mathbb{F}^2)$ onto $\mathcal{L}((\mathbb{F}^2)', (\mathbb{F}^2)')$—supplies an explicit non-degenerate witness satisfying the hypotheses of all three propositions simultaneously.

---
# Proposition 1

### Boundary Cases ($V = \{0_V\}$ or $W = \{0_W\}$)
If $V = \{0_V\}$, then [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] gives $T(0_V) = 0_W$, forcing $T = 0_{\mathcal{L}(V, W)}$ by [[Chapter 4 - Functions and Cardinality|function equality]]; if $W = \{0_W\}$, then $Tv \in \{0_W\}$ forces $Tv = 0_W$ for every $v \in V$, again giving $T = 0_{\mathcal{L}(V, W)}$. In either case, every $\varphi \in W'$ and $v \in V$ satisfy $(T'(\varphi))(v) = \varphi(Tv) = \varphi(0_W) = 0_{\mathbb{F}}$ by preservation of zero, so $T' = 0_{\mathcal{L}(W', V')}$ and both sides of the equivalence hold simultaneously.

### General Case (Finite-Dimensional $W$ and Arbitrary $V$)
1. **Reverse Direction ($T = 0_{\mathcal{L}(V, W)} \implies T' = 0_{\mathcal{L}(W', V')}$):** Suppose $T = 0_{\mathcal{L}(V, W)}$. For every $\varphi \in W'$ and every $v \in V$, $(T'(\varphi))(v) = \varphi(Tv) = \varphi(0_W) = 0_{\mathbb{F}}$ by [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]]. By [[Chapter 4 - Functions and Cardinality|function equality]], $T'(\varphi) = 0_{V'}$ for all $\varphi \in W'$, whence $T' = 0_{\mathcal{L}(W', V')}$.
2. **Forward Direction ($T' = 0_{\mathcal{L}(W', V')} \implies T = 0_{\mathcal{L}(V, W)}$):** Proceed by contraposition. Suppose $T \neq 0_{\mathcal{L}(V, W)}$. By [[Chapter 4 - Functions and Cardinality|function equality]], there exists $v \in V$ such that $Tv \neq 0_W$. Because $W$ is finite-dimensional and $Tv \in W \setminus \{0_W\}$, [[Proof of Separation by Linear Functionals and Null-Space Proportionality|separation by linear functionals]] guarantees the existence of a linear functional $\varphi \in W'$ such that $\varphi(Tv) = 1_{\mathbb{F}}$. Consequently:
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
If $\dim V = \dim W = 0$, then $V = \{0_V\}$, $W = \{0_W\}$, $V' = \{0_{V'}\}$, and $W' = \{0_{W'}\}$ by [[Proof of Uniqueness of Basis Classification|the dimension-zero classification]] and [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|the dimension of the dual space]], so $T$ and $T'$ are both the unique invertible zero map between zero spaces, with $(T')^{-1} = 0_{\mathcal{L}(V', W')} = (T^{-1})'$. If exactly one of $\dim V$ or $\dim W$ is $0$, then [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|the dimension of the dual space]] certifies that $V'$ and $W'$ are finite-dimensional with $\dim W' = \dim W \neq \dim V = \dim V'$, so [[Proof of Dimensional Classification of Finite-Dimensional Vector Spaces|dimensional classification of finite-dimensional vector spaces]] forbids both $T$ and $T'$ from being invertible.

### General Case ($V, W$ Finite-Dimensional)
1. **Forward Direction ($T$ invertible $\implies T'$ invertible):** Suppose $T \in \mathcal{L}(V, W)$ is invertible, with unique inverse $T^{-1} \in \mathcal{L}(W, V)$ satisfying $T^{-1} T = I_V$ and $T T^{-1} = I_W$ by [[Chapter 4 - Invertibility and Isomorphisms|the definition of invertibility]] and [[Proof of Uniqueness and Algebraic Laws of Operator Inverses|uniqueness of operator inverses]]. Applying [[Proof of Algebraic Properties of Dual Maps|the algebraic properties of dual maps]] gives $(T^{-1})' \in \mathcal{L}(V', W')$ satisfying:
$$
\begin{gather}
T' (T^{-1})' = (T^{-1} T)' = I_V' = I_{V'} \qquad \text{and} \qquad (T^{-1})' T' = (T T^{-1})' = I_W' = I_{W'} \tag{2}
\end{gather}
$$
   Step 2 establishes that $T'$ is invertible with $(T')^{-1} = (T^{-1})'$.
2. **Reverse Direction ($T'$ invertible $\implies T$ invertible):** Suppose $T' \in \mathcal{L}(W', V')$ is invertible. Because $V$ and $W$ are finite-dimensional, [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|the dimension of the dual space]] certifies that $V'$ and $W'$ are finite-dimensional with $\dim V' = \dim V$ and $\dim W' = \dim W$. Because $W'$ and $V'$ are isomorphic finite-dimensional spaces, [[Proof of Dimensional Classification of Finite-Dimensional Vector Spaces|dimensional classification of finite-dimensional vector spaces]] yields $\dim W' = \dim V'$, whence $\dim V = \dim V' = \dim W' = \dim W$.

   To verify that $T$ is injective, let $v \in \operatorname{null} T$, so $Tv = 0_W$. Because $T'$ is invertible, [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|equivalence of invertibility and bijectivity]] guarantees that $T'$ is surjective. Hence for every $\psi \in V'$, there exists $\varphi \in W'$ such that $T'(\varphi) = \psi$, that is, $\varphi \circ T = \psi$. Evaluating at $v$ and applying [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] gives:
$$
\begin{gather}
\psi(v) = (\varphi \circ T)(v) = \varphi(Tv) = \varphi(0_W) = 0_{\mathbb{F}} \qquad \text{for every } \psi \in V' \tag{3}
\end{gather}
$$
   If $v \neq 0_V$, then [[Proof of Separation by Linear Functionals and Null-Space Proportionality|separation by linear functionals]] would produce $\psi \in V'$ with $\psi(v) = 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$, contradicting step 3. Thus $v = 0_V$, so $\operatorname{null} T = \{0_V\}$ and $T$ is injective by [[Proof of Null-Space Criterion for Injectivity|the null-space criterion for injectivity]]. Because $T \in \mathcal{L}(V, W)$ is injective and $\dim V = \dim W$, [[Proof of Equivalence of Invertibility Injectivity and Surjectivity on Equidimensional Spaces|equivalence of invertibility, injectivity, and surjectivity on equidimensional spaces]] concludes that $T$ is invertible.

---
# Proposition 3

### Boundary Case ($\dim V = 0$ or $\dim W = 0$)
If $\dim V = 0$ or $\dim W = 0$, then because $V$ and $W$ are finite-dimensional, [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|the dimension of the dual space]] certifies that $V'$ and $W'$ are finite-dimensional with $\dim V' = \dim V$ and $\dim W' = \dim W$, so $\dim V' = 0$ or $\dim W' = 0$. By [[Proof of Dimension of the Space of Linear Maps|the dimension of the space of linear maps]], both $\mathcal{L}(V, W)$ and $\mathcal{L}(W', V')$ are $0$-dimensional zero spaces, and the map $T \mapsto T'$ sends $0_{\mathcal{L}(V, W)}$ to $0_{\mathcal{L}(W', V')}$, which is an isomorphism.

### Definition, Linearity, and Bijectivity of $\Psi$
Define $\Psi : \mathcal{L}(V, W) \to \mathcal{L}(W', V')$ by:
$$
\begin{gather}
\Psi(T) := T' \qquad \text{for every } T \in \mathcal{L}(V, W) \tag{4}
\end{gather}
$$
By [[Proof of Algebraic Properties of Dual Maps|the algebraic properties of dual maps]], $\Psi$ is well-defined. For arbitrary $S, T \in \mathcal{L}(V, W)$ and $\lambda \in \mathbb{F}$, [[Proof of Algebraic Properties of Dual Maps|those same algebraic properties]] give:
$$
\begin{gather}
\Psi(S + T) = (S + T)' = S' + T' = \Psi(S) + \Psi(T) \qquad \text{and} \qquad \Psi(\lambda T) = (\lambda T)' = \lambda T' = \lambda \Psi(T) \tag{5}
\end{gather}
$$
Step 5 establishes that $\Psi$ is a [[Chapter 1 - Vector Space of Linear Maps|linear map]] in $\mathcal{L}(\mathcal{L}(V, W), \mathcal{L}(W', V'))$.

Suppose $T \in \operatorname{null} \Psi$, so $T' = \Psi(T) = 0_{\mathcal{L}(W', V')}$. Because $W$ is finite-dimensional, Proposition 1 forces $T = 0_{\mathcal{L}(V, W)}$. Hence $\operatorname{null} \Psi = \{0_{\mathcal{L}(V, W)}\}$, so $\Psi$ is injective by [[Proof of Null-Space Criterion for Injectivity|the null-space criterion for injectivity]].

Finally, because $V$ and $W$ are finite-dimensional, [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|the dimension of the dual space]] certifies that $V'$ and $W'$ are finite-dimensional with $\dim V' = \dim V$ and $\dim W' = \dim W$. Applying [[Proof of Dimension of the Space of Linear Maps|the dimension of the space of linear maps]] to both $\mathcal{L}(V, W)$ and $\mathcal{L}(W', V')$ shows that both spaces are finite-dimensional with:
$$
\begin{gather}
\dim \mathcal{L}(V, W) = (\dim V)(\dim W) = (\dim W')(\dim V') = \dim \mathcal{L}(W', V') \tag{6}
\end{gather}
$$
Because $\Psi \in \mathcal{L}(\mathcal{L}(V, W), \mathcal{L}(W', V'))$ is injective between finite-dimensional spaces of equal dimension (step 6), [[Proof of Equivalence of Invertibility Injectivity and Surjectivity on Equidimensional Spaces|equivalence of invertibility, injectivity, and surjectivity on equidimensional spaces]] certifies that $\Psi$ is invertible, and hence an [[Chapter 4 - Invertibility and Isomorphisms|isomorphism]] of $\mathcal{L}(V, W)$ onto $\mathcal{L}(W', V')$.
$$\textbf{Q.E.D.}$$