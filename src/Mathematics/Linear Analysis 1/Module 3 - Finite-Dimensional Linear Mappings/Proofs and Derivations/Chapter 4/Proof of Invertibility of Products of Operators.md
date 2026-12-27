---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $S, T, U \in \mathcal{L}(V)$ be [[Chapter 1 - Vector Space of Linear Maps|linear operators]] on $V$. Taking $V = \mathbb{F}^2$ [[Proof of Algebraic Properties of Fn|over]] $\mathbb{F}$ with $S(x_1, x_2) := (x_1 + x_2, x_2)$, $T(x_1, x_2) := ((1_{\mathbb{F}} + 1_{\mathbb{F}})x_1, x_2)$, and $U := T^{-1} S^{-1}$—for which $S$ and $T$ are invertible, $ST$ is invertible, and $STU = I_{\mathbb{F}^2}$ with $T^{-1} = US$—supplies an explicit non-degenerate witness satisfying the hypotheses of both propositions simultaneously.

---
# Proposition 1
Suppose that $S, T \in \mathcal{L}(V)$.

##### Boundary Case ($\dim V = 0$)
If $\dim V = 0$, then every basis of $V$ (which exists because $V$ is finite-dimensional) has length $0$ and is therefore the empty list $()$, so $()$ is the unique basis of $V$ and [[Proof of Uniqueness of Basis Classification|the uniqueness of basis classification]] gives $V = \{0_V\}$. Consequently, every operator in $\mathcal{L}(\{0_V\})$ equals the identity operator $I_{\{0_V\}}$, which is invertible with inverse $I_{\{0_V\}}$. Thus $ST$, $S$, and $T$ are all invertible, so both sides of the equivalence hold.

##### General Case ($\dim V \ge 1$)
Assume henceforth that $\dim V \ge 1$.

1. **Converse Direction ($S$ and $T$ Invertible $\implies ST$ Invertible):** Assume that $S$ and $T$ are [[Chapter 4 - Invertibility and Isomorphisms|invertible]]. By [[Proof of Uniqueness and Algebraic Laws of Operator Inverses|the algebraic laws of operator inverses]], the product $ST \in \mathcal{L}(V)$ is invertible (with inverse $T^{-1} S^{-1}$).
2. **Forward Direction ($ST$ Invertible $\implies S$ and $T$ Invertible):** Assume that $ST$ is invertible. Since [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|invertibility is equivalent to bijectivity for linear maps]], $ST$ is both injective and surjective.
   - *Injectivity and Invertibility of $T$:* Let $v \in \operatorname{null} T$ be arbitrary, so $Tv = 0_V$ by definition of the [[Chapter 2 - Null Spaces and Ranges|null space]]. Since [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linear maps preserve the additive identity]]:
$$
\begin{gather}
(ST)v = S(Tv) = S(0_V) = 0_V \tag{1}
\end{gather}
$$
     Step 1 places $v \in \operatorname{null}(ST)$. Because $ST$ is injective, [[Proof of Null-Space Criterion for Injectivity|the null-space criterion for injectivity]] forces $\operatorname{null}(ST) = \{0_V\}$, whence $v = 0_V$. Thus $\operatorname{null} T \subseteq \{0_V\}$; combined with $0_V \in \operatorname{null} T$ (since $T(0_V) = 0_V$), this yields $\operatorname{null} T = \{0_V\}$, so $T$ is injective by [[Proof of Null-Space Criterion for Injectivity|the same criterion]]. Because $V$ is finite-dimensional and $T \in \mathcal{L}(V, V)$ maps between spaces of equal dimension $\dim V$, [[Proof of Equivalence of Invertibility Injectivity and Surjectivity on Equidimensional Spaces|the equivalence of invertibility, injectivity, and surjectivity on equidimensional spaces]] implies that $T$ is invertible.
   - *Surjectivity and Invertibility of $S$:* Let $w \in V$ be arbitrary. Because $ST$ is surjective, there exists $v \in V$ such that $(ST)v = w$. Setting $u := Tv \in V$ yields:
$$
\begin{gather}
S u = S(Tv) = (ST)v = w \tag{2}
\end{gather}
$$
     Step 2 places $w \in \operatorname{range} S$ for every $w \in V$, proving $\operatorname{range} S = V$, so $S$ is [[Chapter 2 - Null Spaces and Ranges|surjective]]. Because $V$ is finite-dimensional and $S \in \mathcal{L}(V, V)$ maps between spaces of equal dimension $\dim V$, [[Proof of Equivalence of Invertibility Injectivity and Surjectivity on Equidimensional Spaces|the equivalence of invertibility, injectivity, and surjectivity on equidimensional spaces]] implies that $S$ is invertible.

---
# Proposition 2
Suppose that $S, T, U \in \mathcal{L}(V)$ satisfy $STU = I_V$. By [[Proof of Algebraic Properties of Products of Linear Maps|associativity of composition]], $(ST)U = I_V$, where $ST \in \mathcal{L}(V)$ since [[Proof of Algebraic Properties of Products of Linear Maps|the product of linear maps is linear]]. Because $V$ is finite-dimensional, [[Proof of Equivalence of Left and Right Inverses on Equidimensional Spaces|the equivalence of left and right inverses on equidimensional spaces]] (with $W = V$) applied to $ST$ and $U$ yields:
$$
\begin{gather}
(US)T = U(ST) = I_V \tag{3}
\end{gather}
$$
In step 3, $US \in \mathcal{L}(V)$ since [[Proof of Algebraic Properties of Products of Linear Maps|the product of linear maps is linear]]. Applying [[Proof of Equivalence of Left and Right Inverses on Equidimensional Spaces|the equivalence of left and right inverses on equidimensional spaces]] once more to $US$ and $T$ gives:
$$
\begin{gather}
T(US) = I_V \tag{4}
\end{gather}
$$
Step 3 and step 4 show that $US \in \mathcal{L}(V)$ is an [[Chapter 4 - Invertibility and Isomorphisms|inverse]] of $T$. Therefore $T$ is invertible, and [[Proof of Uniqueness and Algebraic Laws of Operator Inverses|the uniqueness of operator inverses]] forces $T^{-1} = US$.
$$\textbf{Q.E.D.}$$