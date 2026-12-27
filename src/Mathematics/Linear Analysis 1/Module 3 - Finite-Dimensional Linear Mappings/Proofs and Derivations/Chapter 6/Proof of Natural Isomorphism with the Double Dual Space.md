---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a vector space over $\mathbb{F}$ (arbitrary in Proposition 1, finite-dimensional in Proposition 2) with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, let $V' := \mathcal{L}(V, \mathbb{F})$ be the dual space and $V'' := (V')' = \mathcal{L}(V', \mathbb{F})$ be the [[Chapter 6 - Duality|double dual space]], define $\Lambda : V \to V''$ by $(\Lambda v)(\varphi) := \varphi(v)$ for each $v \in V$ and each $\varphi \in V'$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$ with [[Proof of Algebraic Properties of Dual Maps|dual maps]] $T' \in \mathcal{L}(V')$ and $T'' := (T')' \in \mathcal{L}(V'')$. Taking $V = \mathbb{F}^2$ as a [[Proof of Algebraic Properties of Fn|vector space over]] $\mathbb{F}$ with $T(x_1, x_2) := (2x_1, x_1 + x_2)$—where $\Lambda : \mathbb{F}^2 \to (\mathbb{F}^2)''$ is an isomorphism and $(T'' \circ \Lambda)(x_1, x_2) = \Lambda(T(x_1, x_2))$—supplies an explicit non-degenerate witness satisfying the hypotheses of both propositions simultaneously.

---
# Proposition 1

### Boundary Case ($V = \{0_V\}$)
Suppose $V = \{0_V\}$. Then $V' = \{0_{V'}\}$ and $V'' = \{0_{V''}\}$ by [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] and [[Chapter 4 - Functions and Cardinality|function equality]], $T = 0_{\mathcal{L}(V)}$, $\Lambda : \{0_V\} \to \{0_{V''}\}$ sends $0_V$ to $0_{V''}$ and is therefore the zero linear map $0_{\mathcal{L}(V, V'')}$, and $T'' \circ \Lambda = \Lambda \circ T$ since $(T'' \circ \Lambda)(0_V) = T''(0_{V''}) = 0_{V''} = \Lambda(0_V) = (\Lambda \circ T)(0_V)$.

### Well-Definedness, Linearity, and Naturality (Arbitrary $V$)
Notice that Proposition 1 requires no finite-dimensionality assumption on $V$.

1. **Well-Definedness of $\Lambda$:** Fix an arbitrary $v \in V$. To verify that $\Lambda v : V' \to \mathbb{F}$ is a linear functional on $V'$, let $\varphi, \psi \in V'$ and $\lambda \in \mathbb{F}$ be arbitrary. By [[Chapter 1 - Vector Space of Linear Maps|pointwise operations]] in the [[Proof of Vector Space Structure of the Space of Linear Maps|vector space]] $V'$:
$$
\begin{align}
(\Lambda v)(\varphi + \psi) &= (\varphi + \psi)(v) = \varphi(v) + \psi(v) = (\Lambda v)(\varphi) + (\Lambda v)(\psi) \tag{1} \\[2mm]
(\Lambda v)(\lambda \varphi) &= (\lambda \varphi)(v) = \lambda \big(\varphi(v)\big) = \lambda \big((\Lambda v)(\varphi)\big) \tag{2}
\end{align}
$$
   Step 1 and step 2 prove $\Lambda v \in \mathcal{L}(V', \mathbb{F}) = V''$ for every $v \in V$, so $\Lambda : V \to V''$ is well-defined.
2. **Linearity of $\Lambda$:** Let $u, v \in V$ and $\lambda \in \mathbb{F}$ be arbitrary. For every $\varphi \in V'$, linearity of $\varphi \in \mathcal{L}(V, \mathbb{F})$ and pointwise operations in $V''$ yield:
$$
\begin{align}
\big(\Lambda(u + v)\big)(\varphi) &= \varphi(u + v) = \varphi(u) + \varphi(v) = (\Lambda u)(\varphi) + (\Lambda v)(\varphi) = (\Lambda u + \Lambda v)(\varphi) \tag{3} \\[2mm]
\big(\Lambda(\lambda v)\big)(\varphi) &= \varphi(\lambda v) = \lambda \big(\varphi(v)\big) = \lambda\big((\Lambda v)(\varphi)\big) = \big(\lambda(\Lambda v)\big)(\varphi) \tag{4}
\end{align}
$$
   Applying [[Chapter 4 - Functions and Cardinality|function equality]] to step 3 and step 4 gives $\Lambda(u + v) = \Lambda u + \Lambda v$ and $\Lambda(\lambda v) = \lambda(\Lambda v)$. Hence $\Lambda \in \mathcal{L}(V, V'')$.
3. **Naturality ($T'' \circ \Lambda = \Lambda \circ T$):** By [[Proof of Algebraic Properties of Dual Maps|the algebraic properties of dual maps]], $T' \in \mathcal{L}(V')$ and $T'' = (T')' \in \mathcal{L}(V'')$, defined by $T''(\Phi) = \Phi \circ T'$ for every $\Phi \in V''$. Fix arbitrary $v \in V$ and $\varphi \in V'$. Applying the definitions of composition, $T''$, $\Lambda$, and $T'$ yields:
$$
\begin{align}
\big((T'' \circ \Lambda)(v)\big)(\varphi) &= \big(T''(\Lambda v)\big)(\varphi) = \big((\Lambda v) \circ T'\big)(\varphi) = (\Lambda v)\big(T'(\varphi)\big) \\[2mm]
&= \big(T'(\varphi)\big)(v) = (\varphi \circ T)(v) = \varphi(Tv) = \big(\Lambda(Tv)\big)(\varphi) = \big((\Lambda \circ T)(v)\big)(\varphi) \tag{5}
\end{align}
$$
   Applying [[Chapter 4 - Functions and Cardinality|function equality]] to step 5 first over $\varphi \in V'$ gives $(T'' \circ \Lambda)(v) = (\Lambda \circ T)(v)$, and then over $v \in V$ establishes $T'' \circ \Lambda = \Lambda \circ T$.

---
# Proposition 2

### Boundary Case ($\dim V = 0$)
Assume $V$ is finite-dimensional with $\dim V = 0$. Then $V$ admits a basis of length $0$—necessarily the empty list $()$—so $V = \operatorname{span}(()) = \{0_V\}$ by the [[Proof that Span is the Smallest Containing Subspace|span of the empty list]], and by [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|the dimension of the dual space]], $V' = \{0_{V'}\}$ and $V'' = \{0_{V''}\}$. Thus $\Lambda : \{0_V\} \to \{0_{V''}\}$ sends $0_V$ to $0_{V''}$, which is linear by Proposition 1 and invertible (with inverse sending $0_{V''}$ to $0_V$), and hence an [[Chapter 4 - Invertibility and Isomorphisms|isomorphism]].

### Injectivity and Equidimensional Bijectivity ($\dim V \ge 1$)
Assume $V$ is finite-dimensional with $\dim V \ge 1$.

1. **Injectivity of $\Lambda$:** Suppose $v \in \operatorname{null} \Lambda$, so $\Lambda v = 0_{V''}$. Evaluating at every $\varphi \in V'$ gives:
$$
\begin{gather}
\varphi(v) = (\Lambda v)(\varphi) = 0_{V''}(\varphi) = 0_{\mathbb{F}} \qquad \text{for every } \varphi \in V' \tag{6}
\end{gather}
$$
   If $v \neq 0_V$, then [[Proof of Separation by Linear Functionals and Null-Space Proportionality|separation by linear functionals]] guarantees the existence of a linear functional $\varphi \in V'$ such that $\varphi(v) = 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$, contradicting step 6. Therefore $v = 0_V$; combined with $0_V \in \operatorname{null} \Lambda$ by [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]], this proves $\operatorname{null} \Lambda = \{0_V\}$. By [[Proof of Null-Space Criterion for Injectivity|the null-space criterion for injectivity]], $\Lambda$ is injective.
2. **Equality of Dimensions and Invertibility:** Because $V$ is finite-dimensional, [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|the dimension formula for the dual space]] applied to $V$ shows that $V'$ is finite-dimensional with $\dim V' = \dim V$; applying it a second time to $V'$ shows that $V'' = (V')'$ is finite-dimensional with:
$$
\begin{gather}
\dim V'' = \dim V' = \dim V \tag{7}
\end{gather}
$$
   Because $\Lambda \in \mathcal{L}(V, V'')$ is injective between finite-dimensional spaces of equal dimension by step 7, [[Proof of Equivalence of Invertibility Injectivity and Surjectivity on Equidimensional Spaces|the equivalence of invertibility, injectivity, and surjectivity on equidimensional spaces]] certifies that $\Lambda$ is invertible, and hence an [[Chapter 4 - Invertibility and Isomorphisms|isomorphism]] from $V$ onto $V''$.
$$\textbf{Q.E.D.}$$