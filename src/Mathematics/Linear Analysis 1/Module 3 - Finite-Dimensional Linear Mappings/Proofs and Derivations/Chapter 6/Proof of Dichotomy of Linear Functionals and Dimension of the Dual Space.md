---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ be a vector space over $\mathbb{F}$ (arbitrary in Proposition 1, finite-dimensional in Proposition 2) with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$. Recall that $\mathbb{F} = \mathbb{F}^1$ is a [[Proof of Algebraic Properties of Fn|vector space]] over itself of [[Proof of Invariance of Basis Length|dimension]] $1$ with basis $(1_{\mathbb{F}})$, and that the [[Chapter 6 - Duality|dual space]] $V' := \mathcal{L}(V, \mathbb{F})$ is a [[Proof of Vector Space Structure of the Space of Linear Maps|vector space]] over $\mathbb{F}$ under [[Chapter 1 - Vector Space of Linear Maps|pointwise operations]], with zero functional $0_{V'} := 0_{\mathcal{L}(V, \mathbb{F})}$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ with $\varphi \in (\mathbb{F}^2)'$ defined by $\varphi(x_1, x_2) := x_1$—where $\varphi$ is nonzero and surjective onto $\mathbb{F}$ (satisfying $\varphi(\lambda, 0_{\mathbb{F}}) = \lambda$ for all $\lambda \in \mathbb{F}$) and $\dim (\mathbb{F}^2)' = 2 = \dim \mathbb{F}^2$—supplies an explicit non-degenerate witness satisfying the hypotheses of both propositions simultaneously.

---
# Proposition 1

### Boundary Case ($V = \{0_V\}$)
Suppose $V = \{0_V\}$, and let $\varphi \in V'$ be arbitrary. Because [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linear maps preserve zero]], $\varphi(0_V) = 0_{\mathbb{F}} = 0_{V'}(0_V)$. By [[Chapter 4 - Functions and Cardinality|function equality]], $\varphi = 0_{V'}$, so every linear functional on $\{0_V\}$ is the zero map.

### General Case ($V$ Arbitrary)
Let $\varphi \in V' = \mathcal{L}(V, \mathbb{F})$ be arbitrary. Either $\varphi = 0_{V'}$ or $\varphi \neq 0_{V'}$.

1. **Zero Functional ($\varphi = 0_{V'}$):** Here $\varphi$ is the zero map. Note further that $\operatorname{range} \varphi = \{0_{\mathbb{F}}\} \neq \mathbb{F}$ (because $1_{\mathbb{F}} \neq 0_{\mathbb{F}}$), so the zero map is not surjective.
2. **Nonzero Functional ($\varphi \neq 0_{V'}$):** By [[Chapter 4 - Functions and Cardinality|function equality]], $\varphi \neq 0_{V'}$ guarantees the existence of at least one vector $u \in V$ such that:
$$
\begin{gather}
\varphi(u) \neq 0_{\mathbb{F}} \tag{1}
\end{gather}
$$
   Because $\varphi(u)$ is a nonzero element of the field $\mathbb{F}$, its multiplicative inverse $\varphi(u)^{-1} \in \mathbb{F}$ exists and satisfies $\varphi(u)^{-1}\varphi(u) = 1_{\mathbb{F}}$. Let $\lambda \in \mathbb{F}$ be arbitrary, and set $v := \big(\lambda \varphi(u)^{-1}\big) u \in V$. By [[Chapter 1 - Vector Space of Linear Maps|homogeneity]] of $\varphi$, associativity in $\mathbb{F}$, and the inverse identity guaranteed by step 1:
$$
\begin{gather}
\varphi(v) = \varphi\Big(\big(\lambda \varphi(u)^{-1}\big) u\Big) = \big(\lambda \varphi(u)^{-1}\big) \varphi(u) = \lambda \big(\varphi(u)^{-1} \varphi(u)\big) = \lambda \cdot 1_{\mathbb{F}} = \lambda \tag{2}
\end{gather}
$$
   Because step 2 holds for every $\lambda \in \mathbb{F}$, $\operatorname{range} \varphi = \mathbb{F}$, proving that $\varphi$ is [[Chapter 2 - Null Spaces and Ranges|surjective]].

Thus every linear functional $\varphi \in V'$ is either surjective or the zero map (and never both).

---
# Proposition 2

### Boundary Case ($\dim V = 0$)
Assume that $V$ is finite-dimensional with $\dim V = 0$. Then $V$ admits a basis of length $0$—necessarily the empty list $()$—so $V = \operatorname{span}(()) = \{0_V\}$ by the [[Proof that Span is the Smallest Containing Subspace|span of the empty list]]. As shown in the boundary case of Proposition 1, the sole element of $V'$ is $0_{V'}$, so $V' = \{0_{V'}\}$. Applying [[Proof of Uniqueness of Basis Classification|uniqueness of basis classification]] to $V'$ shows that $V'$ is finite-dimensional with $\dim V' = 0 = \dim V$.

### General Case ($\dim V \ge 1$)
Assume that $V$ is finite-dimensional with $\dim V \ge 1$. Because $V$ and $\mathbb{F} = \mathbb{F}^1$ are both finite-dimensional vector spaces over $\mathbb{F}$, the [[Proof of Dimension of the Space of Linear Maps|dimension formula for spaces of linear maps]] applies directly to $V' = \mathcal{L}(V, \mathbb{F})$: $V'$ is finite-dimensional and satisfies:
$$
\begin{gather}
\dim V' = \dim \mathcal{L}(V, \mathbb{F}) = (\dim V)(\dim \mathbb{F}) = (\dim V) \cdot 1 = \dim V \tag{3}
\end{gather}
$$
Step 3 establishes that $V'$ is finite-dimensional with $\dim V' = \dim V$.
$$\textbf{Q.E.D.}$$