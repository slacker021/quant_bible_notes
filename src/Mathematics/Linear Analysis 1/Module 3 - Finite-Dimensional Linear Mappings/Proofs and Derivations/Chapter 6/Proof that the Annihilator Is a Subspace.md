---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be an arbitrary (not necessarily finite-dimensional) vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, let $U \subseteq V$ be an arbitrary subset, and let $V' = \mathcal{L}(V, \mathbb{F})$ be the [[Chapter 6 - Duality|dual space]] equipped with its [[Chapter 1 - Vector Space of Linear Maps|pointwise]] [[Proof of Vector Space Structure of the Space of Linear Maps|vector space structure]] over $\mathbb{F}$ and zero functional $0_{V'} := 0_{\mathcal{L}(V, \mathbb{F})}$. Recall that the [[Chapter 6 - Duality|annihilator]] of $U$ is the subset $U^0 := \{\varphi \in V' : \varphi(u) = 0_{\mathbb{F}} \text{ for all } u \in U\}$. Taking $V = \mathbb{F}^3$ as a [[Proof of Algebraic Properties of Fn|coordinate vector space]] over $\mathbb{F}$ with $U = \{(1_{\mathbb{F}}, 0_{\mathbb{F}}, 0_{\mathbb{F}}), (0_{\mathbb{F}}, 1_{\mathbb{F}}, 0_{\mathbb{F}})\}$—where $U^0 = \{c\varphi_3 : c \in \mathbb{F}\}$ for $\varphi_3(x_1, x_2, x_3) := x_3$ is a subspace of $(\mathbb{F}^3)'$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($U = \varnothing$, $U = \{0_V\}$, and $U = V$)
1. **Empty Subset ($U = \varnothing$):** Every $\varphi \in V'$ satisfies $\varphi(u) = 0_{\mathbb{F}}$ for all $u \in \varnothing$ vacuously, so $\varnothing^0 = V'$, which is a subspace of $V'$.
2. **Zero Subset ($U = \{0_V\}$):** Since [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linear maps preserve the zero vector]], $\varphi(0_V) = 0_{\mathbb{F}}$ for every $\varphi \in V'$, so $\{0_V\}^0 = V'$, a subspace of $V'$.
3. **Full Space ($U = V$):** Every $\varphi \in V^0$ satisfies $\varphi(v) = 0_{\mathbb{F}} = 0_{V'}(v)$ for all $v \in V$, so $\varphi = 0_{V'}$ by [[Chapter 4 - Functions and Cardinality|function equality]]; conversely, $0_{V'}(v) = 0_{\mathbb{F}}$ for all $v \in V$ places $0_{V'} \in V^0$. Hence $V^0 = \{0_{V'}\}$, which is a subspace of $V'$.

---
### Verification of the Subspace Criterion for $U^0$
Because $U^0 \subseteq V'$ by definition, the [[Proof of the Subspace Criterion|subspace criterion]] establishes that $U^0$ is a subspace of $V'$ provided $U^0$ contains $0_{V'}$ and is closed under addition and scalar multiplication.

1. **Additive Identity ($0_{V'} \in U^0$):** For every $u \in U$, the definition of the zero linear functional gives $0_{V'}(u) = 0_{\mathbb{F}}$. Thus $0_{V'} \in U^0$.
2. **Closure under Addition:** Let $\varphi, \psi \in U^0$ be arbitrary, so $\varphi, \psi \in V'$ and $\varphi(u) = 0_{\mathbb{F}}$ and $\psi(u) = 0_{\mathbb{F}}$ for all $u \in U$. By [[Chapter 1 - Vector Space of Linear Maps|pointwise addition]] in $V'$, for every $u \in U$:
$$
\begin{gather}
(\varphi + \psi)(u) = \varphi(u) + \psi(u) = 0_{\mathbb{F}} + 0_{\mathbb{F}} = 0_{\mathbb{F}} \tag{1}
\end{gather}
$$
   Step 1 places $\varphi + \psi \in U^0$.
3. **Closure under Scalar Multiplication:** Let $\lambda \in \mathbb{F}$ and $\varphi \in U^0$ be arbitrary. By [[Chapter 1 - Vector Space of Linear Maps|pointwise scalar multiplication]] in $V'$, for every $u \in U$:
$$
\begin{gather}
(\lambda \varphi)(u) = \lambda \big(\varphi(u)\big) = \lambda \cdot 0_{\mathbb{F}} = 0_{\mathbb{F}} \tag{2}
\end{gather}
$$
   Step 2 places $\lambda \varphi \in U^0$.

Applying the [[Proof of the Subspace Criterion|subspace criterion]] concludes that $U^0$ is a subspace of $V'$.
$$\textbf{Q.E.D.}$$