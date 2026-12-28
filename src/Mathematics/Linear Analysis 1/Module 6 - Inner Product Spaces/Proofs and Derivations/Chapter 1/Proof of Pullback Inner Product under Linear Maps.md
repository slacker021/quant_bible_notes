---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be an arbitrary vector space over $\mathbb{F}$ with unique additive identity $0_V \in V$, let $W$ be an inner product space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_W \in W$ and [[Chapter 1 - Inner Products and Norms|inner product]] $\langle \cdot, \cdot \rangle : W \times W \to \mathbb{F}$, and let $S \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. Define the pullback pairing $\langle \cdot, \cdot \rangle_1 : V \times V \to \mathbb{F}$ by $\langle u, v \rangle_1 := \langle Su, Sv \rangle$ for all $u, v \in V$. Taking $V = \mathbb{F}$ and $W = \mathbb{F}^2$ as a [[Proof of Algebraic Properties of Fn|coordinate vector space]] over $\mathbb{F}$ with the [[Chapter 1 - Inner Products and Norms|Euclidean inner product]] on $W$ and the injective linear map $S(x) := (x, 0_{\mathbb{F}})$—where $\operatorname{null} S = \{0_{\mathbb{F}}\}$ and $\langle x, y \rangle_1 = \langle (x, 0_{\mathbb{F}}), (y, 0_{\mathbb{F}}) \rangle = x\overline{y}$ defines an inner product on $\mathbb{F}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($V = \{0_V\}$)
Suppose first that $V = \{0_V\}$. Every linear map $S \in \mathcal{L}(V, W)$ [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preserves the additive identity]], so $S(0_V) = 0_W$, $\operatorname{null} S = \{0_V\}$, and $S$ is injective by the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]]. Simultaneously, for the unique vector $0_V \in V$, $\langle 0_V, 0_V \rangle_1 = \langle S(0_V), S(0_V) \rangle = \langle 0_W, 0_W \rangle = 0_{\mathbb{F}}$, which satisfies positivity, definiteness, additivity in the first slot, homogeneity in the first slot, and conjugate symmetry on the singleton space $\{0_V\}$. Both sides of the equivalence therefore hold when $V = \{0_V\}$.

---
### Unconditional Inner Product Axioms for $\langle \cdot, \cdot \rangle_1$
Four of the five defining properties of an [[Chapter 1 - Inner Products and Norms|inner product]] hold for $\langle \cdot, \cdot \rangle_1$ without any injectivity hypothesis on $S$. Let $u, v, w \in V$ and $\lambda \in \mathbb{F}$ be arbitrary.

1. **Positivity:** Because $Sv \in W$, positivity of $\langle \cdot, \cdot \rangle$ on $W$ guarantees that $\langle Sv, Sv \rangle$ is real and nonnegative, whence:
$$
\begin{gather}
\langle v, v \rangle_1 = \langle Sv, Sv \rangle \ge 0. \tag{1}
\end{gather}
$$
2. **Additivity in the First Slot:** Using [[Chapter 1 - Vector Space of Linear Maps|additivity of $S$]] and additivity in the first slot of $\langle \cdot, \cdot \rangle$ on $W$ gives:
$$
\begin{gather}
\langle u + v, w \rangle_1 = \langle S(u + v), Sw \rangle = \langle Su + Sv, Sw \rangle = \langle Su, Sw \rangle + \langle Sv, Sw \rangle = \langle u, w \rangle_1 + \langle v, w \rangle_1. \tag{2}
\end{gather}
$$
3. **Homogeneity in the First Slot:** Using homogeneity of $S$ and homogeneity in the first slot of $\langle \cdot, \cdot \rangle$ on $W$ gives:
$$
\begin{gather}
\langle \lambda u, v \rangle_1 = \langle S(\lambda u), Sv \rangle = \langle \lambda Su, Sv \rangle = \lambda \langle Su, Sv \rangle = \lambda \langle u, v \rangle_1. \tag{3}
\end{gather}
$$
4. **Conjugate Symmetry:** Using conjugate symmetry of $\langle \cdot, \cdot \rangle$ on $W$ gives:
$$
\begin{gather}
\langle u, v \rangle_1 = \langle Su, Sv \rangle = \overline{\langle Sv, Su \rangle} = \overline{\langle v, u \rangle_1}. \tag{4}
\end{gather}
$$

---
### Equivalence of Definiteness and Injectivity
By steps 1–4, $\langle \cdot, \cdot \rangle_1$ is an inner product on $V$ if and only if it satisfies definiteness: for every $v \in V$, $\langle v, v \rangle_1 = 0_{\mathbb{F}}$ if and only if $v = 0_V$. Applying definiteness of the inner product $\langle \cdot, \cdot \rangle$ on $W$ and the [[Chapter 2 - Null Spaces and Ranges|definition of the null space]], every $v \in V$ satisfies:
$$
\begin{gather}
\langle v, v \rangle_1 = 0_{\mathbb{F}} \iff \langle Sv, Sv \rangle = 0_{\mathbb{F}} \iff Sv = 0_W \iff v \in \operatorname{null} S. \tag{5}
\end{gather}
$$

- **Forward Direction ($\langle \cdot, \cdot \rangle_1$ Is an Inner Product $\implies S$ Is Injective):** Assume that $\langle \cdot, \cdot \rangle_1$ is an inner product on $V$. Because [[Proof that the Null Space Is a Subspace|the null space is a subspace]] of $V$, the [[Proof of the Subspace Criterion|subspace criterion]] gives $0_V \in \operatorname{null} S$, so $\{0_V\} \subseteq \operatorname{null} S$. Conversely, if $v \in \operatorname{null} S$, then step 5 gives $\langle v, v \rangle_1 = 0_{\mathbb{F}}$, which by definiteness of $\langle \cdot, \cdot \rangle_1$ forces $v = 0_V$. Hence $\operatorname{null} S = \{0_V\}$, and the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]] implies that $S$ is injective.
- **Converse Direction ($S$ Is Injective $\implies \langle \cdot, \cdot \rangle_1$ Is an Inner Product):** Assume conversely that $S$ is injective. By the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]], $\operatorname{null} S = \{0_V\}$. Substituting $\operatorname{null} S = \{0_V\}$ into step 5 yields, for every $v \in V$:
$$
\begin{gather}
\langle v, v \rangle_1 = 0_{\mathbb{F}} \iff v \in \operatorname{null} S = \{0_V\} \iff v = 0_V. \tag{6}
\end{gather}
$$
  Step 6 establishes definiteness of $\langle \cdot, \cdot \rangle_1$. Combined with steps 1–4, this proves that $\langle \cdot, \cdot \rangle_1$ is an inner product on $V$.
$$\textbf{Q.E.D.}$$