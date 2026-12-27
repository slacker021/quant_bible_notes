---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, let $m \ge 0$ be a nonnegative integer, and let $\varphi_1, \dots, \varphi_m \in V' = \mathcal{L}(V, \mathbb{F})$ be [[Chapter 6 - Duality|linear functionals]], assumed linearly independent in Proposition 2. Taking $V = \mathbb{F}^3$ [[Proof of Algebraic Properties of Fn|over]] $\mathbb{F}$ with $m = 2$, $\varphi_1(x_1, x_2, x_3) := x_1$, and $\varphi_2(x_1, x_2, x_3) := x_2$—where $\operatorname{null} \varphi_1 \cap \operatorname{null} \varphi_2 = \operatorname{span}(e_3)$ has annihilator $\operatorname{span}(\varphi_1, \varphi_2)$ and dimension $3 - 2 = 1$—supplies an explicit non-degenerate witness satisfying the hypotheses of both propositions simultaneously.

---
# Proposition 1

### Boundary Cases ($m = 0$ and $V = \{0_V\}$)
If $m = 0$, the empty list $()$ has [[Proof that Span is the Smallest Containing Subspace|span]] $\operatorname{span}(()) = \{0_{V'}\}$, the empty intersection over $\{1, \dots, 0\}$ inside $V$ is $V$, [[Proof of Boundary Characterizations of the Annihilator|the boundary characterization of the annihilator]] gives $V^0 = \{0_{V'}\}$, and $\{\varphi \in V' : V \subseteq \operatorname{null} \varphi\} = V^0 = \{0_{V'}\}$. If $V = \{0_V\}$, then [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|the dual space reduces to]] $V' = \{0_{V'}\}$, and each of the three subsets of $V'$ contains $0_{V'}$ (the first two being subspaces of $V'$, and the third because $\operatorname{null} 0_{V'} = V$), so all three sets equal $\{0_{V'}\}$.

### Equality of the Three Sets ($m \ge 1$)
Assume $m \ge 1$, and denote:
$$
\begin{gather}
N := \bigcap_{k=1}^m \operatorname{null} \varphi_k, \qquad A := \operatorname{span}(\varphi_1, \dots, \varphi_m), \qquad B := N^0, \qquad C := \{\varphi \in V' : N \subseteq \operatorname{null} \varphi\} \tag{1}
\end{gather}
$$
Because [[Proof that the Null Space Is a Subspace|the null space is a subspace]] and [[Proof of Arbitrary Intersections of Subspaces|arbitrary intersections of subspaces are subspaces]], $N$ is a subspace of $V$; since [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]], $A$ is a subspace of $V'$.

1. **Equality $B = C$:** Let $\varphi \in V'$ be arbitrary. By definition of the [[Chapter 6 - Duality|annihilator]] and the [[Chapter 2 - Null Spaces and Ranges|null space]]:
$$
\begin{gather}
\varphi \in N^0 \iff \big(\forall v \in N,\ \varphi(v) = 0_{\mathbb{F}}\big) \iff \big(\forall v \in N,\ v \in \operatorname{null} \varphi\big) \iff N \subseteq \operatorname{null} \varphi \iff \varphi \in C \tag{2}
\end{gather}
   Step 2 proves $B = C$.
2. **Equality $A = B$:** Consider the subset $K := \{v \in V : \varphi(v) = 0_{\mathbb{F}} \text{ for all } \varphi \in A\}$. If $v \in N$, then $\varphi_k(v) = 0_{\mathbb{F}}$ for every $k \in \{1, \dots, m\}$, so every $\varphi = \sum_{k=1}^m c_k \varphi_k \in A$ satisfies $\varphi(v) = \sum_{k=1}^m c_k \varphi_k(v) = 0_{\mathbb{F}}$, placing $v \in K$. Conversely, if $v \in K$, then because $\varphi_k \in A$ for each $k \in \{1, \dots, m\}$, $\varphi_k(v) = 0_{\mathbb{F}}$ for all $k$, placing $v \in N$. Hence:
$$
\begin{gather}
\{v \in V : \varphi(v) = 0_{\mathbb{F}} \text{ for all } \varphi \in A\} = N \tag{3}
\end{gather}
   Applying [[Proof of Lattice Duality and Double-Annihilator Recovery|double-annihilator recovery]] to the subspace $\Omega := A \subseteq V'$ and using step 3 yields:
$$
\begin{gather}
A = \{v \in V : \varphi(v) = 0_{\mathbb{F}} \text{ for all } \varphi \in A\}^0 = N^0 = B \tag{4}
\end{gather}
$$
Combining step 2 and step 4 establishes $A = B = C$.

---
# Proposition 2

### Boundary Cases ($m = 0$ and $m = 1$)
Assume that $\varphi_1, \dots, \varphi_m$ is linearly independent in $V'$. In the boundary case $m = 0$, the empty intersection is $V$ and $\dim V = \dim V - 0$. In the boundary case $m = 1$, [[Proof of Elementary Characterizations of Linear Independence|linear independence of a singleton]] gives $\varphi_1 \neq 0_{V'}$, so [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|the dichotomy of linear functionals]] gives $\operatorname{range} \varphi_1 = \mathbb{F}$ and [[Proof of the Fundamental Theorem of Linear Maps|the Fundamental Theorem of Linear Maps]] gives $\dim \operatorname{null} \varphi_1 = \dim V - \dim \mathbb{F} = \dim V - 1$.

### General Case ($m \ge 1$)
Set $N := \bigcap_{k=1}^m \operatorname{null} \varphi_k$, which is a subspace of $V$ since [[Proof that the Null Space Is a Subspace|null spaces are subspaces]] and [[Proof of Arbitrary Intersections of Subspaces|arbitrary intersections of subspaces are subspaces]]. By Proposition 1, $N^0 = \operatorname{span}(\varphi_1, \dots, \varphi_m)$. Because $\varphi_1, \dots, \varphi_m$ is linearly independent in $V'$ (and hence in $N^0$, since operations on $N^0$ are restrictions of those on $V'$) and spans $N^0$, the list $\varphi_1, \dots, \varphi_m$ is a [[Chapter 2 - Bases|basis]] of $N^0$. By [[Proof of Invariance of Basis Length|invariance of basis length]], $\dim N^0 = m$. Applying [[Proof of Dimension of the Annihilator|the dimension formula for the annihilator]] to the subspace $N \subseteq V$ yields:
$$
\begin{gather}
m = \dim N^0 = \dim V - \dim N \tag{5}
\end{gather}
$$
Rearranging step 5 establishes $\dim\big(\bigcap_{k=1}^m \operatorname{null} \varphi_k\big) = \dim V - m$.
$$\textbf{Q.E.D.}$$