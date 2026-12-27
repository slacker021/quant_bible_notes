---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$, assume that $V$ is finite-dimensional, and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. Taking $V = \mathbb{F}^2$ and $W = \mathbb{F}$ [[Proof of Algebraic Properties of Fn|over]] $\mathbb{F}$ with $T(x_1, x_2) := x_1$ and $U := \{(x_1, 0_{\mathbb{F}}) : x_1 \in \mathbb{F}\}$—where $\operatorname{null} T = \{(0_{\mathbb{F}}, x_2) : x_2 \in \mathbb{F}\}$, $U \cap \operatorname{null} T = \{0_{\mathbb{F}^2}\}$, and $\{Tu : u \in U\} = \mathbb{F} = \operatorname{range} T$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($V = \{0_V\}$, $\operatorname{null} T = \{0_V\}$, and $\operatorname{null} T = V$)
1. **Zero Domain ($V = \{0_V\}$) or Full Null Space ($\operatorname{null} T = V$):** Set $U := \{0_V\}$, which is a [[Proof of the Subspace Criterion|subspace]] of $V$. Because $Tv = 0_W$ for every $v \in V$ (by [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero]] when $V = \{0_V\}$), $0_V \in \operatorname{null} T$ and $\operatorname{range} T = \{0_W\} = \{T(0_V)\} = \{Tu : u \in U\}$. Consequently, $U \cap \operatorname{null} T = \{0_V\} \cap \operatorname{null} T = \{0_V\}$.
2. **Zero Null Space ($\operatorname{null} T = \{0_V\}$, with $V \neq \{0_V\}$):** Set $U := V$, which is a [[Proof of the Subspace Criterion|subspace]] of $V$. Then $U \cap \operatorname{null} T = V \cap \{0_V\} = \{0_V\}$ and $\{Tu : u \in U\} = \{Tv : v \in V\} = \operatorname{range} T$ by [[Chapter 2 - Null Spaces and Ranges|definition]].

---
### General Case ($\{0_V\} \subsetneq \operatorname{null} T \subsetneq V$)
Because $\operatorname{null} T$ is a [[Proof that the Null Space Is a Subspace|subspace]] of the finite-dimensional vector space $V$, $\{0_V\} \subseteq \operatorname{null} T \subseteq V$; hence the only remaining case is $\{0_V\} \subsetneq \operatorname{null} T \subsetneq V$. By the [[Proof of Existence of Complementary Subspaces|existence of complementary subspaces]], there exists a subspace $U$ of $V$ such that:
$$
\begin{gather}
V = \operatorname{null} T \oplus U \tag{1}
\end{gather}
$$
By the [[Proof of Intersection Criterion for Direct Sums of Two Subspaces|intersection criterion for direct sums of two subspaces]], step 1 is equivalent to the two conditions:
$$
\begin{gather}
V = \operatorname{null} T + U \qquad \text{and} \qquad U \cap \operatorname{null} T = \{0_V\} \tag{2}
\end{gather}
$$
The second equality in step 2 already verifies $U \cap \operatorname{null} T = \{0_V\}$. It remains to verify that $\operatorname{range} T = \{Tu : u \in U\}$:

1. **Inclusion $\{Tu : u \in U\} \subseteq \operatorname{range} T$:** Because $U \subseteq V$, every $u \in U$ satisfies $u \in V$, whence $Tu \in \{Tv : v \in V\} = \operatorname{range} T$ by [[Chapter 2 - Null Spaces and Ranges|definition of the range]].
2. **Inclusion $\operatorname{range} T \subseteq \{Tu : u \in U\}$:** Let $w \in \operatorname{range} T$ be arbitrary. By definition of the range, there exists $v \in V$ such that $Tv = w$. By the first equality in step 2, there exist $x \in \operatorname{null} T$ and $u \in U$ such that $v = x + u$. Applying [[Chapter 1 - Vector Space of Linear Maps|additivity]] of $T$, $Tx = 0_W$ (since $x \in \operatorname{null} T$), and the additive identity axiom in $W$ yields:
$$
\begin{gather}
w = Tv = T(x + u) = Tx + Tu = 0_W + Tu = Tu \in \{Tu : u \in U\} \tag{3}
\end{gather}
$$

Step 3 establishes $\operatorname{range} T \subseteq \{Tu : u \in U\}$, completing the proof of $\operatorname{range} T = \{Tu : u \in U\}$.
$$\textbf{Q.E.D.}$$