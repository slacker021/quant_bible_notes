---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be vector spaces over $\mathbb{F}$ with unique additive identities $0_V \in V$ and $0_W \in W$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), assume that $V$ is finite-dimensional, and let $T \in \mathcal{L}(V, W)$ be a linear map ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = \mathbb{F}^2$ and $W = \mathbb{F}$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2) := x_1$ and $U := \{(x_1, 0_{\mathbb{F}}) : x_1 \in \mathbb{F}\}$—where $\operatorname{null} T = \{(0_{\mathbb{F}}, x_2) : x_2 \in \mathbb{F}\}$, $U \cap \operatorname{null} T = \{0_{\mathbb{F}^2}\}$, and $\{Tu : u \in U\} = \mathbb{F} = \operatorname{range} T$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($V = \{0_V\}$, $\operatorname{null} T = \{0_V\}$, and $\operatorname{null} T = V$)
1. **Zero Domain ($V = \{0_V\}$) or Full Null Space ($\operatorname{null} T = V$):** Set $U := \{0_V\}$, which is a subspace of $V$ by [[Proof of the Subspace Criterion]]. Then $U \cap \operatorname{null} T = \{0_V\} \cap \operatorname{null} T = \{0_V\}$. Meanwhile, because $Tv = 0_W$ for every $v \in V$ (using Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] when $V = \{0_V\}$), $\operatorname{range} T = \{0_W\} = \{T(0_V)\} = \{Tu : u \in U\}$.
2. **Zero Null Space ($\operatorname{null} T = \{0_V\}$, with $V \neq \{0_V\}$):** Set $U := V$, which is a subspace of $V$ by [[Proof of the Subspace Criterion]]. Then $U \cap \operatorname{null} T = V \cap \{0_V\} = \{0_V\}$ and $\{Tu : u \in U\} = \{Tv : v \in V\} = \operatorname{range} T$ by definition ([[Chapter 2 - Null Spaces and Ranges]]).

---
### General Case ($\{0_V\} \subsetneq \operatorname{null} T \subsetneq V$)
Assume henceforth that $\{0_V\} \subsetneq \operatorname{null} T \subsetneq V$. By [[Proof that the Null Space Is a Subspace]], $\operatorname{null} T$ is a subspace of the finite-dimensional vector space $V$. Applying [[Proof of Existence of Complementary Subspaces]] to the subspace $\operatorname{null} T \subseteq V$ yields a subspace $U$ of $V$ such that:
$$
\begin{gather}
V = \operatorname{null} T \oplus U \tag{1}
\end{gather}
$$
By [[Proof of Intersection Criterion for Direct Sums of Two Subspaces]], step 1 is equivalent to the two conditions:
$$
\begin{gather}
V = \operatorname{null} T + U \qquad \text{and} \qquad U \cap \operatorname{null} T = \{0_V\} \tag{2}
\end{gather}
$$
The second equality in step 2 already verifies $U \cap \operatorname{null} T = \{0_V\}$. It remains to verify that $\operatorname{range} T = \{Tu : u \in U\}$:

1. **Inclusion $\{Tu : u \in U\} \subseteq \operatorname{range} T$:** Because $U \subseteq V$, every $u \in U$ satisfies $u \in V$, whence $Tu \in \{Tv : v \in V\} = \operatorname{range} T$ ([[Chapter 2 - Null Spaces and Ranges]]).
2. **Inclusion $\operatorname{range} T \subseteq \{Tu : u \in U\}$:** Let $w \in \operatorname{range} T$ be arbitrary. By definition of the range, there exists $v \in V$ such that $Tv = w$. By the first equality in step 2, there exist $x \in \operatorname{null} T$ and $u \in U$ such that $v = x + u$. Applying additivity of $T$ ([[Chapter 1 - Vector Space of Linear Maps]]), $Tx = 0_W$ (since $x \in \operatorname{null} T$), and the additive identity axiom in $W$ yields:
$$
\begin{gather}
w = Tv = T(x + u) = Tx + Tu = 0_W + Tu = Tu \in \{Tu : u \in U\} \tag{3}
\end{gather}
$$

Step 3 establishes $\operatorname{range} T \subseteq \{Tu : u \in U\}$, completing the proof of $\operatorname{range} T = \{Tu : u \in U\}$.
$$\textbf{Q.E.D.}$$