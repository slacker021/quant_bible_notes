---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, let $W$ be an arbitrary vector space over $\mathbb{F}$ with unique additive identity $0_W \in W$, and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 2 - Null Spaces and Ranges|surjective]] [[Chapter 1 - Vector Space of Linear Maps|linear map]]. Taking $V = \mathbb{F}^2$ and $W = \mathbb{F}$ as [[Proof of Algebraic Properties of Fn|coordinate vector spaces]] over $\mathbb{F}$ with $T(x_1, x_2) := x_1$ and $U := \{(x_1, 0_{\mathbb{F}}) : x_1 \in \mathbb{F}\}$—where $T$ is surjective and $T|_U(x_1, 0_{\mathbb{F}}) = x_1$ is an isomorphism of $U$ onto $\mathbb{F}$ with inverse $x_1 \mapsto (x_1, 0_{\mathbb{F}})$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($V = \{0_V\}$ and $\operatorname{null} T = \{0_V\}$)
1. **Zero Domain ($V = \{0_V\}$):** Because $T$ is surjective and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] forces $T(0_V) = 0_W$, $W = \operatorname{range} T = \{0_W\}$. Taking $U := \{0_V\}$ (a [[Proof of the Subspace Criterion|subspace]] of $V$), the restriction $T|_U \in \mathcal{L}(U, W)$ satisfies $T|_U(0_V) = 0_W$ and admits the inverse $S \in \mathcal{L}(W, U)$ given by $S(0_W) := 0_V$, so $T|_U$ is an [[Chapter 4 - Invertibility and Isomorphisms|isomorphism]] of $U$ onto $W$.
2. **Zero Null Space ($\operatorname{null} T = \{0_V\}$, with $V \neq \{0_V\}$):** Here the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]] implies that $T$ is injective. Because $T$ is both injective and surjective, the [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|equivalence of invertibility and bijectivity for linear maps]] ensures that $T$ is an isomorphism of $V$ onto $W$. Taking $U := V$ (a [[Proof of the Subspace Criterion|subspace]] of $V$) gives $T|_U = T$, which is an isomorphism of $U$ onto $W$.

---
### General Case ($\{0_V\} \subsetneq \operatorname{null} T \subseteq V$)
Assume henceforth that $\{0_V\} \subsetneq \operatorname{null} T \subseteq V$. Because [[Proof that the Null Space Is a Subspace|the null space is a subspace]], $\operatorname{null} T$ is a subspace of the finite-dimensional vector space $V$. Applying the [[Proof of Existence of Complementary Subspaces|existence of complementary subspaces]] to $\operatorname{null} T \subseteq V$ yields a subspace $U$ of $V$ such that:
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
Consider the restriction $T|_U : U \to W$ defined by $T|_U(u) := Tu$ for every $u \in U$. Because addition and scalar multiplication on $U$ are restrictions of those on $V$ by the [[Proof of the Subspace Criterion|subspace criterion]] and $T \in \mathcal{L}(V, W)$, for all $u_1, u_2 \in U$ and $\lambda \in \mathbb{F}$:
$$
\begin{gather}
T|_U(u_1 + u_2) = T(u_1 + u_2) = Tu_1 + Tu_2 = T|_U(u_1) + T|_U(u_2), \qquad T|_U(\lambda u_1) = T(\lambda u_1) = \lambda (Tu_1) = \lambda (T|_U(u_1)) \tag{3}
\end{gather}
$$
Step 3 verifies that $T|_U \in \mathcal{L}(U, W)$ is a [[Chapter 1 - Vector Space of Linear Maps|linear map]].

1. **Injectivity of $T|_U$:** For any $u \in U$, $u \in \operatorname{null}(T|_U)$ if and only if $Tu = T|_U(u) = 0_W$, which holds if and only if $u \in U \cap \operatorname{null} T$. By the second equality in step 2, $\operatorname{null}(T|_U) = U \cap \operatorname{null} T = \{0_V\}$. Applying the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]] establishes that $T|_U$ is injective.
2. **Surjectivity of $T|_U$:** Let $w \in W$ be arbitrary. Because $T$ is surjective, there exists $v \in V$ such that $Tv = w$. By the first equality in step 2, there exist $x \in \operatorname{null} T$ and $u \in U$ such that $v = x + u$. Applying additivity of $T$, $Tx = 0_W$, and the additive identity axiom in $W$ yields:
$$
\begin{gather}
w = Tv = T(x + u) = Tx + Tu = 0_W + Tu = T|_U(u) \in \operatorname{range}(T|_U) \tag{4}
\end{gather}
$$
   Step 4 places $w \in \operatorname{range}(T|_U)$ for every $w \in W$, proving that $T|_U$ is [[Chapter 2 - Null Spaces and Ranges|surjective]].

Because $T|_U \in \mathcal{L}(U, W)$ is both injective and surjective, the [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|equivalence of invertibility and bijectivity for linear maps]] (which requires no finite-dimensionality hypothesis on $U$ or $W$) certifies that $T|_U$ is invertible, and hence is an [[Chapter 4 - Invertibility and Isomorphisms|isomorphism]] of $U$ onto $W$.
$$\textbf{Q.E.D.}$$