---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be vector spaces over $\mathbb{F}$ with unique additive identities $0_V \in V$ and $0_W \in W$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $T \in \mathcal{L}(V, W)$ be a linear map ([[Chapter 1 - Vector Space of Linear Maps]]). By [[Chapter 2 - Null Spaces and Ranges]], the range of $T$ is the subset $\operatorname{range} T := \{Tv : v \in V\} \subseteq W$. Taking $V = \mathbb{F}$ and $W = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x) := (x, 0_{\mathbb{F}})$—which satisfies $T \in \mathcal{L}(\mathbb{F}, \mathbb{F}^2)$ and $\operatorname{range} T = \{(x, 0_{\mathbb{F}}) : x \in \mathbb{F}\}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($V = \{0_V\}$, $W = \{0_W\}$, and $T = 0_{\mathcal{L}(V, W)}$)
1. **Zero Domain ($V = \{0_V\}$) or Zero Map ($T = 0_{\mathcal{L}(V, W)}$):** In either case, Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] gives $Tv = 0_W$ for every $v \in V$, so $\operatorname{range} T = \{0_W\}$. By Proposition 2 of [[Proof of Elementary Arithmetic Properties of Vector Spaces]] ($0_W + 0_W = 0_W$ and $\lambda 0_W = 0_W$), [[Proof of the Subspace Criterion]] establishes that $\{0_W\}$ is a subspace of $W$.
2. **Zero Codomain ($W = \{0_W\}$):** Because $0_V \in V$ and $T(0_V) = 0_W$ (Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]]), $\{0_W\} \subseteq \operatorname{range} T \subseteq W = \{0_W\}$, forcing $\operatorname{range} T = \{0_W\} = W$, which is a subspace of $W$ by [[Proof of the Subspace Criterion]].

---
### Verification of the Subspace Criterion
In full generality (including the boundary cases above), [[Proof of the Subspace Criterion]] reduces the claim to verifying three closure conditions for $\operatorname{range} T \subseteq W$:

1. **Additive Identity:** Because $0_V \in V$, Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] yields $0_W = T(0_V) \in \operatorname{range} T$.
2. **Closure under Addition:** Let $w_1, w_2 \in \operatorname{range} T$ be arbitrary. By definition of the range ([[Chapter 2 - Null Spaces and Ranges]]), there exist vectors $v_1, v_2 \in V$ such that $Tv_1 = w_1$ and $Tv_2 = w_2$. Because $v_1 + v_2 \in V$, additivity of $T$ ([[Chapter 1 - Vector Space of Linear Maps]]) yields:
$$
\begin{gather}
w_1 + w_2 = Tv_1 + Tv_2 = T(v_1 + v_2) \in \operatorname{range} T \tag{1}
\end{gather}
$$
Step 1 confirms that $\operatorname{range} T$ is closed under addition.
3. **Closure under Scalar Multiplication:** Let $w \in \operatorname{range} T$ and $\lambda \in \mathbb{F}$ be arbitrary. By definition of the range, there exists $v \in V$ such that $Tv = w$. Because $\lambda v \in V$, homogeneity of $T$ ([[Chapter 1 - Vector Space of Linear Maps]]) yields:
$$
\begin{gather}
\lambda w = \lambda(Tv) = T(\lambda v) \in \operatorname{range} T \tag{2}
\end{gather}
$$
Step 2 confirms that $\operatorname{range} T$ is closed under scalar multiplication.

Because $\operatorname{range} T$ contains $0_W$ and is closed under addition and scalar multiplication in $W$, [[Proof of the Subspace Criterion]] certifies that $\operatorname{range} T$ is a subspace of $W$.
$$\textbf{Q.E.D.}$$