---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $n$ be a positive integer ($n \ge 1$), and let $A_{j, k} \in \mathbb{F}$ for all $j, k \in \{1, \dots, n\}$. Taking $n = 2$ over $\mathbb{F}$ with $A_{1, 1} = A_{1, 2} = A_{2, 2} = 1_{\mathbb{F}}$ and $A_{2, 1} = 0_{\mathbb{F}}$—where $x_1 + x_2 = 0_{\mathbb{F}}$ and $x_2 = 0_{\mathbb{F}}$ have only the zero solution $x_1 = x_2 = 0_{\mathbb{F}}$, while $x_1 + x_2 = c_1$ and $x_2 = c_2$ always admit the solution $x_1 = c_1 - c_2$, $x_2 = c_2$—supplies an explicit non-degenerate witness satisfying both conditions simultaneously. Note that at the boundary $n = 1$, both conditions hold if and only if $A_{1, 1} \neq 0_{\mathbb{F}}$.

---
### Construction of the Associated Linear Operator
Since $\mathbb{F}^n$ is a [[Proof of Algebraic Properties of Fn|vector space]] over $\mathbb{F}$ whose [[Chapter 2 - Bases|standard basis]] $e_1, \dots, e_n$ has length $n \ge 1$, $\mathbb{F}^n$ is finite-dimensional with [[Chapter 3 - Dimension|dimension]] $\dim \mathbb{F}^n = n$ by [[Proof of Invariance of Basis Length|invariance of basis length]]; define $T : \mathbb{F}^n \to \mathbb{F}^n$ by:
$$
\begin{gather}
T(x_1, \dots, x_n) := \left(\sum_{k=1}^n A_{1, k} x_k,\; \dots,\; \sum_{k=1}^n A_{n, k} x_k\right) \tag{1}
\end{gather}
$$
for all $(x_1, \dots, x_n) \in \mathbb{F}^n$. For any $x = (x_1, \dots, x_n),\, y = (y_1, \dots, y_n) \in \mathbb{F}^n$ and $\lambda \in \mathbb{F}$, componentwise addition and scalar multiplication in $\mathbb{F}^n$ together with the field axioms in $\mathbb{F}$ give, for each $j \in \{1, \dots, n\}$:
$$
\begin{gather}
\sum_{k=1}^n A_{j, k}(x_k + y_k) = \sum_{k=1}^n A_{j, k} x_k + \sum_{k=1}^n A_{j, k} y_k, \qquad \sum_{k=1}^n A_{j, k}(\lambda x_k) = \lambda \sum_{k=1}^n A_{j, k} x_k \tag{2}
\end{gather}
$$
Step 2 confirms that $T(x + y) = Tx + Ty$ and $T(\lambda x) = \lambda Tx$, placing $T$ in the [[Chapter 1 - Vector Space of Linear Maps|space of linear operators]] $\mathcal{L}(\mathbb{F}^n)$.

---
### Equivalence via Injectivity and Surjectivity
By step 1 and the definition of equality in $\mathbb{F}^n$:
1. An $n$-tuple $(x_1, \dots, x_n) \in \mathbb{F}^n$ solves the homogeneous system $\sum_{k=1}^n A_{j, k} x_k = 0_{\mathbb{F}}$ ($1 \le j \le n$) if and only if $T(x_1, \dots, x_n) = 0_{\mathbb{F}^n}$, that is, $(x_1, \dots, x_n) \in \operatorname{null} T$ in the [[Chapter 2 - Null Spaces and Ranges|null space]] of $T$. Therefore, the zero solution $x_1 = \dots = x_n = 0_{\mathbb{F}}$ is the unique solution to the homogeneous system if and only if $\operatorname{null} T = \{0_{\mathbb{F}^n}\}$, which by the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]] is equivalent to $T$ being injective.
2. For given $(c_1, \dots, c_n) \in \mathbb{F}^n$, an $n$-tuple $(x_1, \dots, x_n) \in \mathbb{F}^n$ solves the inhomogeneous system $\sum_{k=1}^n A_{j, k} x_k = c_j$ ($1 \le j \le n$) if and only if $T(x_1, \dots, x_n) = (c_1, \dots, c_n)$. Therefore, a solution exists for every $(c_1, \dots, c_n) \in \mathbb{F}^n$ if and only if $\operatorname{range} T = \mathbb{F}^n$, meaning $T$ is [[Chapter 2 - Null Spaces and Ranges|surjective]].

Because $\mathbb{F}^n$ is finite-dimensional and $T \in \mathcal{L}(\mathbb{F}^n, \mathbb{F}^n)$ maps between spaces of equal dimension $\dim \mathbb{F}^n = n$, the [[Proof of Equivalence of Invertibility Injectivity and Surjectivity on Equidimensional Spaces|equivalence of injectivity and surjectivity on equidimensional spaces]] establishes that $T$ is injective if and only if $T$ is surjective. In particular, whenever $T$ is surjective it is also injective, so for each $(c_1, \dots, c_n) \in \mathbb{F}^n$ the solution $(x_1, \dots, x_n) \in \mathbb{F}^n$ satisfying $T(x_1, \dots, x_n) = (c_1, \dots, c_n)$ is necessarily unique. Combining this equivalence with items 1 and 2 proves that condition (a) holds if and only if condition (b) holds.
$$\textbf{Q.E.D.}$$