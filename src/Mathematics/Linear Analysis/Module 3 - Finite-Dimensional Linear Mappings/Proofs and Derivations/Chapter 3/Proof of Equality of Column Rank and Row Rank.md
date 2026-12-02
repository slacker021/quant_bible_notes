---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $m$ and $n$ be positive integers ($m, n \ge 1$), and let $A \in \mathbb{F}^{m, n}$ be an $m$-by-$n$ matrix with entries in $\mathbb{F}$ ([[Chapter 3 - Matrices]]). By [[Proof of Vector Space Structure and Dimension of Matrix Spaces]], $\mathbb{F}^{m, 1}$, $\mathbb{F}^{1, n}$, $\mathbb{F}^{1, m}$, and $\mathbb{F}^{n, 1}$ are finite-dimensional vector spaces over $\mathbb{F}$, so the column rank $\dim \operatorname{span}(A_{\cdot, 1}, \dots, A_{\cdot, n})$ in $\mathbb{F}^{m, 1}$ and the row rank $\dim \operatorname{span}(A_{1, \cdot}, \dots, A_{m, \cdot})$ in $\mathbb{F}^{1, n}$ are well-defined nonnegative integers ([[Chapter 3 - Matrices]]). Taking $m = 2$, $n = 4$ over $\mathbb{F}$ with $A = \begin{pmatrix} 4 & 7 & 1 & 8 \\ 3 & 5 & 2 & 9 \end{pmatrix}$—for which neither of the first two columns in $\mathbb{F}^{2, 1}$ nor the two rows in $\mathbb{F}^{1, 4}$ is a scalar multiple of the other, yielding column rank $2$ and row rank $2$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($A = 0_{m, n}$)
Assume that $A = 0_{m, n}$. Then every column $A_{\cdot, k}$ ($1 \le k \le n$) equals $0_{m, 1}$, so $\operatorname{span}(A_{\cdot, 1}, \dots, A_{\cdot, n}) = \{0_{m, 1}\}$. Because the unique basis of $\{0_{m, 1}\}$ is the empty list $()$ of length $0$, the column rank of $A$ equals $0$. Likewise, every row $A_{j, \cdot}$ ($1 \le j \le m$) equals $0_{1, n}$, so $\operatorname{span}(A_{1, \cdot}, \dots, A_{m, \cdot}) = \{0_{1, n}\}$, which has dimension $0$. Thus when $A = 0_{m, n}$, both the column rank and the row rank of $A$ equal $0$.

---
### Upper Bound on Row Rank via Column-Row Factorization ($A \neq 0_{m, n}$)
Assume henceforth that $A \neq 0_{m, n}$. Then at least one entry $A_{j_0, k_0}$ is nonzero, so the column $A_{\cdot, k_0}$ is a nonzero vector in $\mathbb{F}^{m, 1}$. Consequently, the column space $U := \operatorname{span}(A_{\cdot, 1}, \dots, A_{\cdot, n}) \subseteq \mathbb{F}^{m, 1}$ is not $\{0_{m, 1}\}$, forcing its dimension $c := \dim U$ (the column rank of $A$) to satisfy $c \ge 1$.

Applying [[Proof of Column-Row Factorization]] to $A$ (whose hypothesis $c \ge 1$ is satisfied) yields matrices $C \in \mathbb{F}^{m, c}$ and $R \in \mathbb{F}^{c, n}$ such that:
$$
\begin{gather}
A = CR \tag{1}
\end{gather}
$$
Let $W := \operatorname{span}(A_{1, \cdot}, \dots, A_{m, \cdot}) \subseteq \mathbb{F}^{1, n}$ be the row space of $A$, and let $W_R := \operatorname{span}(R_{1, \cdot}, \dots, R_{c, \cdot}) \subseteq \mathbb{F}^{1, n}$ be the span of the $c$ rows of $R$. By Proposition 2 of [[Proof of Matrix Multiplication as Linear Combinations of Columns and Rows]] applied to step 1, each row $A_{j, \cdot} = (CR)_{j, \cdot}$ ($1 \le j \le m$) is a linear combination of the rows $R_{1, \cdot}, \dots, R_{c, \cdot}$ of $R$, placing $A_{j, \cdot} \in W_R$. Because $W_R$ is a subspace of $\mathbb{F}^{1, n}$ containing all generators of $W$, $W \subseteq W_R$.

Because $W_R$ is spanned by the list $R_{1, \cdot}, \dots, R_{c, \cdot}$ of length $c$, [[Proof that Every Spanning List Contains a Basis]] and [[Proof of Invariance of Basis Length]] imply $\dim W_R \le c$. Invoking [[Proof of Monotonicity of Subspace Dimension]] for the subspace inclusion $W \subseteq W_R$ inside the finite-dimensional space $\mathbb{F}^{1, n}$ yields:
$$
\begin{gather}
\text{row rank}(A) = \dim W \le \dim W_R \le c = \text{column rank}(A) \tag{2}
\end{gather}
$$
Note that step 2 holds for every nonzero matrix $B \in \mathbb{F}^{p, q}$ ($p, q \ge 1$).

---
### Symmetry via Transposition
Consider the transpose $A^{\mathrm{t}} \in \mathbb{F}^{n, m}$ ([[Chapter 3 - Matrices]]). By Proposition 1 of [[Proof of Algebraic Properties of Matrix Transposition]], $(A^{\mathrm{t}})^{\mathrm{t}} = A \neq 0_{m, n}$, so $A^{\mathrm{t}} \neq 0_{n, m}$, and the map $\Phi_1 : \mathbb{F}^{m, 1} \to \mathbb{F}^{1, m}$ defined by $\Phi_1(X) := X^{\mathrm{t}}$ is linear and satisfies $\Phi_1(X) = \Phi_1(Y) \implies X = (X^{\mathrm{t}})^{\mathrm{t}} = (Y^{\mathrm{t}})^{\mathrm{t}} = Y$, making $\Phi_1$ injective.

For each $k \in \{1, \dots, n\}$ and $j \in \{1, \dots, m\}$, $((A^{\mathrm{t}})_{k, \cdot})_{1, j} = (A^{\mathrm{t}})_{k, j} = A_{j, k} = ((A_{\cdot, k})^{\mathrm{t}})_{1, j}$, so $(A^{\mathrm{t}})_{k, \cdot} = \Phi_1(A_{\cdot, k})$. Let $u_1, \dots, u_c$ be a basis of $U = \operatorname{span}(A_{\cdot, 1}, \dots, A_{\cdot, n})$ ([[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]], [[Proof of Invariance of Basis Length]]).
1. Because $\Phi_1$ is injective and $u_1, \dots, u_c$ is linearly independent in $\mathbb{F}^{m, 1}$, Proposition 1 of [[Proof of Image Preservation of Linear Independence and Spanning Lists]] guarantees that $\Phi_1(u_1), \dots, \Phi_1(u_c)$ is linearly independent in $\mathbb{F}^{1, m}$.
2. Because each $u_r \in U$ is a linear combination of $A_{\cdot, 1}, \dots, A_{\cdot, n}$, linearity of $\Phi_1$ places each $\Phi_1(u_r)$ in $W_{A^{\mathrm{t}}} := \operatorname{span}((A^{\mathrm{t}})_{1, \cdot}, \dots, (A^{\mathrm{t}})_{n, \cdot})$. Conversely, any $y = \sum_{k=1}^n \alpha_k (A^{\mathrm{t}})_{k, \cdot} \in W_{A^{\mathrm{t}}}$ satisfies $y = \Phi_1\!\left(\sum_{k=1}^n \alpha_k A_{\cdot, k}\right)$; writing $\sum_{k=1}^n \alpha_k A_{\cdot, k} = \sum_{r=1}^c \beta_r u_r$ and applying $\Phi_1$ expresses $y = \sum_{r=1}^c \beta_r \Phi_1(u_r)$. Hence $\Phi_1(u_1), \dots, \Phi_1(u_c)$ spans $W_{A^{\mathrm{t}}}$.

Therefore $\Phi_1(u_1), \dots, \Phi_1(u_c)$ is a basis of $W_{A^{\mathrm{t}}}$ of length $c$, giving $\text{row rank}(A^{\mathrm{t}}) = c = \text{column rank}(A)$. Applying the exact same argument to $\Phi_2 : \mathbb{F}^{1, n} \to \mathbb{F}^{n, 1}$ ($\Phi_2(Y) := Y^{\mathrm{t}}$), where $(A^{\mathrm{t}})_{\cdot, j} = \Phi_2(A_{j, \cdot})$ for $1 \le j \le m$, yields $\text{column rank}(A^{\mathrm{t}}) = \text{row rank}(A)$.

Applying step 2 to the nonzero matrix $A^{\mathrm{t}} \in \mathbb{F}^{n, m}$ now yields:
$$
\begin{gather}
\text{column rank}(A) = \text{row rank}(A^{\mathrm{t}}) \le \text{column rank}(A^{\mathrm{t}}) = \text{row rank}(A) \tag{3}
\end{gather}
$$
Combining step 2 and step 3 gives $\text{column rank}(A) = \text{row rank}(A)$.
$$\textbf{Q.E.D.}$$