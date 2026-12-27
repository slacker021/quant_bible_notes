---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $m, n \in \mathbb{N}$ ($m, n \ge 1$) be positive integers, let $\mathbb{F}^n$ and $\mathbb{F}^m$ be the [[Proof of Algebraic Properties of Fn|coordinate vector spaces]] over $\mathbb{F}$, and let $T \in \mathcal{L}(\mathbb{F}^n, \mathbb{F}^m)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. Taking $m = n = 2$ and $T(x_1, x_2) := (x_1 + x_2, x_1)$—which satisfies additivity and homogeneity by field axioms—gives coefficients $A_{1,1} = 1_{\mathbb{F}}$, $A_{1,2} = 1_{\mathbb{F}}$, $A_{2,1} = 1_{\mathbb{F}}$, and $A_{2,2} = 0_{\mathbb{F}}$ in $T(x_1, x_2) = (A_{1,1} x_1 + A_{1,2} x_2, A_{2,1} x_1 + A_{2,2} x_2)$, furnishing an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Evaluation on the Standard Basis of $\mathbb{F}^n$
Because $n \ge 1$, let $e_1, \dots, e_n$ denote the [[Chapter 2 - Bases|standard basis]] of $\mathbb{F}^n$, where for each $k \in \{1, \dots, n\}$, $e_k \in \mathbb{F}^n$ has $k$-th coordinate equal to $1_{\mathbb{F}}$ and all remaining coordinates equal to $0_{\mathbb{F}}$.

For each $k \in \{1, \dots, n\}$, the image vector $T e_k$ belongs to $\mathbb{F}^m$. By [[Proof of Algebraic Properties of Fn|definition of coordinate vector spaces]], $T e_k$ is an ordered $m$-tuple of scalars, so there exist scalars $A_{1,k}, A_{2,k}, \dots, A_{m,k} \in \mathbb{F}$ such that:
$$
\begin{gather}
T e_k = (A_{1,k}, A_{2,k}, \dots, A_{m,k}) \tag{1}
\end{gather}
$$
Repeating this for each $k \in \{1, \dots, n\}$ yields $mn$ scalars $A_{j,k} \in \mathbb{F}$ ($1 \le j \le m$, $1 \le k \le n$).

---
### Coordinate Expansion for Arbitrary Vectors
Let $(x_1, \dots, x_n) \in \mathbb{F}^n$ be arbitrary. By [[Proof of Algebraic Properties of Fn|coordinatewise scalar multiplication and coordinatewise vector addition]] in $\mathbb{F}^n$ (extended to sums of $n$ terms via [[Proof that Induction Works|induction]]), together with the multiplicative identity, zero multiplication, and additive identity properties in $\mathbb{F}$:
$$
\begin{gather}
(x_1, \dots, x_n) = \sum_{k=1}^n x_k e_k \tag{2}
\end{gather}
$$
(Notice that at the minimal boundary $n = 1$, step 2 reduces directly to $(x_1) = x_1 (1_{\mathbb{F}}) = x_1 e_1$.)

Applying $T$ to step 2 and invoking [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of linear combinations by linear maps]], followed by substituting step 1, produces:
$$
\begin{align}
T(x_1, \dots, x_n) &= T\left(\sum_{k=1}^n x_k e_k\right) \\[2mm]
&= \sum_{k=1}^n x_k (T e_k) \\[2mm]
&= \sum_{k=1}^n x_k (A_{1,k}, A_{2,k}, \dots, A_{m,k}) \tag{3}
\end{align}
$$
By [[Proof of Algebraic Properties of Fn|coordinatewise scalar multiplication and coordinatewise vector addition]] in $\mathbb{F}^m$ (extended to $n$-term sums via [[Proof that Induction Works|induction]]) and commutativity of multiplication in $\mathbb{F}$ ($x_k A_{j,k} = A_{j,k} x_k$), step 3 evaluates to:
$$
\begin{align}
T(x_1, \dots, x_n) &= \sum_{k=1}^n (A_{1,k} x_k, A_{2,k} x_k, \dots, A_{m,k} x_k) \\[2mm]
&= \left(\sum_{k=1}^n A_{1,k} x_k, \dots, \sum_{k=1}^n A_{m,k} x_k\right) \tag{4}
\end{align}
$$
Because $(x_1, \dots, x_n) \in \mathbb{F}^n$ is arbitrary, step 4 holds for every $(x_1, \dots, x_n) \in \mathbb{F}^n$.

---
### Uniqueness of the Scalars $A_{j,k}$
Suppose scalars $B_{j,k} \in \mathbb{F}$ ($1 \le j \le m$, $1 \le k \le n$) also satisfy step 4 for every $(x_1, \dots, x_n) \in \mathbb{F}^n$. For each $r \in \{1, \dots, n\}$, evaluating both representations at the standard basis vector $e_r \in \mathbb{F}^n$ yields:
$$
\begin{gather}
(A_{1,r}, \dots, A_{m,r}) = T e_r = (B_{1,r}, \dots, B_{m,r}) \tag{5}
\end{gather}
$$
Comparing corresponding coordinates in step 5 forces $A_{j,r} = B_{j,r}$ for every $j \in \{1, \dots, m\}$ and every $r \in \{1, \dots, n\}$, proving uniqueness.
$$\textbf{Q.E.D.}$$
