---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with $n := \dim V \ge 1$ and [[Proof of Uniqueness of Additive Identity and Inverses|additive identity]] $0_V \in V$, let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$, let $v_1, \dots, v_n$ be a [[Chapter 2 - Bases|basis]] of $V$, and set $A := \mathcal{M}\big(T, (v_1, \dots, v_n)\big) \in \mathbb{F}^{n, n}$ as the [[Chapter 3 - Matrices|matrix]] of $T$ with respect to $(v_1, \dots, v_n)$ (cf. [[Chapter 3 - Upper-Triangular Matrices|upper-triangular matrices]]). Taking the [[Proof of Algebraic Properties of Fn|coordinate space]] $V = \mathbb{F}^2$ over $\mathbb{F}$ with the standard basis $(e_1, e_2)$ and $T(x_1, x_2) := (2x_1 + 3x_2, 5x_2)$—where $A = \begin{pmatrix} 2 & 3 \\ 0_{\mathbb{F}} & 5 \end{pmatrix}$ is upper triangular, $\operatorname{span}(e_1)$ and $\operatorname{span}(e_1, e_2)$ are $T$-invariant, and $Te_1 = 2e_1 \in \operatorname{span}(e_1)$ while $Te_2 = 3e_1 + 5e_2 \in \operatorname{span}(e_1, e_2)$—supplies an explicit non-degenerate witness satisfying all three conditions simultaneously.

---
### Implication (a) $\implies$ (b)
Assume $A$ is [[Chapter 3 - Upper-Triangular Matrices|upper triangular]], so $A_{j, r} = 0_{\mathbb{F}}$ whenever $1 \le r < j \le n$. Fix an arbitrary index $k \in \{1, \dots, n\}$. For any index $j \in \{1, \dots, k\}$, the definition of $A = \mathcal{M}\big(T, (v_1, \dots, v_n)\big)$ gives:
$$
\begin{gather}
T v_j = \sum_{r=1}^n A_{r, j} v_r = \sum_{r=1}^j A_{r, j} v_r + \sum_{r=j+1}^n 0_{\mathbb{F}} v_r = \sum_{r=1}^j A_{r, j} v_r \in \operatorname{span}(v_1, \dots, v_j). \tag{1}
\end{gather}
Because $j \le k$, [[Chapter 1 - Span and Linear Independence|monotonicity of span]] gives $\operatorname{span}(v_1, \dots, v_j) \subseteq \operatorname{span}(v_1, \dots, v_k)$, so step 1 places $T v_j \in \operatorname{span}(v_1, \dots, v_k)$ for every $j \in \{1, \dots, k\}$.

Now let $u \in \operatorname{span}(v_1, \dots, v_k)$ be arbitrary. Then there exist scalars $c_1, \dots, c_k \in \mathbb{F}$ such that $u = \sum_{j=1}^k c_j v_j$. By [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linearity of $T$ on linear combinations]], we obtain:
$$
\begin{gather}
T u = T\!\left(\sum_{j=1}^k c_j v_j\right) = \sum_{j=1}^k c_j (T v_j). \tag{2}
\end{gather}
Because [[Chapter 1 - Span and Linear Independence|the span]] $\operatorname{span}(v_1, \dots, v_k)$ is a [[Chapter 3 - Subspaces, Sums, and Direct Sums|subspace]] of $V$ containing each vector $T v_j$ ($1 \le j \le k$), step 2 places $T u \in \operatorname{span}(v_1, \dots, v_k)$. Hence $\operatorname{span}(v_1, \dots, v_k)$ is invariant under $T$ for every $k \in \{1, \dots, n\}$.

---
### Implication (b) $\implies$ (c)
Assume $\operatorname{span}(v_1, \dots, v_k)$ is invariant under $T$ for every $k \in \{1, \dots, n\}$. For each $k \in \{1, \dots, n\}$, $v_k = 0_{\mathbb{F}} v_1 + \cdots + 0_{\mathbb{F}} v_{k-1} + 1_{\mathbb{F}} v_k \in \operatorname{span}(v_1, \dots, v_k)$, so $T$-invariance of $\operatorname{span}(v_1, \dots, v_k)$ directly yields $T v_k \in \operatorname{span}(v_1, \dots, v_k)$.

---
### Implication (c) $\implies$ (a)
Assume $T v_k \in \operatorname{span}(v_1, \dots, v_k)$ for every $k \in \{1, \dots, n\}$. Fix an arbitrary column index $k \in \{1, \dots, n\}$. Then there exist scalars $c_1, \dots, c_k \in \mathbb{F}$ such that:
$$
\begin{gather}
T v_k = \sum_{j=1}^k c_j v_j = \sum_{j=1}^k c_j v_j + \sum_{j=k+1}^n 0_{\mathbb{F}} v_j. \tag{3}
\end{gather}
On the other hand, by definition of $A = \mathcal{M}\big(T, (v_1, \dots, v_n)\big)$:
$$
\begin{gather}
T v_k = \sum_{j=1}^n A_{j, k} v_j. \tag{4}
\end{gather}
Because $v_1, \dots, v_n$ is a basis of $V$, [[Chapter 2 - Bases|unique representation of vectors in a basis]] applied to step 3 and step 4 forces $A_{j, k} = 0_{\mathbb{F}}$ for all $j \in \{k+1, \dots, n\}$. Because $k \in \{1, \dots, n\}$ was arbitrary, $A_{j, k} = 0_{\mathbb{F}}$ whenever $1 \le k < j \le n$, proving that $A$ is upper triangular.

Combining (a) $\implies$ (b) $\implies$ (c) $\implies$ (a) establishes the equivalence of all three conditions.
$$\textbf{Q.E.D.}$$