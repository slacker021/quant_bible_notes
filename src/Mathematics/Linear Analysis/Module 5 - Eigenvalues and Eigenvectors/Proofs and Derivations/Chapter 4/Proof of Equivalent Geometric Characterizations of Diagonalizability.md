---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with $n := \dim V \ge 0$ and [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ with its [[Proof of Algebraic Properties of Fn|standard vector space structure]] and $T(x, y) := (x + 2y, 3x + 2y)$—which has distinct eigenvalues $4$ and $-1$, eigenbasis $\big((2, 3), (1, -1)\big)$, direct-sum decomposition $\mathbb{F}^2 = E(4, T) \oplus E(-1, T)$, and dimension sum $\dim E(4, T) + \dim E(-1, T) = 1 + 1 = 2 = \dim \mathbb{F}^2$—supplies an explicit non-degenerate witness satisfying all four conditions simultaneously.

---
### Boundary Cases ($\dim V = 0$ or $\sigma(T) = \emptyset$)
1. **Zero-Dimensional Space ($\dim V = 0$):** Here $V = \{0_V\}$ has the empty basis $()$, with respect to which $T = 0_{\mathcal{L}(\{0_V\})}$ has the vacuously [[Chapter 4 - Diagonalizable Operators|diagonal]] empty $0$-by-$0$ matrix. Thus (a) holds, and the empty list $()$ is vacuously a basis of $V$ consisting of eigenvectors of $T$, so (b) holds. Moreover, $\sigma(T) = \emptyset$, so the empty direct sum in (c) equals $\{0_V\} = V$ and the empty dimension sum in (d) equals $0 = \dim V$. Hence all four conditions (a), (b), (c), and (d) hold simultaneously.
2. **No Eigenvalues ($\dim V \ge 1$ and $\sigma(T) = \emptyset$, possible when $\mathbb{F} = \mathbb{R}$):**
   - Condition (a) fails: if $T$ had a diagonal matrix $A$ with respect to a basis $v_1, \dots, v_n$ ($n \ge 1$), then $T v_1 = A_{1, 1} v_1$ with $v_1 \neq 0_V$ would place $A_{1, 1} \in \sigma(T)$, contradicting $\sigma(T) = \emptyset$.
   - Condition (b) fails: any basis of length $n \ge 1$ has a first vector $v_1 \neq 0_V$; if $v_1$ were an eigenvector of $T$, then $\sigma(T) \neq \emptyset$.
   - Condition (c) fails: the empty sum over $\sigma(T) = \emptyset$ is $\{0_V\} \neq V$ (since $\dim V \ge 1$).
   - Condition (d) fails: the empty sum of dimensions is $0 \neq \dim V \ge 1$.
   Hence all four conditions (a), (b), (c), and (d) fail simultaneously.

Assume henceforth that $n := \dim V \ge 1$ and that $T$ has $m \ge 1$ distinct eigenvalues $\lambda_1, \dots, \lambda_m \in \mathbb{F}$ (note $\sigma(T)$ is finite with $1 \le m \le n$ by the [[Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues|finite-dimensional upper bound on distinct eigenvalues]]).

---
### Equivalence of (a) and (b)
Let $v_1, \dots, v_n$ be any basis of $V$. By [[Chapter 3 - Upper-Triangular Matrices|Matrix of a Linear Operator]] and [[Chapter 4 - Diagonalizable Operators|Diagonal Matrix and Diagonalizable Operator]], the matrix $A := \mathcal{M}\big(T, (v_1, \dots, v_n)\big) \in \mathbb{F}^{n, n}$ is diagonal if and only if $A_{j, k} = 0_{\mathbb{F}}$ whenever $j \neq k$, which holds if and only if for every $k \in \{1, \dots, n\}$:
$$
\begin{gather}
T v_k = \sum_{j=1}^n A_{j, k} v_j = A_{k, k} v_k. \tag{1}
\end{gather}
$$
Because every basis vector $v_k$ is [[Proof of Elementary Characterizations of Linear Independence|nonzero]], step 1 holds for every $k \in \{1, \dots, n\}$ if and only if every $v_k$ is an eigenvector of $T$ (with eigenvalue $A_{k, k}$). Quantifying over all bases of $V$ shows that (a) holds if and only if (b) holds.

---
### Implication (b) $\implies$ (c)
Assume (b) holds, and let $v_1, \dots, v_n$ be a basis of $V$ consisting of eigenvectors of $T$. For each $j \in \{1, \dots, n\}$, there exists $k \in \{1, \dots, m\}$ such that $T v_j = \lambda_k v_j$, placing $v_j \in E(\lambda_k, T) \subseteq E(\lambda_1, T) + \cdots + E(\lambda_m, T)$ since the [[Proof that Sum of Subspaces is the Smallest Containing Subspace|sum of subspaces contains each summand]]. Because $E(\lambda_1, T) + \cdots + E(\lambda_m, T)$ is a subspace of $V$ containing $v_1, \dots, v_n$, minimality of the [[Proof that Span is the Smallest Containing Subspace|span]] yields:
$$
\begin{gather}
V = \operatorname{span}(v_1, \dots, v_n) \subseteq E(\lambda_1, T) + \cdots + E(\lambda_m, T) \subseteq V. \tag{2}
\end{gather}
$$
By Part 1 of the [[Proof of Direct Sum of Eigenspaces and Geometric Multiplicity Bound|direct sum of eigenspaces]] result, the sum $E(\lambda_1, T) + \cdots + E(\lambda_m, T)$ is a direct sum. Combining this with step 2 proves $V = E(\lambda_1, T) \oplus \cdots \oplus E(\lambda_m, T)$, which is (c).

---
### Implication (c) $\implies$ (d)
Assume (c) holds, so $V = E(\lambda_1, T) \oplus \cdots \oplus E(\lambda_m, T)$. By the [[Proof of Subadditivity of Dimension and Direct-Sum Equality Criterion|direct-sum dimension equality]], the dimension of a direct sum of finite-dimensional subspaces equals the sum of their dimensions:
$$
\begin{gather}
\dim V = \dim\big(E(\lambda_1, T) \oplus \cdots \oplus E(\lambda_m, T)\big) = \sum_{k=1}^m \dim E(\lambda_k, T), \tag{3}
\end{gather}
$$
establishing (d).

---
### Implication (d) $\implies$ (b)
Assume (d) holds, so $\dim V = \sum_{k=1}^m \dim E(\lambda_k, T)$. Set $W := E(\lambda_1, T) + \cdots + E(\lambda_m, T)$. By Part 1 of the [[Proof of Direct Sum of Eigenspaces and Geometric Multiplicity Bound|direct sum of eigenspaces]] result, $W = E(\lambda_1, T) \oplus \cdots \oplus E(\lambda_m, T)$ is a direct sum. Applying the [[Proof of Subadditivity of Dimension and Direct-Sum Equality Criterion|direct-sum dimension equality]] yields:
$$
\begin{gather}
\dim W = \sum_{k=1}^m \dim E(\lambda_k, T) = \dim V. \tag{4}
\end{gather}
$$
Because $W$ is a subspace of $V$ with $\dim W = \dim V$ by step 4, [[Proof that a Subspace of Full Dimension Equals the Ambient Space|full-dimension subspace equality]] forces $W = V$, that is, $V = E(\lambda_1, T) \oplus \cdots \oplus E(\lambda_m, T)$. For each $k \in \{1, \dots, m\}$, $\lambda_k \in \sigma(T)$ implies $E(\lambda_k, T) \neq \{0_V\}$, so [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|basis existence]] furnishes a nonempty basis $B_k$ of $E(\lambda_k, T)$. By [[Proof of Concatenation of Bases for Direct Sums|concatenation of bases for direct sums]], the concatenated list $B$ formed from $B_1, \dots, B_m$ is a basis of $V$. Every vector in each $B_k$ is [[Proof of Elementary Characterizations of Linear Independence|nonzero]] and belongs to $E(\lambda_k, T)$, hence is an eigenvector of $T$. Thus $B$ is a basis of $V$ consisting of eigenvectors of $T$, proving (b).

Since $(a) \iff (b)$ and $(b) \implies (c) \implies (d) \implies (b)$, all four conditions are equivalent.
$$\textbf{Q.E.D.}$$