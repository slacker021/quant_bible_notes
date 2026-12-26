---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be an arbitrary vector space over $\mathbb{F}$ (not assumed finite-dimensional) with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, let $m \in \mathbb{N}$ be a positive integer, and let $V_1, \dots, V_m$ be finite-dimensional subspaces of $V$ (each having a well-defined nonnegative integer dimension by [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|basis existence]] and [[Proof of Invariance of Basis Length|invariance of basis length]]). Taking the infinite-dimensional [[Proof of Structure and Dimensionality of Polynomial Spaces|polynomial space]] $V = \mathcal{P}(\mathbb{F})$ over $\mathbb{F}$ with $m = 2$, $V_1 = \operatorname{span}(1, z)$, and $V_2 = \operatorname{span}(z, z^2)$ (yielding $V_1 + V_2 = \mathcal{P}_2(\mathbb{F})$ with $\dim(V_1 + V_2) = 3 < 2 + 2 = \dim V_1 + \dim V_2$), alongside $V_1' = \operatorname{span}(1, z)$ and $V_2' = \operatorname{span}(z^2)$ (yielding $V_1' \oplus V_2' = \mathcal{P}_2(\mathbb{F})$ with $\dim(V_1' + V_2') = 3 = 2 + 1$), supplies explicit non-degenerate witnesses satisfying all three propositions simultaneously inside an infinite-dimensional ambient space.

---
# Proposition 1
Define $E \subseteq \mathbb{N}$ to be the set of positive integers $k \in \mathbb{N}$ such that for every collection of $k$ finite-dimensional subspaces $U_1, \dots, U_k$ of $V$, the sum $U_1 + \cdots + U_k$ is a finite-dimensional subspace of $V$ satisfying:
$$
\begin{gather}
\dim(U_1 + \cdots + U_k) \le \sum_{j=1}^k \dim U_j \tag{1}
\end{gather}
$$

- **Base Case ($k = 1$):** For any single finite-dimensional subspace $U_1$ of $V$, the sum $U_1$ is a finite-dimensional subspace of $V$ by hypothesis and satisfies $\dim U_1 \le \dim U_1$ identically. Thus $1 \in E$.
- **Inductive Step:** Fix $k \in E$, and let $U_1, \dots, U_k, U_{k+1}$ be $k + 1$ finite-dimensional subspaces of $V$. Set $U := U_1 + \cdots + U_k$. Because $k \in E$, $U$ is a finite-dimensional subspace of $V$ satisfying:
$$
\begin{gather}
\dim U \le \sum_{j=1}^k \dim U_j \tag{2}
\end{gather}
$$
Set $W := U_1 + \cdots + U_{k+1}$. By definition of subspace addition and associativity of addition in $V$, every sum $u_1 + \cdots + u_k + u_{k+1}$ ($u_j \in U_j$) equals $(u_1 + \cdots + u_k) + u_{k+1} \in U + U_{k+1}$, and conversely every $u + u_{k+1}$ with $u \in U$ and $u_{k+1} \in U_{k+1}$ expands as $u_1 + \cdots + u_k + u_{k+1} \in W$; hence $W = U + U_{k+1}$. Because [[Proof that Sum of Subspaces is the Smallest Containing Subspace|the sum of subspaces is the smallest containing subspace]], $W$ is a subspace of $V$ containing both $U$ and $U_{k+1}$, so $U$ and $U_{k+1}$ are subspaces of $W$.

Next verify that $W$ is finite-dimensional. By [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|the existence of a basis in finite-dimensional vector spaces]], $U$ admits a basis $B_U$ of length $\dim U \ge 0$ and $U_{k+1}$ admits a basis $B'$ of length $\dim U_{k+1} \ge 0$. Form the concatenated list $L$ of length $\dim U + \dim U_{k+1}$ placing $B'$ immediately after $B_U$ (taking $L := ()$ if both bases are empty, $L := B'$ if $B_U = ()$, and $L := B_U$ if $B' = ()$). Because [[Proof that Span is the Smallest Containing Subspace|the span is the smallest containing subspace]], $\operatorname{span}(L)$ is a subspace of $W$ containing every entry of $B_U$ and $B'$; if $B_U = ()$ then $U = \{0_V\} \subseteq \operatorname{span}(L)$ by [[Proof of the Subspace Criterion|the subspace criterion]], and otherwise minimality of [[Proof that Span is the Smallest Containing Subspace|the span]] yields $U = \operatorname{span}(B_U) \subseteq \operatorname{span}(L)$, and identically $U_{k+1} \subseteq \operatorname{span}(L)$. By minimality of [[Proof that Sum of Subspaces is the Smallest Containing Subspace|the sum of subspaces]], $W = U + U_{k+1} \subseteq \operatorname{span}(L) \subseteq W$, so $\operatorname{span}(L) = W$, proving that $W$ is finite-dimensional.

Applying [[Proof of the Dimension Formula for the Sum of Two Subspaces|the dimension formula for the sum of two subspaces]] to $U$ and $U_{k+1}$ inside the finite-dimensional vector space $W = U + U_{k+1}$ yields:
$$
\begin{gather}
\dim W = \dim U + \dim U_{k+1} - \dim(U \cap U_{k+1}) \tag{3}
\end{gather}
$$
Because $U \cap U_{k+1}$ is a [[Proof of Arbitrary Intersections of Subspaces|subspace]] of $W$ and hence [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|finite-dimensional]], $\dim(U \cap U_{k+1}) \ge 0$. Combining step 3 with $\dim(U \cap U_{k+1}) \ge 0$ and step 2 produces:
$$
\begin{gather}
\dim(U_1 + \cdots + U_{k+1}) = \dim W \le \dim U + \dim U_{k+1} \le \sum_{j=1}^k \dim U_j + \dim U_{k+1} = \sum_{j=1}^{k+1} \dim U_j \tag{4}
\end{gather}
$$
Step 4 confirms that $U_1 + \cdots + U_{k+1}$ is finite-dimensional and satisfies step 1 at $k + 1$, placing $k + 1 \in E$.

By [[Proof that Induction Works|mathematical induction]], $E = \mathbb{N}$. Specializing $E = \mathbb{N}$ to $k = m$ and $U_j = V_j$ establishes that $V_1 + \cdots + V_m$ is finite-dimensional and satisfies $\dim(V_1 + \cdots + V_m) \le \sum_{j=1}^m \dim V_j$.

---
# Proposition 2
Set $W := V_1 + \cdots + V_m$ (which is a finite-dimensional subspace of $V$ by Proposition 1) and $N := \sum_{j=1}^m \dim V_j \ge 0$. First verify the boundary cases:
- **Boundary Case $m = 1$:** The sum consists of the single subspace $V_1$, so $\dim(V_1) = \dim V_1$ holds identically, and every $v \in V_1$ admits the unique $1$-term representation $v = v_1$ ($v_1 \in V_1$), so $V_1$ is always a direct sum. Both sides of the equivalence hold simultaneously.
- **Boundary Case $N = 0$:** Because each $\dim V_j \ge 0$, $N = 0$ holds if and only if $\dim V_j = 0$ for every $j \in \{1, \dots, m\}$, which by [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|basis existence]], [[Proof of Invariance of Basis Length|invariance of basis length]], [[Proof that Span is the Smallest Containing Subspace|the span's minimality]], and [[Proof of Uniqueness of Basis Classification|uniqueness of basis classification]] holds if and only if $V_j = \{0_V\}$ for every $j \in \{1, \dots, m\}$. Inducting on $r \in \{1, \dots, m\}$ via [[Proof that Induction Works|mathematical induction]] and [[Proof of Algebraic Properties of Subspace Addition|the identity $\{0_V\} + \{0_V\} = \{0_V\}$]] yields $W = \{0_V\}$, whence $\dim W = 0 = N$. Concurrently, because $V_j = \{0_V\}$ for every $j \in \{1, \dots, m\}$, the sole choice of vectors $v_1 \in V_1, \dots, v_m \in V_m$ satisfying $v_1 + \cdots + v_m = 0_V$ is $v_1 = \cdots = v_m = 0_V$, so $V_1 + \cdots + V_m$ is a direct sum by [[Proof of Zero-Representation Criterion for Direct Sums|the zero-representation criterion for direct sums]]. Thus both sides of the equivalence hold whenever $N = 0$.

Assume henceforth that $m \ge 2$ and $N \ge 1$. For each $j \in \{1, \dots, m\}$, [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|basis existence]] and [[Proof of Invariance of Basis Length|invariance of basis length]] furnish a basis $B_j$ of $V_j$ of length $n_j := \dim V_j \ge 0$ (written $v_{j,1}, \dots, v_{j,n_j}$ if $n_j \ge 1$, and $()$ if $n_j = 0$). Define $J := \{j \in \{1, \dots, m\} : n_j \ge 1\}$, which is non-empty because $N = \sum_{j=1}^m n_j \ge 1$. Let $B$ denote the concatenated list formed by placing the non-empty lists $B_j$ ($j \in J$) consecutively in increasing order of $j$, of total length $N = \sum_{j=1}^m \dim V_j \ge 1$.

### Forward Direction
Assume that $\dim(V_1 + \cdots + V_m) = \sum_{j=1}^m \dim V_j$, meaning $\dim W = N$.

Every entry of $B$ belongs to some $V_j \subseteq W$ because [[Proof that Sum of Subspaces is the Smallest Containing Subspace|the sum contains each summand]], so [[Proof that Span is the Smallest Containing Subspace|minimality of the span]] yields $\operatorname{span}(B) \subseteq W$. Moreover, $\operatorname{span}(B)$ is a subspace of $W$ satisfying:
- For every $j \notin J$, $n_j = 0$ forces $V_j = \{0_V\} \subseteq \operatorname{span}(B)$ by [[Proof of the Subspace Criterion|the subspace criterion]].
- For every $j \in J$, every entry of $B_j$ appears in $B$ and hence lies in $\operatorname{span}(B)$, so minimality of [[Proof that Span is the Smallest Containing Subspace|the span]] yields $V_j = \operatorname{span}(B_j) \subseteq \operatorname{span}(B)$.

Applying minimality of [[Proof that Sum of Subspaces is the Smallest Containing Subspace|the sum of subspaces]] gives $W = V_1 + \cdots + V_m \subseteq \operatorname{span}(B)$, proving $\operatorname{span}(B) = W$. Because $B$ is a spanning list of $W$ of length $N = \dim W$, [[Proof that a Spanning List of Full Dimension is a Basis|any spanning list of full dimension is a basis]], so $B$ is a basis of $W$, and in particular $B$ is linearly independent.

To verify that $V_1 + \cdots + V_m$ is a direct sum via [[Proof of Zero-Representation Criterion for Direct Sums|the zero-representation criterion]], suppose $u_1 \in V_1, \dots, u_m \in V_m$ satisfy:
$$
\begin{gather}
u_1 + \cdots + u_m = 0_V \tag{5}
\end{gather}
$$
For every $j \notin J$, $V_j = \{0_V\}$ forces $u_j = 0_V$. For every $j \in J$, because $u_j \in V_j = \operatorname{span}(B_j)$, there exist scalars $a_{j,1}, \dots, a_{j,n_j} \in \mathbb{F}$ such that $u_j = \sum_{k=1}^{n_j} a_{j,k} v_{j,k}$. Substituting these expansions into step 5 and discarding the $0_V$ terms for $j \notin J$ via commutativity, associativity, and the additive identity axiom yields:
$$
\begin{gather}
\sum_{j \in J} \left(\sum_{k=1}^{n_j} a_{j,k} v_{j,k}\right) = 0_V \tag{6}
\end{gather}
$$
Because $B$ is linearly independent in $W$ (and hence in $V$), step 6 forces $a_{j,k} = 0_{\mathbb{F}}$ for all $j \in J$ and $1 \le k \le n_j$. By [[Proof of Elementary Arithmetic Properties of Vector Spaces|scalar multiplication by zero]], $u_j = 0_V$ for every $j \in J$ as well. Hence $u_1 = \cdots = u_m = 0_V$, so [[Proof of Zero-Representation Criterion for Direct Sums|the zero-representation criterion]] establishes that $V_1 + \cdots + V_m$ is a direct sum.

### Converse Direction
Conversely, assume that $W = V_1 \oplus \cdots \oplus V_m$ is a direct sum. Because $V_1, \dots, V_m$ are subspaces of the vector space $W$ whose sum is the direct sum $W$, and $B_j$ is a basis of $V_j$ for each $j \in \{1, \dots, m\}$, [[Proof of Concatenation of Bases for Direct Sums|concatenation of bases for direct sums]] applied inside $W$ guarantees that the concatenated list $B$ of length $N = \sum_{j=1}^m \dim V_j$ is a basis of $W$. By [[Proof of Invariance of Basis Length|invariance of basis length]], $\dim W = N$, proving that $\dim(V_1 + \cdots + V_m) = \sum_{j=1}^m \dim V_j$.
---
# Proposition 3
Let $V_1$ and $V_2$ be finite-dimensional subspaces of $V$. Specializing Proposition 2 to $m = 2$ shows that $\dim(V_1 + V_2) = \dim V_1 + \dim V_2$ holds if and only if $V_1 + V_2$ is a direct sum $V_1 \oplus V_2$. By [[Proof of Intersection Criterion for Direct Sums of Two Subspaces|the intersection criterion for direct sums of two subspaces]], $V_1 + V_2$ is a direct sum if and only if $V_1 \cap V_2 = \{0_V\}$. Combining the two equivalences establishes that $\dim(V_1 + V_2) = \dim V_1 + \dim V_2$ if and only if $V_1 \cap V_2 = \{0_V\}$.
$$\textbf{Q.E.D.}$$