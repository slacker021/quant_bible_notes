---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with [[Chapter 1 - Scalar Fields and Coordinate Spaces|additive identity]] $0_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with $n := \dim V \ge 0$ and [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, let $S, T \in \mathcal{L}(V)$ be [[Chapter 4 - Diagonalizable Operators|diagonalizable linear operators]], and let $\mathcal{E} \subseteq \mathcal{L}(V)$ be an arbitrary (possibly empty or infinite) subset consisting of diagonalizable linear operators. Taking $V = \mathbb{F}^3$ over $\mathbb{F}$ as a [[Proof of Algebraic Properties of Fn|vector space]] with $S(x_1, x_2, x_3) := (x_1, 2x_2, 2x_3)$, $T(x_1, x_2, x_3) := (4x_1, 3x_2 + x_3, x_2 + 3x_3)$, and $\mathcal{E} := \{c_1 S + c_2 T : c_1, c_2 \in \mathbb{F}\}$—where in the basis $\big((1, 0, 0), (0, 1, 1), (0, 1, -1)\big)$ every operator $c_1 S + c_2 T$ has the diagonal matrix $\operatorname{diag}(c_1 + 4c_2, 2c_1 + 4c_2, 2c_1 + 2c_2)$ and every pair in $\mathcal{E}$ commutes—supplies an explicit non-degenerate witness satisfying both parts simultaneously.

---
### Boundary Cases ($\dim V = 0$ or $\mathcal{E} = \emptyset$)
1. **Zero-Dimensional Space ($\dim V = 0$):** Here $V = \{0_V\}$ has the [[Proof of Uniqueness of Basis Classification|empty basis]] $()$, with respect to which every operator on $V$ equals $0_{\mathcal{L}(\{0_V\})}$ and has the [[Chapter 4 - Diagonalizable Operators|empty $0$-by-$0$ diagonal matrix]], and every pair of operators on $\{0_V\}$ commutes unconditionally. Hence both sides of Part 1 and Part 2 hold simultaneously.
2. **Empty Family ($\dim V \ge 1$ and $\mathcal{E} = \emptyset$):** By the [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis in finite-dimensional vector spaces]], $V$ has a basis, with respect to which every operator in $\emptyset$ vacuously has a diagonal matrix; simultaneously, every pair of operators in $\emptyset$ commutes vacuously. Hence both sides of Part 2 hold.

Assume henceforth that $n := \dim V \ge 1$, and in Part 2 that $\mathcal{E} \neq \emptyset$.

---
### Preliminary Lemma (Finite-List Simultaneous Diagonalization)
First prove by induction on $r \ge 1$ that for every finite-dimensional nonzero vector space $U$ over $\mathbb{F}$ and every finite list $T_1, \dots, T_r \in \mathcal{L}(U)$ of pairwise commuting diagonalizable operators on $U$, there exists a basis of $U$ consisting of common eigenvectors of $T_1, \dots, T_r$:
- *Base Case ($r = 1$):* Because $T_1 \in \mathcal{L}(U)$ is diagonalizable, the [[Proof of Equivalent Geometric Characterizations of Diagonalizability|geometric characterizations of diagonalizability]] furnish a basis of $U$ consisting of eigenvectors of $T_1$.
- *Inductive Step ($r \ge 2$):* Assume the claim holds for every finite-dimensional nonzero space over $\mathbb{F}$ and every list of $r - 1$ pairwise commuting diagonalizable operators. Let $T_1, \dots, T_r \in \mathcal{L}(U)$ be pairwise commuting diagonalizable operators on $U$. Because $U$ is nonzero and $T_1$ is diagonalizable, $T_1$ has distinct eigenvalues $\lambda_1, \dots, \lambda_m \in \mathbb{F}$ ($m \ge 1$, by the [[Proof of Equivalent Geometric Characterizations of Diagonalizability|geometric characterizations of diagonalizability]]) such that:
$$
\begin{gather}
U = E(\lambda_1, T_1) \oplus E(\lambda_2, T_1) \oplus \cdots \oplus E(\lambda_m, T_1). \tag{1}
\end{gather}
  Fix an arbitrary index $k \in \{1, \dots, m\}$. Because $\lambda_k \in \sigma(T_1)$, $U_k := E(\lambda_k, T_1)$ is a nonzero subspace of $U$, hence [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|finite-dimensional]] with $\dim U_k \ge 1$. For every $j \in \{2, \dots, r\}$, $T_j$ commutes with $T_1$, so $U_k$ is [[Proof of Subspace Invariance under Commuting Operators|invariant under $T_j$]]. By the [[Proof of Canonical Invariant Subspaces of a Linear Operator|properties of canonical invariant subspaces]], the restrictions $T_2|_{U_k}, \dots, T_r|_{U_k}$ belong to $\mathcal{L}(U_k)$; by [[Proof of Restriction, Invariant Lattice, Quotient, and Dual Diagonalizability|restriction diagonalizability]], each $T_j|_{U_k}$ is diagonalizable on $U_k$; and for all $i, j \in \{2, \dots, r\}$ and $u \in U_k$:
$$
\begin{gather}
(T_i|_{U_k} T_j|_{U_k})u = T_i(T_j u) = (T_i T_j)u = (T_j T_i)u = T_j(T_i u) = (T_j|_{U_k} T_i|_{U_k})u, \tag{2}
\end{gather}
  so $T_2|_{U_k}, \dots, T_r|_{U_k}$ pairwise commute. By the inductive hypothesis applied to the $r - 1$ operators $T_2|_{U_k}, \dots, T_r|_{U_k}$ on $U_k$, there exists a basis $B_k$ of $U_k$ consisting of common eigenvectors of $T_2|_{U_k}, \dots, T_r|_{U_k}$—hence of $T_2, \dots, T_r$. Because every vector in $B_k$ is [[Proof of Elementary Characterizations of Linear Independence|nonzero]], belonging to $U_k \setminus \{0_U\} = E(\lambda_k, T_1) \setminus \{0_U\}$, every vector in $B_k$ is also an eigenvector of $T_1$ (with eigenvalue $\lambda_k$). By step 1 and the [[Proof of Concatenation of Bases for Direct Sums|concatenation of bases for direct sums]], the concatenated list $B$ formed from $B_1, \dots, B_m$ is a basis of $U$ consisting of common eigenvectors of $T_1, \dots, T_r$, closing the induction.

---
### Part 1 (Pairwise Case)
1. **Forward Direction ($\Longrightarrow$):** Suppose $S, T \in \mathcal{L}(V)$ have diagonal matrices $D_S := \mathcal{M}\big(S, (v_1, \dots, v_n)\big)$ and $D_T := \mathcal{M}\big(T, (v_1, \dots, v_n)\big)$ with respect to a common basis $v_1, \dots, v_n$ of $V$. Let $\alpha_1, \dots, \alpha_n \in \mathbb{F}$ and $\beta_1, \dots, \beta_n \in \mathbb{F}$ be the main diagonal entries of $D_S$ and $D_T$, respectively. By the [[Proof of Entry of a Matrix Product as Row-Times-Column|row-times-column formula for matrix products]] and the [[Chapter 4 - Diagonalizable Operators|definition of a diagonal matrix]], for all $j, k \in \{1, \dots, n\}$:
$$
\begin{gather}
(D_S D_T)_{j, k} = \sum_{r=1}^n (D_S)_{j, r} (D_T)_{r, k} = \begin{cases} \alpha_k \beta_k & \text{if } j = k, \\ 0_{\mathbb{F}} & \text{if } j \neq k, \end{cases} \qquad (D_T D_S)_{j, k} = \begin{cases} \beta_k \alpha_k & \text{if } j = k, \\ 0_{\mathbb{F}} & \text{if } j \neq k. \end{cases} \tag{3}
\end{gather}
   Because [[Chapter 1 - Scalar Fields and Coordinate Spaces|multiplication in $\mathbb{F}$ is commutative]], step 3 gives $D_S D_T = D_T D_S$. By the [[Proof of Matrix and Dual Equivalence of Commutativity|matrix equivalence of commutativity]], $S$ and $T$ commute ($ST = TS$).
2. **Reverse Direction ($\Longleftarrow$):** Suppose $S$ and $T$ are diagonalizable operators that commute. Applying the Preliminary Lemma with $U := V$ and $r := 2$ ($T_1 := S$, $T_2 := T$) produces a basis $(v_1, \dots, v_n)$ of $V$ consisting of common eigenvectors of $S$ and $T$. By the [[Proof of Equivalent Geometric Characterizations of Diagonalizability|geometric characterization of diagonalizability]], both $\mathcal{M}\big(S, (v_1, \dots, v_n)\big)$ and $\mathcal{M}\big(T, (v_1, \dots, v_n)\big)$ are diagonal.

---
### Part 2 (Arbitrary Family Case)
1. **Forward Direction ($\Longrightarrow$):** Suppose $V$ has a basis $(v_1, \dots, v_n)$ with respect to which every operator in $\mathcal{E}$ has a diagonal matrix. For every pair $S, T \in \mathcal{E}$, step 3 and the [[Proof of Matrix and Dual Equivalence of Commutativity|matrix equivalence of commutativity]] (exactly as in Part 1) show that $ST = TS$.
2. **Reverse Direction ($\Longleftarrow$):** Assume that every pair of operators in $\mathcal{E}$ commutes.
   - *Subcase $\mathcal{E} = \{0_{\mathcal{L}(V)}\}$:* Any [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|basis]] $(v_1, \dots, v_n)$ of $V$ gives $\mathcal{M}\big(0_{\mathcal{L}(V)}, (v_1, \dots, v_n)\big) = 0_{\mathbb{F}^{n, n}}$, which is diagonal.
   - *Subcase $\mathcal{E} \neq \{0_{\mathcal{L}(V)}\}$:* By the [[Proof of Dimension of the Space of Linear Maps|dimension formula for spaces of linear maps]], $\mathcal{L}(V)$ is finite-dimensional with $N := \dim \mathcal{L}(V) = n^2 \ge 1$. Because $\mathcal{E}$ contains at least one nonzero operator $T_1 \neq 0_{\mathcal{L}(V)}$, the one-element list $(T_1)$ is [[Proof of Elementary Characterizations of Linear Independence|linearly independent]] in $\mathcal{L}(V)$. Moreover, since [[Proof that Length of Linearly Independent List is at Most Length of Spanning List|no linearly independent list is longer than a spanning list]], every linearly independent list in $\mathcal{L}(V)$ has length at most $N$. Consequently, the nonempty set of positive integers
$$
\begin{gather}
\mathcal{K} := \{k \in \{1, \dots, N\} : \text{there exists a linearly independent list } (T_1, \dots, T_k) \text{ with } T_j \in \mathcal{E} \text{ for all } j\} \tag{4}
\end{gather}
$$
     attains a maximum $r := \max \mathcal{K} \in \{1, \dots, N\}$. Fix a linearly independent list $(T_1, \dots, T_r)$ with $T_1, \dots, T_r \in \mathcal{E}$. For any $T \in \mathcal{E}$, the extended list $(T_1, \dots, T_r, T)$ is linearly dependent in $\mathcal{L}(V)$: if $T = T_j$ for some $j \in \{1, \dots, r\}$, the list has a repeated vector and is [[Proof of Elementary Characterizations of Linear Independence|linearly dependent]], whereas if $T \notin \{T_1, \dots, T_r\}$, linear independence of $(T_1, \dots, T_r, T)$ would place $r + 1 \in \mathcal{K}$, contradicting $r = \max \mathcal{K}$ in step 4. Applying the [[Proof of the Linear Dependence Lemma|Linear Dependence Lemma]] to $(T_1, \dots, T_r, T)$ (where $(T_1, \dots, T_r)$ is linearly independent) guarantees that $T \in \operatorname{span}(T_1, \dots, T_r)$. Thus:
$$
\begin{gather}
\mathcal{E} \subseteq \operatorname{span}(T_1, \dots, T_r). \tag{5}
\end{gather}
     Because $T_1, \dots, T_r \in \mathcal{E}$ are pairwise commuting diagonalizable operators on $V$, the Preliminary Lemma furnishes a basis $(v_1, \dots, v_n)$ of $V$ consisting of common eigenvectors of $T_1, \dots, T_r$. Hence for every $j \in \{1, \dots, r\}$ and $i \in \{1, \dots, n\}$, there exists $\mu_{j, i} \in \mathbb{F}$ such that $T_j v_i = \mu_{j, i} v_i$. Now let $T \in \mathcal{E}$ be arbitrary. By step 5, there exist scalars $c_1, \dots, c_r \in \mathbb{F}$ such that $T = \sum_{j=1}^r c_j T_j$. For every $i \in \{1, \dots, n\}$:
$$
\begin{gather}
T v_i = \left(\sum_{j=1}^r c_j T_j\right)(v_i) = \sum_{j=1}^r c_j (T_j v_i) = \sum_{j=1}^r c_j \mu_{j, i} v_i = \left(\sum_{j=1}^r c_j \mu_{j, i}\right) v_i. \tag{6}
\end{gather}
     Because every basis vector $v_i$ is nonzero, step 6 shows that $(v_1, \dots, v_n)$ consists of eigenvectors of $T$ for every $T \in \mathcal{E}$. By the [[Proof of Equivalent Geometric Characterizations of Diagonalizability|geometric characterization of diagonalizability]], $\mathcal{M}\big(T, (v_1, \dots, v_n)\big)$ is diagonal for every $T \in \mathcal{E}$.
$$\textbf{Q.E.D.}$$
