---
dg-publish: true
---
Let $V$ be a finite-dimensional nonzero [[Chapter 1 - Scalar Fields and Coordinate Spaces|complex vector space]] with $n := \dim V \ge 1$ and [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, let $S, T \in \mathcal{L}(V)$ be commuting [[Chapter 1 - Vector Space of Linear Maps|linear operators]] ($ST = TS$), and let $\mathcal{E} \subseteq \mathcal{L}(V)$ be an arbitrary (possibly empty or infinite) pairwise commuting subset of $\mathcal{L}(V)$. Taking $V = \mathbb{C}^2$ over [[Proof of Algebraic Properties of Fn|$\mathbb{C}$]] with $S(z_1, z_2) := (z_1 + z_2, z_2)$, $T(z_1, z_2) := (3z_1 + 2z_2, 3z_2)$, and $\mathcal{E} := \{c_1 S + c_2 T : c_1, c_2 \in \mathbb{C}\}$—where $v := (1, 0_{\mathbb{C}}) \neq 0_{\mathbb{C}^2}$ satisfies $Sv = 1 \cdot v$, $Tv = 3v$, and $(c_1 S + c_2 T)v = (c_1 + 3c_2)v$ for every operator in $\mathcal{E}$—supplies an explicit non-degenerate witness (even with non-diagonalizable commuting operators) satisfying both parts simultaneously.

---
### Preliminary Lemma (Finite-List Common Eigenvector over $\mathbb{C}$)
Prove first by induction on $r \ge 1$ that for every finite-dimensional nonzero complex vector space $U$ ($\dim U \ge 1$) and every finite list $T_1, \dots, T_r \in \mathcal{L}(U)$ of pairwise commuting operators on $U$, there exists a vector $v \in U \setminus \{0_U\}$ that is an eigenvector of $T_j$ for every $j \in \{1, \dots, r\}$:
- *Base Case ($r = 1$):* Because $U$ is a finite-dimensional nonzero complex vector space, $T_1$ [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces|has an eigenvalue]] $\lambda_1 \in \mathbb{C}$, hence an eigenvector $v \in U \setminus \{0_U\}$.
- *Inductive Step ($r \ge 2$):* Assume the claim holds for every finite-dimensional nonzero complex vector space and every list of $r - 1$ pairwise commuting operators. Let $T_1, \dots, T_r \in \mathcal{L}(U)$ pairwise commute. Again, $T_1$ [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces|has an eigenvalue]] $\lambda \in \mathbb{C}$, so the [[Chapter 4 - Diagonalizable Operators|eigenspace]] $W := E(\lambda, T_1) \subseteq U$ satisfies $W \neq \{0_U\}$. As a subspace of a finite-dimensional space, $W$ is [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|finite-dimensional]] with $\dim W \ge 1$. For every $j \in \{2, \dots, r\}$, $T_j$ commutes with $T_1$, so $W$ is [[Proof of Subspace Invariance under Commuting Operators|invariant under $T_j$]]. Consequently, the [[Proof of Canonical Invariant Subspaces of a Linear Operator|restrictions]] $T_2|_W, \dots, T_r|_W$ belong to $\mathcal{L}(W)$, and for all $i, j \in \{2, \dots, r\}$ and $w \in W$:
$$
\begin{gather}
(T_i|_W T_j|_W)w = T_i(T_j w) = (T_i T_j)w = (T_j T_i)w = T_j(T_i w) = (T_j|_W T_i|_W)w, \tag{1}
\end{gather}
  so $T_2|_W, \dots, T_r|_W$ pairwise commute on $W$. By the inductive hypothesis applied to $T_2|_W, \dots, T_r|_W \in \mathcal{L}(W)$, there exists $v \in W \setminus \{0_U\}$ that is an eigenvector of $T_j|_W$—and hence of $T_j$—for every $j \in \{2, \dots, r\}$. Because $v \in W \setminus \{0_U\} = E(\lambda, T_1) \setminus \{0_U\}$, $v$ also satisfies $T_1 v = \lambda v$ and is therefore a common eigenvector of $T_1, \dots, T_r$, closing the induction.

---
### Part 1 (Pairwise Case)
Let $S, T \in \mathcal{L}(V)$ commute. Applying the Preliminary Lemma with $U := V$ and $r := 2$ ($T_1 := S$, $T_2 := T$) directly yields $v \in V \setminus \{0_V\}$ and scalars $\alpha, \beta \in \mathbb{C}$ such that $Sv = \alpha v$ and $Tv = \beta v$.

---
### Part 2 (Arbitrary Family Case)
Let $\mathcal{E} \subseteq \mathcal{L}(V)$ be a pairwise commuting subset.
1. **Boundary Cases ($\mathcal{E} = \emptyset$ or $\mathcal{E} = \{0_{\mathcal{L}(V)}\}$):** Because $\dim V \ge 1$, $V$ [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|has a basis]] of [[Proof of Elementary Characterizations of Linear Independence|nonzero vectors]], so $V \setminus \{0_V\}$ is nonempty. Choose any $v \in V \setminus \{0_V\}$. If $\mathcal{E} = \emptyset$, $v$ is vacuously an eigenvector of every operator in $\mathcal{E}$; if $\mathcal{E} = \{0_{\mathcal{L}(V)}\}$, then $0_{\mathcal{L}(V)} v = 0_V = 0_{\mathbb{C}} v$, so $v$ is an eigenvector of $0_{\mathcal{L}(V)}$.
2. **General Case ($\mathcal{E}$ contains a nonzero operator):** Since $V$ is finite-dimensional, $\mathcal{L}(V)$ is [[Proof of Dimension of the Space of Linear Maps|finite-dimensional]] with $N := \dim \mathcal{L}(V) = n^2 \ge 1$. Because $\mathcal{E}$ contains a nonzero operator $T_1 \neq 0_{\mathcal{L}(V)}$, the length-$1$ list $(T_1)$ is [[Proof of Elementary Characterizations of Linear Independence|linearly independent]] in $\mathcal{L}(V)$, and every linearly independent list in $\mathcal{L}(V)$ has [[Proof that Length of Linearly Independent List is at Most Length of Spanning List|length at most $N$]]. Hence the nonempty set
$$
\begin{gather}
\mathcal{K} := \{k \in \{1, \dots, N\} : \text{there exists a linearly independent list } (T_1, \dots, T_k) \text{ with } T_j \in \mathcal{E} \text{ for all } j\} \tag{2}
\end{gather}
$$
   has a maximum $r := \max \mathcal{K} \in \{1, \dots, N\}$. Fix a linearly independent list $(T_1, \dots, T_r)$ with $T_1, \dots, T_r \in \mathcal{E}$. For every $T \in \mathcal{E}$, the list $(T_1, \dots, T_r, T)$ is linearly dependent (either $T = T_j$ for some $j$, giving a [[Proof of Elementary Characterizations of Linear Independence|repeated entry]], or $T \notin \{T_1, \dots, T_r\}$, where independence would contradict $r = \max \mathcal{K}$ in step 2). By the [[Proof of the Linear Dependence Lemma|Linear Dependence Lemma]], $T \in \operatorname{span}(T_1, \dots, T_r)$, so:
$$
\begin{gather}
\mathcal{E} \subseteq \operatorname{span}(T_1, \dots, T_r). \tag{3}
\end{gather}
   Because $T_1, \dots, T_r \in \mathcal{E}$ pairwise commute on the finite-dimensional nonzero complex space $V$, the Preliminary Lemma furnishes a vector $v \in V \setminus \{0_V\}$ and scalars $\mu_1, \dots, \mu_r \in \mathbb{C}$ such that $T_j v = \mu_j v$ for each $j \in \{1, \dots, r\}$. For any $T \in \mathcal{E}$, step 3 provides scalars $c_1, \dots, c_r \in \mathbb{C}$ with $T = \sum_{j=1}^r c_j T_j$, whence:
$$
\begin{gather}
T v = \left(\sum_{j=1}^r c_j T_j\right)(v) = \sum_{j=1}^r c_j (T_j v) = \sum_{j=1}^r c_j \mu_j v = \left(\sum_{j=1}^r c_j \mu_j\right) v. \tag{4}
\end{gather}
   Because $v \neq 0_V$, step 4 establishes that $v$ is an eigenvector of every $T \in \mathcal{E}$.
$$\textbf{Q.E.D.}$$
