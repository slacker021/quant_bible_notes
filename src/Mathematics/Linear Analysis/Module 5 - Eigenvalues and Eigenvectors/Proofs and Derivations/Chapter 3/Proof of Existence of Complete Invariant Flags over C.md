---
dg-publish: true
---
Let $V$ be a [[Chapter 1 - Scalar Fields and Coordinate Spaces|finite-dimensional vector space over $\mathbb{C}$]] with $n := \dim V \ge 1$ and [[Proof of Uniqueness of Additive Identity and Inverses|additive identity]] $0_V \in V$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator on $V$]]. Taking $V = \mathbb{C}^2$ [[Proof of Algebraic Properties of Fn|over $\mathbb{C}$]] with $T(z_1, z_2) := (-z_2, z_1)$—where $U_0 = \{0_{\mathbb{C}^2}\} \subsetneq U_1 = \operatorname{span}\big((1, -i)\big) \subsetneq U_2 = \mathbb{C}^2$ is a nested chain of $T$-invariant subspaces with $\dim U_k = k$ for $k = 0, 1, 2$—supplies an explicit non-degenerate witness satisfying both parts simultaneously.

---
### Construction of the Invariant Flag from an Upper-Triangularizing Basis
By [[Proof of Complex Upper- and Lower-Triangularizability|complex upper-triangularizability]], there exists a basis $v_1, \dots, v_n$ of $V$ with respect to which $\mathcal{M}\big(T, (v_1, \dots, v_n)\big)$ is upper triangular. Define the subspaces $U_0, U_1, \dots, U_n$ of $V$ by:
$$
\begin{gather}
U_0 := \{0_V\}, \qquad U_k := \operatorname{span}(v_1, \dots, v_k) \quad \text{for each } k \in \{1, \dots, n\}. \tag{1}
\end{gather}

1. **$T$-Invariance:** The subspace $U_0 = \{0_V\}$ is [[Proof of Canonical Invariant Subspaces of a Linear Operator|invariant under $T$]]. For each $k \in \{1, \dots, n\}$, $U_k = \operatorname{span}(v_1, \dots, v_k)$ is [[Proof of Equivalent Flag Conditions for Upper-Triangular Matrices|invariant under $T$]] by the upper-triangularity of $\mathcal{M}\big(T, (v_1, \dots, v_n)\big)$.
2. **Exact Dimensions:** First, [[Chapter 3 - Dimension|$\dim U_0 = 0$]]. For each $k \in \{1, \dots, n\}$, because $v_1, \dots, v_n$ is linearly independent in $V$, the sublist $v_1, \dots, v_k$ is [[Chapter 1 - Span and Linear Independence|linearly independent]] and spans $U_k$ by step 1. Hence $v_1, \dots, v_k$ is a [[Chapter 2 - Bases|basis of $U_k$]], which implies:
$$
\begin{gather}
\dim U_k = k \qquad \text{for every } k \in \{0, 1, \dots, n\}. \tag{2}
\end{gather}
   In particular, for every $k \in \{1, \dots, n\}$, $U_k$ is a $T$-invariant subspace of $V$ of dimension $k$, establishing Part 1.
3. **Strict Nesting:** Because $U_1$ is a subspace of $V$, $U_0 = \{0_V\} \subseteq U_1$, and for each $k \in \{2, \dots, n\}$, [[Chapter 1 - Span and Linear Independence|monotonicity of span]] gives $U_{k-1} \subseteq U_k$. Moreover, $U_n = \operatorname{span}(v_1, \dots, v_n) = V$ because $v_1, \dots, v_n$ is a basis of $V$. Because $\dim U_{k-1} = k - 1 < k = \dim U_k$ by step 2, every inclusion $U_{k-1} \subsetneq U_k$ ($1 \le k \le n$) is [[Chapter 3 - Dimension|strict]]. Hence:
$$
\begin{gather}
\{0_V\} = U_0 \subsetneq U_1 \subsetneq U_2 \subsetneq \cdots \subsetneq U_n = V \tag{3}
\end{gather}
   is a complete $T$-invariant flag satisfying step 2, establishing Part 2.
$$\textbf{Q.E.D.}$$