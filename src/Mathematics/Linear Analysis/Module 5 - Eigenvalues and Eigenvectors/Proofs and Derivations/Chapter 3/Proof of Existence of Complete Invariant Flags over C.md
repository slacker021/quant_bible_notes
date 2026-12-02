---
dg-publish: true
---
Let $V$ be a finite-dimensional vector space over $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with $n := \dim V \ge 1$ and additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = \mathbb{C}^2$ over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $T(z_1, z_2) := (-z_2, z_1)$—where $U_0 = \{0_{\mathbb{C}^2}\} \subsetneq U_1 = \operatorname{span}\big((1, -i)\big) \subsetneq U_2 = \mathbb{C}^2$ is a nested chain of $T$-invariant subspaces with $\dim U_k = k$ for $k = 0, 1, 2$—supplies an explicit non-degenerate witness satisfying both parts simultaneously.

---
### Construction of the Invariant Flag from an Upper-Triangularizing Basis
By Part 1 of [[Proof of Complex Upper- and Lower-Triangularizability]], there exists a basis $v_1, \dots, v_n$ of $V$ with respect to which $\mathcal{M}\big(T, (v_1, \dots, v_n)\big)$ is upper triangular. Define the subspaces $U_0, U_1, \dots, U_n$ of $V$ by:
$$
\begin{gather}
U_0 := \{0_V\}, \qquad U_k := \operatorname{span}(v_1, \dots, v_k) \quad \text{for each } k \in \{1, \dots, n\}. \tag{1}
\end{gather}

1. **$T$-Invariance:** The subspace $U_0 = \{0_V\}$ is invariant under $T$ by item 2 of [[Proof of Canonical Invariant Subspaces of a Linear Operator]]. For each $k \in \{1, \dots, n\}$, $U_k = \operatorname{span}(v_1, \dots, v_k)$ is invariant under $T$ by [[Proof of Equivalent Flag Conditions for Upper-Triangular Matrices]].
2. **Exact Dimensions:** First, $\dim U_0 = 0$ by [[Chapter 3 - Dimension]]. For each $k \in \{1, \dots, n\}$, because $v_1, \dots, v_n$ is linearly independent in $V$, the sublist $v_1, \dots, v_k$ is linearly independent ([[Chapter 1 - Span and Linear Independence]]) and spans $U_k$ by step 1. Hence $v_1, \dots, v_k$ is a basis of $U_k$ ([[Chapter 2 - Bases]]), which implies:
$$
\begin{gather}
\dim U_k = k \qquad \text{for every } k \in \{0, 1, \dots, n\}. \tag{2}
\end{gather}
   In particular, for every $k \in \{1, \dots, n\}$, $U_k$ is a $T$-invariant subspace of $V$ of dimension $k$, establishing Part 1.
3. **Strict Nesting:** Because $U_1$ is a subspace of $V$, $U_0 = \{0_V\} \subseteq U_1$, and for each $k \in \{2, \dots, n\}$, monotonicity of span ([[Chapter 1 - Span and Linear Independence]]) gives $U_{k-1} \subseteq U_k$. Moreover, $U_n = \operatorname{span}(v_1, \dots, v_n) = V$ because $v_1, \dots, v_n$ is a basis of $V$. Because $\dim U_{k-1} = k - 1 < k = \dim U_k$ by step 2, every inclusion $U_{k-1} \subsetneq U_k$ ($1 \le k \le n$) is strict ([[Chapter 3 - Dimension]]). Hence:
$$
\begin{gather}
\{0_V\} = U_0 \subsetneq U_1 \subsetneq U_2 \subsetneq \cdots \subsetneq U_n = V \tag{3}
\end{gather}
   is a complete $T$-invariant flag satisfying step 2, establishing Part 2.
$$\textbf{Q.E.D.}$$