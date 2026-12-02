---
dg-publish: true
---
Let $V$ be a finite-dimensional vector space over the complex field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), and let $T \in \mathcal{L}(V)$ be an invertible linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]], [[Chapter 4 - Invertibility and Isomorphisms]]). Taking $V = \mathbb{C}^2$ ($n = 2$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $T(z_1, z_2) := (4z_1 + z_2, 4z_2)$—which is invertible because $T - 0_{\mathcal{L}(V)}$ has only the nonzero eigenvalue $4$, and for which $S(z_1, z_2) := (2z_1 + \frac{1}{4}z_2, 2z_2)$ satisfies $S^2 = T$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($n = 0$)
If $n = 0$, then $V = \{0_V\}$ ([[Chapter 3 - Dimension]]) and $\mathcal{L}(V) = \{0_{\mathcal{L}(V)}\}$ with $T = I_V = 0_{\mathcal{L}(V)}$. Setting $S := I_V \in \mathcal{L}(V)$ satisfies $S^2 = I_V = T$.

---
### Generalized Eigenspace Reduction and Local Square Roots ($n \ge 1$)
Assume henceforth that $n \ge 1$, so $V \neq \{0_V\}$. By [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces]] and [[Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues]], $T$ possesses finitely many distinct eigenvalues $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ ($m \ge 1$). Because $T$ is invertible, $\ker T = \{0_V\}$ ([[Chapter 4 - Invertibility and Isomorphisms]], [[Chapter 2 - Null Spaces and Ranges]]), so $0_{\mathbb{C}}$ is not an eigenvalue of $T$; consequently, $\lambda_j \neq 0_{\mathbb{C}}$ for every $j \in \{1, \dots, m\}$.

By [[Proof of Generalized Eigenspace Decomposition on Complex Vector Spaces]],
$$
\begin{gather}
V = G(\lambda_1, T) \oplus \cdots \oplus G(\lambda_m, T), \tag{1}
\end{gather}
$$
where $d_j := \dim G(\lambda_j, T) \ge 1$ for each $j \in \{1, \dots, m\}$ (Part 3 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]]). For each $j \in \{1, \dots, m\}$, the subspace $G(\lambda_j, T)$ is $T$-invariant (Part 2 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]]), so the restriction $T_j := T|_{G(\lambda_j, T)} \in \mathcal{L}(G(\lambda_j, T))$ is well-defined ([[Chapter 1 - Invariant Subspaces]]).

Fix $j \in \{1, \dots, m\}$ and define $N_j := T_j - \lambda_j I_{G(\lambda_j, T)} \in \mathcal{L}(G(\lambda_j, T))$. By [[Proof of Restriction of Shifted Operators to Generalized Eigenspaces]] and [[Proof of Dimension Bound on Nilpotency Index]], $N_j$ is nilpotent on $G(\lambda_j, T)$, satisfying $N_j^{d_j} = 0_{\mathcal{L}(G(\lambda_j, T))}$. Because $\lambda_j \neq 0_{\mathbb{C}}$, the scalar $\lambda_j^{-1} \in \mathbb{C}$ exists, and $T_j$ factors as
$$
\begin{gather}
T_j = \lambda_j I_{G(\lambda_j, T)} + N_j = \lambda_j \left(I_{G(\lambda_j, T)} + \lambda_j^{-1} N_j\right). \tag{2}
\end{gather}
$$
Because $(\lambda_j^{-1} N_j)^{d_j} = \lambda_j^{-d_j} N_j^{d_j} = 0_{\mathcal{L}(G(\lambda_j, T))}$, the operator $\lambda_j^{-1} N_j \in \mathcal{L}(G(\lambda_j, T))$ is nilpotent. Applying [[Proof of Existence of Square Roots of Unipotent Operators via Binomial Expansion]] to $\lambda_j^{-1} N_j$ produces an operator $U_j \in \mathcal{L}(G(\lambda_j, T))$ such that
$$
\begin{gather}
U_j^2 = I_{G(\lambda_j, T)} + \lambda_j^{-1} N_j. \tag{3}
\end{gather}
$$
By [[Chapter 5 - Complex Numbers and Elementary Functions]], every nonzero complex number admits a complex square root; choose $\mu_j \in \mathbb{C}$ such that $\mu_j^2 = \lambda_j$, and define $S_j := \mu_j U_j \in \mathcal{L}(G(\lambda_j, T))$. Combining steps 2 and 3 gives
$$
\begin{gather}
S_j^2 = \mu_j^2 U_j^2 = \lambda_j \left(I_{G(\lambda_j, T)} + \lambda_j^{-1} N_j\right) = T_j. \tag{4}
\end{gather}
$$

---
### Direct-Sum Assembly
By step 1 and [[Proof of Zero-Representation Criterion for Direct Sums]], every $v \in V$ admits a unique decomposition $v = \sum_{j=1}^m v_j$ with $v_j \in G(\lambda_j, T)$ for $j \in \{1, \dots, m\}$. Define $S : V \to V$ by
$$
\begin{gather}
S\!\left(\sum_{j=1}^m v_j\right) := \sum_{j=1}^m S_j(v_j) \qquad \big(v_j \in G(\lambda_j, T)\big). \tag{5}
\end{gather}
$$
Linearity of $S$ follows from the uniqueness of the direct-sum representation and the linearity of each $S_j$ ([[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]]), so $S \in \mathcal{L}(V)$. Because $S_j(v_j) \in G(\lambda_j, T)$ for every $j \in \{1, \dots, m\}$, applying step 5 twice and invoking step 4 yields, for every $v = \sum_{j=1}^m v_j \in V$,
$$
\begin{gather}
S^2(v) = S\!\left(\sum_{j=1}^m S_j(v_j)\right) = \sum_{j=1}^m S_j^2(v_j) = \sum_{j=1}^m T_j(v_j) = \sum_{j=1}^m T(v_j) = T(v). \tag{6}
\end{gather}
$$
Thus $S^2 = T$, establishing the existence of a square root of $T$ in $\mathcal{L}(V)$.
$$\textbf{Q.E.D.}$$
