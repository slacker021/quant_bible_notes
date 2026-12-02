---
dg-publish: true
---
Let $\mathbb{F}$ denote either the real field $\mathbb{R}$ or the complex field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_{\mathbb{F}} \in \mathbb{F}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), and let $\mathcal{B} = (v_1, \dots, v_n)$ be an arbitrary basis of $V$ ([[Chapter 2 - Bases]]). For a complex operator $T \in \mathcal{L}(V)$ with distinct eigenvalues $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ ($m = 0$ if $n = 0$) and algebraic multiplicities $d_j := \dim G(\lambda_j, T)$, the *operator trace* is defined by
$$
\begin{gather}
\operatorname{tr}(T) := \sum_{j=1}^m d_j \lambda_j \in \mathbb{C}, \tag{1}
\end{gather}
$$
with the empty sum ($m = 0$) equal to $0_{\mathbb{C}}$; for a real operator $T \in \mathcal{L}(V)$, the *operator trace* is defined via complexification by $\operatorname{tr}(T) := \operatorname{tr}(T_{\mathbb{C}})$ ([[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]], [[Proof of Preservation of Linearity Injectivity and Surjectivity under Complexification]]). Taking $\mathbb{F} = \mathbb{C}$, $V = \mathbb{C}^2$ ($n = 2$), $T(z_1, z_2) := (z_1 + z_2, 2z_2)$, and the standard basis $\mathcal{B} = ((1, 0), (0, 1))$—where $\sigma(T) = \{1, 2\}$ with $d_1 = d_2 = 1$, giving $\operatorname{tr}(T) = 1 + 2 = 3 = \operatorname{tr}\!\begin{pmatrix} 1 & 1 \\ 0 & 2 \end{pmatrix} = \operatorname{tr}(\mathcal{M}(T, \mathcal{B}))$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Part 1 (The Complex Case $\mathbb{F} = \mathbb{C}$)
Suppose first that $\mathbb{F} = \mathbb{C}$. If $n = 0$, then $V = \{0_V\}$ ([[Chapter 3 - Dimension]]), $\mathcal{B} = ()$ is the empty basis, and $T$ has no eigenvalues ($m = 0$). By step 1 and the definition of the matrix trace on $\mathbb{C}^{0, 0}$ ([[Proof of Linearity and Cyclic Commutativity of the Matrix Trace]]), $\operatorname{tr}(T) = 0_{\mathbb{C}} = \operatorname{tr}(\mathcal{M}(T, \mathcal{B}))$.

Assume now that $n \ge 1$. By [[Proof of Complex Upper- and Lower-Triangularizability]], there exists a basis $\mathcal{U}$ of $V$ such that the matrix $\mathcal{M}(T, \mathcal{U}) = (a_{j,k}) \in \mathbb{C}^{n, n}$ is upper-triangular. By [[Proof of Determination of Eigenvalues from an Upper-Triangular Matrix]], the spectrum of $T$ is $\sigma(T) = \{a_{1,1}, \dots, a_{n,n}\}$. Furthermore, by [[Proof of Diagonal Entry Count in Upper-Triangular Matrices Equals Algebraic Multiplicity]], for every $\lambda \in \mathbb{C}$ the number of indices $k \in \{1, \dots, n\}$ satisfying $a_{k,k} = \lambda$ equals $\dim G(\lambda, T)$. Partitioning the $n$ diagonal entries $a_{1,1}, \dots, a_{n,n}$ according to the distinct eigenvalues $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ of $T$ and applying step 1 gives
$$
\begin{gather}
\operatorname{tr}\!\big(\mathcal{M}(T, \mathcal{U})\big) = \sum_{k=1}^n a_{k,k} = \sum_{j=1}^m d_j \lambda_j = \operatorname{tr}(T). \tag{2}
\end{gather}
$$
Because $\mathcal{B}$ and $\mathcal{U}$ are both bases of $V$, [[Proof of the Change-of-Basis Formula]] provides an invertible change-of-basis matrix $P \in \mathbb{C}^{n, n}$ such that
$$
\begin{gather}
\mathcal{M}(T, \mathcal{B}) = P^{-1} \mathcal{M}(T, \mathcal{U}) P. \tag{3}
\end{gather}
$$
Applying [[Proof of Similarity Invariance of the Matrix Trace]] to step 3 and combining with step 2 yields
$$
\begin{gather}
\operatorname{tr}\!\big(\mathcal{M}(T, \mathcal{B})\big) = \operatorname{tr}\!\big(\mathcal{M}(T, \mathcal{U})\big) = \operatorname{tr}(T). \tag{4}
\end{gather}
$$

---
### Part 2 (The Real Case $\mathbb{F} = \mathbb{R}$)
Suppose now that $\mathbb{F} = \mathbb{R}$. If $n = 0$, then $V = \{0_V\}$, $V_{\mathbb{C}} = \{0_{V_{\mathbb{C}}}\}$ ([[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]]), and $\mathcal{B} = ()$, so Part 1 applied to $T_{\mathbb{C}} \in \mathcal{L}(V_{\mathbb{C}})$ gives $\operatorname{tr}(T) = \operatorname{tr}(T_{\mathbb{C}}) = 0_{\mathbb{C}} = 0_{\mathbb{R}} = \operatorname{tr}(\mathcal{M}(T, \mathcal{B}))$.

Assume now that $n \ge 1$. Let $V_{\mathbb{C}}$ be the complexification of $V$ and let $T_{\mathbb{C}} \in \mathcal{L}(V_{\mathbb{C}})$ be the complexification of $T$, defined by $T_{\mathbb{C}}(u + iv) := Tu + iTv$ for all $u, v \in V$ ([[Proof of Preservation of Linearity Injectivity and Surjectivity under Complexification]]). By [[Proof of Basis Preservation under Complexification]], the lifted tuple $\mathcal{B}_{\mathbb{C}} := (v_1 + i0_V, \dots, v_n + i0_V)$ is a basis of $V_{\mathbb{C}}$ over $\mathbb{C}$.

For each $k \in \{1, \dots, n\}$, write $T v_k = \sum_{j=1}^n a_{j,k} v_j$ with $a_{j,k} \in \mathbb{R}$, where $(a_{j,k}) = \mathcal{M}(T, \mathcal{B}) \in \mathbb{R}^{n, n}$ ([[Chapter 3 - Matrices]]). By definition of $T_{\mathbb{C}}$ and the vector space operations on $V_{\mathbb{C}}$ ([[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]]),
$$
\begin{gather}
T_{\mathbb{C}}(v_k + i0_V) = T v_k + i0_V = \sum_{j=1}^n a_{j,k} (v_j + i0_V) \qquad (\forall k \in \{1, \dots, n\}). \tag{5}
\end{gather}
$$
Step 5 shows that $\mathcal{M}(T_{\mathbb{C}}, \mathcal{B}_{\mathbb{C}}) = \mathcal{M}(T, \mathcal{B}) \in \mathbb{R}^{n, n} \subseteq \mathbb{C}^{n, n}$ ([[Chapter 3 - Matrices]]). Applying step 4 of Part 1 to the complex operator $T_{\mathbb{C}} \in \mathcal{L}(V_{\mathbb{C}})$ and its basis $\mathcal{B}_{\mathbb{C}}$ yields
$$
\begin{gather}
\operatorname{tr}(T) = \operatorname{tr}(T_{\mathbb{C}}) = \operatorname{tr}\!\big(\mathcal{M}(T_{\mathbb{C}}, \mathcal{B}_{\mathbb{C}})\big) = \operatorname{tr}\!\big(\mathcal{M}(T, \mathcal{B})\big) \in \mathbb{R}, \tag{6}
\end{gather}
$$
establishing the equality $\operatorname{tr}(T) = \operatorname{tr}(\mathcal{M}(T, \mathcal{B}))$ over both $\mathbb{C}$ and $\mathbb{R}$.
$$\textbf{Q.E.D.}$$