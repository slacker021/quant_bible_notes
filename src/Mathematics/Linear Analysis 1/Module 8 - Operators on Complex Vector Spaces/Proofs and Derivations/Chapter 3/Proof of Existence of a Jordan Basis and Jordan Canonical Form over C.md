---
dg-publish: true
---
Let $V$ be a finite-dimensional vector space over the complex field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), and let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = \mathbb{C}^3$ ($n = 3$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $T(z_1, z_2, z_3) := (2z_1 + z_2, 2z_2, 3z_3)$—whose standard basis $(e_1, e_2, e_3)$ is a Jordan basis yielding $\mathcal{M}(T, (e_1, e_2, e_3)) = \operatorname{diag}\!\big(J_2(2), J_1(3)\big)$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

If $n = 0$, then $V = \{0_V\}$ ([[Chapter 3 - Dimension]]), so the empty tuple $\mathcal{B} = ()$ is a basis of $V$ consisting of zero Jordan chains, $\mathcal{M}(T, ())$ is the empty $0 \times 0$ matrix (vacuously in Jordan form), $T$ has no eigenvalues, and all block-eigenvalue and multiplicity claims hold vacuously. Assume henceforth that $n \ge 1$.

By [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces]] and [[Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues]], all distinct eigenvalues of $T$ form a finite list $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ with $m \ge 1$, so $\sigma(T) = \{\lambda_1, \dots, \lambda_m\}$. By [[Proof of Generalized Eigenspace Decomposition on Complex Vector Spaces]],
$$
\begin{gather}
V = G(\lambda_1, T) \oplus G(\lambda_2, T) \oplus \cdots \oplus G(\lambda_m, T). \tag{1}
\end{gather}
$$
Fix $j \in \{1, \dots, m\}$. By [[Proof of Restriction of Shifted Operators to Generalized Eigenspaces]], $G(\lambda_j, T)$ is $T$-invariant and the restricted shifted operator
$$
\begin{gather}
N_j := (T - \lambda_j I_V)|_{G(\lambda_j, T)} \in \mathcal{L}\big(G(\lambda_j, T)\big) \tag{2}
\end{gather}
$$
is nilpotent. Because $\lambda_j$ is an eigenvalue of $T$, Parts 2 and 3 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]] establish that $G(\lambda_j, T)$ is a nonzero subspace of $V$, and [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]] ensures that $G(\lambda_j, T)$ is finite-dimensional with $d_j := \dim G(\lambda_j, T) \ge 1$.

Applying [[Proof of Nilpotent Chain Basis Decomposition]] to the nilpotent operator $N_j \in \mathcal{L}\big(G(\lambda_j, T)\big)$ yields an integer $r_j \ge 1$, positive integers $s_{j,1}, \dots, s_{j,r_j} \ge 1$ satisfying $\sum_{i=1}^{r_j} s_{j,i} = d_j$, and nonzero generating vectors $w_{j,1}, \dots, w_{j,r_j} \in G(\lambda_j, T)$ such that:
- $N_j^{s_{j,i}} w_{j,i} = 0_V$ and $N_j^{s_{j,i}-1} w_{j,i} \neq 0_V$ for every $i \in \{1, \dots, r_j\}$;
- defining each chain $\mathcal{C}_{j,i} := \big(N_j^{s_{j,i}-1} w_{j,i}, N_j^{s_{j,i}-2} w_{j,i}, \dots, N_j w_{j,i}, w_{j,i}\big)$ of length $s_{j,i}$ and its span $U_{j,i} := \operatorname{span}(\mathcal{C}_{j,i})$, the concatenated tuple $\mathcal{B}_j := (\mathcal{C}_{j,1}, \dots, \mathcal{C}_{j,r_j})$ is a basis of $G(\lambda_j, T)$ and
$$
\begin{gather}
G(\lambda_j, T) = U_{j,1} \oplus U_{j,2} \oplus \cdots \oplus U_{j,r_j}. \tag{3}
\end{gather}
$$

Fix $i \in \{1, \dots, r_j\}$ and index the vectors of $\mathcal{C}_{j,i}$ as $v_{j,i,k} := N_j^{s_{j,i}-k} w_{j,i}$ for $k \in \{1, \dots, s_{j,i}\}$, so $\mathcal{C}_{j,i} = (v_{j,i,1}, \dots, v_{j,i,s_{j,i}})$. Because every $v_{j,i,k}$ lies in $G(\lambda_j, T)$, step 2 gives $T v_{j,i,k} = \lambda_j v_{j,i,k} + N_j v_{j,i,k}$. For $k = 1$, $N_j v_{j,i,1} = N_j^{s_{j,i}} w_{j,i} = 0_V$, whence
$$
\begin{gather}
T v_{j,i,1} = \lambda_j v_{j,i,1}. \tag{4}
\end{gather}
$$
For $2 \le k \le s_{j,i}$, $N_j v_{j,i,k} = N_j^{s_{j,i}-k+1} w_{j,i} = v_{j,i,k-1}$, whence
$$
\begin{gather}
T v_{j,i,k} = v_{j,i,k-1} + \lambda_j v_{j,i,k}. \tag{5}
\end{gather}
$$
By definition of the matrix of a linear operator ([[Chapter 3 - Matrices]]), steps 4 and 5 show that $U_{j,i}$ is $T$-invariant and that the matrix of the restriction $T|_{U_{j,i}} \in \mathcal{L}(U_{j,i})$ with respect to $\mathcal{C}_{j,i}$ is the Jordan block
$$
\begin{gather}
\mathcal{M}(T|_{U_{j,i}}, \mathcal{C}_{j,i}) = J_{s_{j,i}}(\lambda_j) = \begin{pmatrix}
\lambda_j & 1_{\mathbb{C}} & 0_{\mathbb{C}} & \cdots & 0_{\mathbb{C}} \\
0_{\mathbb{C}} & \lambda_j & 1_{\mathbb{C}} & \cdots & 0_{\mathbb{C}} \\
\vdots & \vdots & \ddots & \ddots & \vdots \\
0_{\mathbb{C}} & 0_{\mathbb{C}} & \cdots & \lambda_j & 1_{\mathbb{C}} \\
0_{\mathbb{C}} & 0_{\mathbb{C}} & \cdots & 0_{\mathbb{C}} & \lambda_j
\end{pmatrix} \in \mathbb{C}^{s_{j,i}, s_{j,i}}. \tag{6}
\end{gather}
$$
(with the displayed matrix illustrating $s_{j,i} \ge 2$, and reducing to the $1 \times 1$ block $J_1(\lambda_j) = (\lambda_j) \in \mathbb{C}^{1, 1}$ when $s_{j,i} = 1$).

Define $\mathcal{B} := (\mathcal{B}_1, \dots, \mathcal{B}_m)$ by concatenating the bases $\mathcal{B}_1, \dots, \mathcal{B}_m$. By step 1, Proposition 2 of [[Proof of Concatenation of Bases for Direct Sums]], and Part 3 of [[Proof of Generalized Eigenspace Decomposition on Complex Vector Spaces]], $\mathcal{B}$ is a basis of $V$ of length $\sum_{j=1}^m d_j = n$. Moreover, the subspaces $U_{j,i}$ satisfy the global direct-sum decomposition
$$
\begin{gather}
V = \bigoplus_{j=1}^m \bigoplus_{i=1}^{r_j} U_{j,i}, \tag{7}
\end{gather}
$$
where each $U_{j,i}$ is $T$-invariant: every $v \in V$ decomposes as $v = \sum_{j=1}^m x_j$ ($x_j \in G(\lambda_j, T)$) via step 1 and then as $x_j = \sum_{i=1}^{r_j} u_{j,i}$ ($u_{j,i} \in U_{j,i}$) via step 3; conversely, if $\sum_{j=1}^m \sum_{i=1}^{r_j} u_{j,i} = 0_V$ with $u_{j,i} \in U_{j,i}$, setting $x_j := \sum_{i=1}^{r_j} u_{j,i} \in G(\lambda_j, T)$ gives $\sum_{j=1}^m x_j = 0_V$, whence [[Proof of Zero-Representation Criterion for Direct Sums]] applied to step 1 forces $x_j = 0_V$ for all $j$, and applied to step 3 then forces $u_{j,i} = 0_V$ for all $j, i$. By [[Proof of the Unique Representation Criterion for a Basis]] and [[Chapter 3 - Matrices]], for each basis vector $v_{j,i,k}$ of $\mathcal{B}$, $T v_{j,i,k} \in U_{j,i}$ has zero coordinates on all basis vectors belonging to $U_{j',i'}$ for $(j', i') \neq (j, i)$. Consequently, steps 4–7 imply that $\mathcal{M}(T, \mathcal{B})$ is the block-diagonal matrix
$$
\begin{gather}
\mathcal{M}(T, \mathcal{B}) = \operatorname{diag}\!\big(J_{s_{1,1}}(\lambda_1), \dots, J_{s_{1,r_1}}(\lambda_1), \dots, J_{s_{m,1}}(\lambda_m), \dots, J_{s_{m,r_m}}(\lambda_m)\big). \tag{8}
\end{gather}
$$
Thus $\mathcal{B}$ is a Jordan basis of $V$ for $T$, and $\mathcal{M}(T, \mathcal{B})$ is in Jordan canonical form.

It remains to verify the spectral and multiplicity properties of the decomposition in step 8. Every diagonal block eigenvalue in step 8 belongs to $\{\lambda_1, \dots, \lambda_m\} = \sigma(T)$. Fix $j \in \{1, \dots, m\}$; because $\lambda_1, \dots, \lambda_m$ are pairwise distinct, the Jordan blocks in step 8 with eigenvalue $\lambda_j$ are precisely $J_{s_{j,1}}(\lambda_j), \dots, J_{s_{j,r_j}}(\lambda_j)$. Their sizes sum to
$$
\begin{gather}
\sum_{i=1}^{r_j} s_{j,i} = d_j = \dim G(\lambda_j, T) = m_a(\lambda_j, T), \tag{9}
\end{gather}
$$
using the definition of algebraic multiplicity in [[Chapter 2 - Generalized Eigenspace Decomposition]]. Furthermore, Part 3 of [[Proof of Nilpotent Chain Basis Decomposition]] applied to $N_j \in \mathcal{L}\big(G(\lambda_j, T)\big)$ gives $r_j = \dim \operatorname{null} N_j$. Observe that $\operatorname{null} N_j = E(\lambda_j, T)$: if $v \in \operatorname{null} N_j$, then $v \in G(\lambda_j, T)$ and $(T - \lambda_j I_V)v = N_j v = 0_V$, so $v \in \operatorname{null}(T - \lambda_j I_V) = E(\lambda_j, T)$; conversely, if $v \in E(\lambda_j, T) = \operatorname{null}(T - \lambda_j I_V)$, then $v \in G(\lambda_j, T)$ by Part 2 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]] and $N_j v = (T - \lambda_j I_V)v = 0_V$, so $v \in \operatorname{null} N_j$. Therefore, the number of Jordan blocks in step 8 with eigenvalue $\lambda_j$ equals
$$
\begin{gather}
r_j = \dim \operatorname{null} N_j = \dim E(\lambda_j, T) = m_g(\lambda_j, T), \tag{10}
\end{gather}
$$
using the definition of geometric multiplicity in [[Chapter 2 - Generalized Eigenspace Decomposition]]. Steps 8, 9, and 10 complete the proof.
$$\textbf{Q.E.D.}$$