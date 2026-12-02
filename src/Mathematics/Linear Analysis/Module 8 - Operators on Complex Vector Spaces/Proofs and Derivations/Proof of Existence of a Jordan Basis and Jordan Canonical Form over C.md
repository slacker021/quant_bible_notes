---
dg-publish: true
---
Let $V$ be a finite-dimensional vector space over the complex field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), and let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = \mathbb{C}^3$ ($n = 3$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $T(z_1, z_2, z_3) := (2z_1 + z_2, 2z_2, 3z_3)$—whose standard basis $(e_1, e_2, e_3)$ is a Jordan basis yielding $\mathcal{M}(T, (e_1, e_2, e_3)) = \operatorname{diag}\!\big(J_2(2), J_1(3)\big)$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

If $n = 0$, then $V = \{0_V\}$ ([[Chapter 3 - Dimension]]), so the empty tuple $\mathcal{B} = ()$ is a basis of $V$ consisting of zero Jordan chains, $T$ has no eigenvalues, and the claim holds vacuously. Assume henceforth that $n \ge 1$.

By [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces]] and [[Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues]], $T$ possesses finitely many distinct eigenvalues $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ with $m \ge 1$. By [[Proof of Generalized Eigenspace Decomposition on Complex Vector Spaces]],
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
is nilpotent. Because $\lambda_j$ is an eigenvalue of $T$, Part 3 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]] gives $G(\lambda_j, T) \neq \{0_V\}$, and [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]] ensures that $G(\lambda_j, T)$ is finite-dimensional with $d_j := \dim G(\lambda_j, T) \ge 1$.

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
\end{pmatrix} \in \mathbb{C}^{s_{j,i} \times s_{j,i}}. \tag{6}
\end{gather}
$$

Define $\mathcal{B} := (\mathcal{B}_1, \dots, \mathcal{B}_m)$ by concatenating the bases $\mathcal{B}_1, \dots, \mathcal{B}_m$. By step 1 and [[Proof of Concatenation of Bases for Direct Sums]], $\mathcal{B}$ is a basis of $V$ of length $\sum_{j=1}^m d_j = n$. Combining steps 1 and 3 via associativity of direct sums ([[Chapter 3 - Subspaces, Sums, and Direct Sums]]) yields
$$
\begin{gather}
V = \bigoplus_{j=1}^m \bigoplus_{i=1}^{r_j} U_{j,i}, \tag{7}
\end{gather}
$$
where each $U_{j,i}$ is $T$-invariant. By [[Proof of the Unique Representation Criterion for a Basis]] and [[Chapter 3 - Matrices]], for each basis vector $v_{j,i,k}$ of $\mathcal{B}$, $T v_{j,i,k} \in U_{j,i}$ has zero coordinates on all basis vectors belonging to $U_{j',i'}$ for $(j', i') \neq (j, i)$. Consequently, step 6 implies that $\mathcal{M}(T, \mathcal{B})$ is the block-diagonal matrix
$$
\begin{gather}
\mathcal{M}(T, \mathcal{B}) = \operatorname{diag}\!\big(J_{s_{1,1}}(\lambda_1), \dots, J_{s_{1,r_1}}(\lambda_1), \dots, J_{s_{m,1}}(\lambda_m), \dots, J_{s_{m,r_m}}(\lambda_m)\big). \tag{8}
\end{gather}
$$
Thus $\mathcal{B}$ is a Jordan basis of $V$ for $T$, and $\mathcal{M}(T, \mathcal{B})$ is in Jordan canonical form.
$$\textbf{Q.E.D.}$$