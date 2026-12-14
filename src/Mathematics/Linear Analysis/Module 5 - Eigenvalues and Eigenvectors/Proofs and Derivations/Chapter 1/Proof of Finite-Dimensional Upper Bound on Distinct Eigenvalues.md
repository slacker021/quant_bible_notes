---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]], let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Chapter 3 - Dimension|dimension]] $n := \dim V \ge 0$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$. Taking [[Proof of Algebraic Properties of Fn|$V = \mathbb{F}^2$]] over $\mathbb{F}$ with $T(x_1, x_2) := (x_1, 2x_2)$—where $\dim V = 2$ and $T$ has exactly $2$ distinct eigenvalues $1_{\mathbb{F}}$ and $2$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($\dim V = 0$)
If $\dim V = 0$, then [[Proof of Uniqueness of Basis Classification|$V = \{0_V\}$]] contains no nonzero vectors. Consequently, $T$ has $0$ eigenvalues, which satisfies $0 \le 0 = \dim V$.

---
### General Case ($\dim V = n \ge 1$)
Assume that $\dim V = n \ge 1$. Suppose that $\lambda_1, \dots, \lambda_m \in \mathbb{F}$ is any finite list of pairwise distinct eigenvalues of $T$. By definition of eigenvalues, for each index $k \in \{1, \dots, m\}$ there exists a nonzero eigenvector $v_k \in V \setminus \{0_V\}$ satisfying $Tv_k = \lambda_k v_k$.

Because eigenvectors for distinct eigenvalues are [[Proof of Linear Independence of Eigenvectors for Distinct Eigenvalues|linearly independent]], the list $v_1, \dots, v_m$ is linearly independent in $V$. Because $V$ is finite-dimensional of dimension $n$, [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]] provide a basis $b_1, \dots, b_n$ of $V$ of length $n$; in particular, $b_1, \dots, b_n$ spans $V$. Since the [[Proof that Length of Linearly Independent List is at Most Length of Spanning List|length of a linearly independent list is at most the length of a spanning list]], comparing $v_1, \dots, v_m$ and $b_1, \dots, b_n$ yields:
$$
\begin{gather}
m \le n = \dim V. \tag{1}
\end{gather}
$$
Because step 1 bounds the length $m$ of every finite list of distinct eigenvalues of $T$ by $\dim V$, the total number of distinct eigenvalues of $T$ cannot exceed $\dim V$ (for if $T$ had at least $\dim V + 1$ distinct eigenvalues, selecting $\dim V + 1$ of them would violate step 1).
$$\textbf{Q.E.D.}$$