---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with $n := \dim V \ge 1$ and [[Proof of Uniqueness of Additive Identity and Inverses|additive identity]] $0_V \in V$, let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$, and let $v_1, \dots, v_n$ be a basis of $V$ with $A := \mathcal{M}\big(T, (v_1, \dots, v_n)\big) \in \mathbb{F}^{n, n}$ as the [[Chapter 3 - Upper-Triangular Matrices|Matrix of a Linear Operator]]. Taking $V = \mathbb{R}^2$ with the standard basis $(e_1, e_2)$ and $T(x, y) := (4x + y, x + 3y)$—where $|4| = 4 > 1 = |1|$ and $|3| = 3 > 1 = |1|$ hold for both rows and columns, and $T$ is invertible with $T^{-1}(x, y) = \frac{1}{11}(3x - y, -x + 4y)$—supplies an explicit non-degenerate witness satisfying all hypotheses.

---
### Row-Dominance Case
Assume first that $A$ is strictly diagonally dominant by rows:
$$
\begin{gather}
|A_{j, j}| > \sum_{\substack{k=1 \\ k \neq j}}^n |A_{j, k}| \qquad \text{for every } j \in \{1, \dots, n\}. \tag{1}
\end{gather}
$$
Suppose for contradiction that $T$ is not invertible. Because $V$ is finite-dimensional, the [[Proof of Equivalent Conditions for Eigenvalues on Finite-Dimensional Spaces|equivalent conditions for eigenvalues on finite-dimensional spaces]] imply that $0_{\mathbb{F}}$ is an eigenvalue of $T$ ($0_{\mathbb{F}} \in \sigma(T)$). Applying Part 1 (Row Form) of the [[Proof of Gershgorin Disk Theorem (Row and Column Forms)|Gershgorin Disk Theorem]] to $\lambda = 0_{\mathbb{F}}$ produces an index $j \in \{1, \dots, n\}$ such that $0_{\mathbb{F}} \in D_j^{\mathrm{row}}(A)$, meaning:
$$
\begin{gather}
|A_{j, j}| = |0_{\mathbb{F}} - A_{j, j}| \le \sum_{\substack{k=1 \\ k \neq j}}^n |A_{j, k}|. \tag{2}
\end{gather}
$$
Step 2 directly contradicts step 1. Therefore $T$ is invertible.

---
### Column-Dominance Case
Assume next that $A$ is strictly diagonally dominant by columns:
$$
\begin{gather}
|A_{k, k}| > \sum_{\substack{j=1 \\ j \neq k}}^n |A_{j, k}| \qquad \text{for every } k \in \{1, \dots, n\}. \tag{3}
\end{gather}
$$
Again suppose for contradiction that $T$ is not invertible, so $0_{\mathbb{F}} \in \sigma(T)$ by the [[Proof of Equivalent Conditions for Eigenvalues on Finite-Dimensional Spaces|equivalent conditions for eigenvalues on finite-dimensional spaces]]. Applying Part 2 (Column Form) of the [[Proof of Gershgorin Disk Theorem (Row and Column Forms)|Gershgorin Disk Theorem]] to $\lambda = 0_{\mathbb{F}}$ produces an index $k \in \{1, \dots, n\}$ such that $0_{\mathbb{F}} \in D_k^{\mathrm{col}}(A)$, meaning:
$$
\begin{gather}
|A_{k, k}| = |0_{\mathbb{F}} - A_{k, k}| \le \sum_{\substack{j=1 \\ j \neq k}}^n |A_{j, k}|. \tag{4}
\end{gather}
$$
Step 4 directly contradicts step 3. Therefore $T$ is invertible.
$$\textbf{Q.E.D.}$$