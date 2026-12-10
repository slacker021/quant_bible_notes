---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $n \ge 1$ be a positive integer, let $A \in \mathbb{F}^{n, n}$ be an [[Chapter 3 - Matrices|$n$-by-$n$ matrix]] over $\mathbb{F}$, and let $T \in \mathcal{L}(\mathbb{F}^{n, 1})$ be the [[Chapter 4 - Invertibility and Isomorphisms|linear operator]] defined by [[Proof of Matrix-Multiplication Representation of Linear Maps on Column Spaces|matrix multiplication]] $Tx := Ax$ for every column vector $x \in \mathbb{F}^{n, 1}$. Taking $n = 2$ and $A := \begin{pmatrix} 1_{\mathbb{F}} & 0_{\mathbb{F}} \\ 0_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix}$—where every row and every column sums to $1_{\mathbb{F}}$ and $T = I_{\mathbb{F}^{2, 1}}$ has eigenvalue $1_{\mathbb{F}}$ with eigenvector $(1_{\mathbb{F}}, 1_{\mathbb{F}})^{\mathrm{t}}$—supplies an explicit non-degenerate witness satisfying the hypotheses of both parts simultaneously.

---
### Part 1 (Row-Unit-Sum Case)
Assume that $\sum_{k=1}^n A_{j, k} = 1_{\mathbb{F}}$ for every row index $j \in \{1, \dots, n\}$. Define the column vector $\mathbf{1}_n := (1_{\mathbb{F}}, \dots, 1_{\mathbb{F}})^{\mathrm{t}} \in \mathbb{F}^{n, 1}$. Because $n \ge 1$ and $1_{\mathbb{F}} \neq 0_{\mathbb{F}}$ in the [[Chapter 1 - Scalar Fields and Coordinate Spaces|field]] $\mathbb{F}$, $\mathbf{1}_n$ has first entry $1_{\mathbb{F}} \neq 0_{\mathbb{F}}$ and therefore satisfies $\mathbf{1}_n \neq 0_{\mathbb{F}^{n, 1}}$.

By the definition of [[Chapter 3 - Matrices|matrix-vector multiplication]] and the [[Proof of Entry of a Matrix Product as Row-Times-Column|row-times-column entry formula]], for every row index $j \in \{1, \dots, n\}$, the $j$th entry of $T\mathbf{1}_n = A\mathbf{1}_n$ equals:
$$
\begin{gather}
(T\mathbf{1}_n)_j = (A\mathbf{1}_n)_j = \sum_{k=1}^n A_{j, k} (\mathbf{1}_n)_k = \sum_{k=1}^n A_{j, k} \cdot 1_{\mathbb{F}} = \sum_{k=1}^n A_{j, k} = 1_{\mathbb{F}} = (1_{\mathbb{F}} \mathbf{1}_n)_j. \tag{1}
\end{gather}
$$
Because step 1 holds for all $j \in \{1, \dots, n\}$, column-vector equality yields $T\mathbf{1}_n = 1_{\mathbb{F}} \mathbf{1}_n$. Since $\mathbf{1}_n \neq 0_{\mathbb{F}^{n, 1}}$, $1_{\mathbb{F}}$ is an eigenvalue of $T$ with eigenvector $\mathbf{1}_n$.

---
### Part 2 (Column-Unit-Sum Case)
Assume that $\sum_{j=1}^n A_{j, k} = 1_{\mathbb{F}}$ for every column index $k \in \{1, \dots, n\}$. Define the function $\psi : \mathbb{F}^{n, 1} \to \mathbb{F}$ by:
$$
\begin{gather}
\psi(x) := \sum_{j=1}^n x_j \qquad \text{for every } x = (x_1, \dots, x_n)^{\mathrm{t}} \in \mathbb{F}^{n, 1}. \tag{2}
\end{gather}
For arbitrary $x, y \in \mathbb{F}^{n, 1}$ and $\lambda \in \mathbb{F}$, coordinatewise operations in $\mathbb{F}^{n, 1}$ and the [[Chapter 1 - Scalar Fields and Coordinate Spaces|field axioms]] give $\psi(x + y) = \sum_{j=1}^n (x_j + y_j) = \psi(x) + \psi(y)$ and $\psi(\lambda x) = \sum_{j=1}^n \lambda x_j = \lambda \psi(x)$, so $\psi \in (\mathbb{F}^{n, 1})'$ is a [[Chapter 6 - Duality|linear functional]]. Moreover, evaluating $\psi$ on the first standard basis vector $e_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}}, \dots, 0_{\mathbb{F}})^{\mathrm{t}} \in \mathbb{F}^{n, 1}$ gives $\psi(e_1) = 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$, proving $\psi \neq 0_{(\mathbb{F}^{n, 1})'}$.

Let $T' \in \mathcal{L}((\mathbb{F}^{n, 1})')$ be the [[Chapter 6 - Duality|dual operator]] of $T$, which is linear by [[Proof of Algebraic Properties of Dual Maps|Proposition 1 of the algebraic properties of dual maps]]. For an arbitrary vector $x = (x_1, \dots, x_n)^{\mathrm{t}} \in \mathbb{F}^{n, 1}$, applying step 2, matrix-vector multiplication, finite sum interchange, and the column-unit-sum hypothesis yields:
$$
\begin{align}
(T'\psi)(x) &= (\psi \circ T)(x) = \psi(Ax) = \sum_{j=1}^n (Ax)_j \nonumber \\[2mm]
&= \sum_{j=1}^n \sum_{k=1}^n A_{j, k} x_k = \sum_{k=1}^n \left(\sum_{j=1}^n A_{j, k}\right) x_k \nonumber \\[2mm]
&= \sum_{k=1}^n 1_{\mathbb{F}} x_k = \sum_{k=1}^n x_k = \psi(x) = (1_{\mathbb{F}}\psi)(x). \tag{3}
\end{align}
$$
Because step 3 holds for every $x \in \mathbb{F}^{n, 1}$, [[Chapter 4 - Functions and Cardinality|function equality]] gives $T'\psi = 1_{\mathbb{F}}\psi$. Since $\psi \neq 0_{(\mathbb{F}^{n, 1})'}$, $1_{\mathbb{F}}$ is an eigenvalue of $T'$. Finally, because $\mathbb{F}^{n, 1}$ is [[Chapter 3 - Dimension|finite-dimensional]] of dimension $n$, [[Proof of Spectral Invariance of Operator Products and Dual Operators|item 2 of the spectral invariance of dual operators]] certifies $\sigma(T) = \sigma(T')$, proving $1_{\mathbb{F}} \in \sigma(T)$.
$$\textbf{Q.E.D.}$$