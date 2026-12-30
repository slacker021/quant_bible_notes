---
dg-publish: true
---
Let $\mathbb{F}$ denote either the real field $\mathbb{R}$ or the complex field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_{\mathbb{F}} \in \mathbb{F}$, let $n \ge 0$ be a nonnegative integer, and let $A, B \in \mathbb{F}^{n, n}$ be similar matrices ([[Chapter 4 - Invertibility and Isomorphisms]]), meaning that there exists an invertible matrix $P \in \mathbb{F}^{n, n}$ such that
$$
\begin{gather}
B = P^{-1} A P. \tag{1}
\end{gather}
$$
Let $V$ also denote a finite-dimensional vector space over $\mathbb{F}$, and let $T \in \mathcal{L}(V)$ be a linear operator on $V$. Taking $\mathbb{F} = \mathbb{C}$, $n = 2$, $V = \mathbb{C}^2$ with standard basis $\mathcal{B} = \big((1, 0), (0, 1)\big)$ and alternative ordered basis $\mathcal{B}' = \big((1, 1), (0, 1)\big)$, $T(z_1, z_2) := (z_1 + 2z_2, 4z_2)$—so that $A = \mathcal{M}(T, \mathcal{B}) = \begin{pmatrix} 1 & 2 \\ 0 & 4 \end{pmatrix}$ and $P = \mathcal{M}(I_V, \mathcal{B}', \mathcal{B}) = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ with $P^{-1} = \begin{pmatrix} 1 & 0 \\ -1 & 1 \end{pmatrix}$, giving $B = P^{-1} A P = \mathcal{M}(T, \mathcal{B}') = \begin{pmatrix} 3 & 2 \\ 1 & 2 \end{pmatrix}$ and $\operatorname{tr}(B) = 3 + 2 = 5 = 1 + 4 = \operatorname{tr}(A)$ even though the diagonal entries change—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

If $n = 0$, then $\mathbb{F}^{0, 0}$ contains only the unique empty $0$-by-$0$ matrix ([[Chapter 3 - Matrices]]), whence both $A$ and $B$ equal this empty array and the empty-sum definition of the matrix trace gives $\operatorname{tr}(B) = 0_{\mathbb{F}} = \operatorname{tr}(A)$.

Assume now that $n \ge 1$. Because matrix multiplication in $\mathbb{F}^{n, n}$ is associative ([[Proof of Algebraic Properties of Matrix Multiplication]]), step 1 may be grouped as $B = P^{-1}(AP)$, where $P^{-1} \in \mathbb{F}^{n, n}$ and $AP \in \mathbb{F}^{n, n}$. Applying [[Proof of Linearity and Cyclic Commutativity of the Matrix Trace|cyclic commutativity of the matrix trace]] to the product $P^{-1}(AP)$, followed by [[Proof of Algebraic Properties of Matrix Multiplication|associativity of matrix multiplication]], the matrix inverse identity $P P^{-1} = I_n$ ([[Chapter 4 - Invertibility and Isomorphisms]]), and the identity-matrix multiplication property $A I_n = A$ ([[Proof of Algebraic Laws and One-Sided Invertibility of Square Matrices]]), yields
$$
\begin{gather}
\operatorname{tr}(B) = \operatorname{tr}\!\big(P^{-1}(AP)\big) = \operatorname{tr}\!\big((AP)P^{-1}\big) = \operatorname{tr}\!\big(A(P P^{-1})\big) = \operatorname{tr}(A I_n) = \operatorname{tr}(A). \tag{2}
\end{gather}
$$
Note that if similarity is written equivalently as $B = P A P^{-1}$, replacing $P$ by $P^{-1}$—which is invertible with inverse $P$ by [[Proof of Algebraic Laws and One-Sided Invertibility of Square Matrices|involution of matrix inverses]]—gives the identical conclusion $\operatorname{tr}(B) = \operatorname{tr}(A)$. Thus similar matrices possess equal trace.

Finally, to establish basis independence of the coordinate trace of $T$, let $d := \dim V \ge 0$ and let $\mathcal{B}$ and $\mathcal{B}'$ be any two ordered bases of $V$. If $d = 0$, then $V = \{0_V\}$ admits only the unique empty ordered basis $\mathcal{B} = \mathcal{B}' = ()$, so $\mathcal{M}(T, \mathcal{B})$ and $\mathcal{M}(T, \mathcal{B}')$ both equal the unique empty $0$-by-$0$ matrix ([[Chapter 3 - Matrices]]) and $\operatorname{tr}\big(\mathcal{M}(T, \mathcal{B}')\big) = 0_{\mathbb{F}} = \operatorname{tr}\big(\mathcal{M}(T, \mathcal{B})\big)$. If $d \ge 1$, set $M := \mathcal{M}(T, \mathcal{B}) \in \mathbb{F}^{d, d}$, $M' := \mathcal{M}(T, \mathcal{B}') \in \mathbb{F}^{d, d}$, and $C := \mathcal{M}(I_V, \mathcal{B}', \mathcal{B}) \in \mathbb{F}^{d, d}$. By [[Proof of Invertibility of Change-of-Basis Matrices|invertibility of change-of-basis matrices]], $C$ is invertible in $\mathbb{F}^{d, d}$, and the [[Proof of the Change-of-Basis Formula|Change-of-Basis Formula]] gives
$$
\begin{gather}
M' = C^{-1} M C. \tag{3}
\end{gather}
$$
Since the similarity-invariance argument in step 2 holds for arbitrary dimension $d \ge 1$ and arbitrary similar matrices in $\mathbb{F}^{d, d}$, applying it to step 3 yields
$$
\begin{gather}
\operatorname{tr}\big(\mathcal{M}(T, \mathcal{B}')\big) = \operatorname{tr}(M') = \operatorname{tr}(M) = \operatorname{tr}\big(\mathcal{M}(T, \mathcal{B})\big). \tag{4}
\end{gather}
$$
Because $\mathcal{B}$ and $\mathcal{B}'$ are arbitrary ordered bases of $V$, the scalar $\operatorname{tr}\big(\mathcal{M}(T, \mathcal{B})\big)$ is independent of the choice of ordered basis $\mathcal{B}$ of $V$.

$$\textbf{Q.E.D.}$$