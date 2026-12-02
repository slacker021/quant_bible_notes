---
dg-publish: true
---
Let $\mathbb{F}$ denote either the real field $\mathbb{R}$ or the complex field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_{\mathbb{F}} \in \mathbb{F}$, let $n \ge 0$ be a non-negative integer, and let $A, B \in \mathbb{F}^{n, n}$ be similar matrices ([[Chapter 4 - Invertibility and Isomorphisms]]), so there exists an invertible matrix $P \in \mathbb{F}^{n, n}$ such that
$$
\begin{gather}
B = P A P^{-1}. \tag{1}
\end{gather}
$$
Taking $\mathbb{F} = \mathbb{C}$, $n = 2$, $A = \begin{pmatrix} 1 & 2 \\ 0 & 4 \end{pmatrix}$, and $P = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$—whose inverse is $P^{-1} = \begin{pmatrix} 1 & -1 \\ 0 & 1 \end{pmatrix}$, giving $B = P A P^{-1} = \begin{pmatrix} 1 & 5 \\ 0 & 4 \end{pmatrix}$ and $\operatorname{tr}(B) = 5 = \operatorname{tr}(A)$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

If $n = 0$, then $\mathbb{F}^{0, 0}$ contains only the empty matrix $0_{0, 0}$ ([[Chapter 3 - Matrices]]), whence $A = B = 0_{0, 0}$ and $\operatorname{tr}(B) = 0_{\mathbb{F}} = \operatorname{tr}(A)$.

Assume now that $n \ge 1$. Because matrix multiplication in $\mathbb{F}^{n, n}$ is associative ([[Proof of Algebraic Properties of Matrix Multiplication]]), step 1 may be grouped as $B = (PA)P^{-1}$, where $PA \in \mathbb{F}^{n, n}$ and $P^{-1} \in \mathbb{F}^{n, n}$. Applying Part 2 of [[Proof of Linearity and Cyclic Commutativity of the Matrix Trace]] to the product $(PA)P^{-1}$, followed by associativity of matrix multiplication ([[Proof of Algebraic Properties of Matrix Multiplication]]) and the matrix inverse identity $P^{-1} P = I_n$ ([[Chapter 4 - Invertibility and Isomorphisms]], [[Proof of Uniqueness and Algebraic Laws of Operator Inverses]]), yields
$$
\begin{gather}
\operatorname{tr}(B) = \operatorname{tr}\!\big((PA)P^{-1}\big) = \operatorname{tr}\!\big(P^{-1}(PA)\big) = \operatorname{tr}\!\big((P^{-1}P)A\big) = \operatorname{tr}(I_n A) = \operatorname{tr}(A). \tag{2}
\end{gather}
$$
Note that if similarity is written equivalently as $B = P^{-1} A P$, replacing $P$ by $P^{-1}$ (which is invertible with inverse $P$ by [[Proof of Uniqueness and Algebraic Laws of Operator Inverses]]) gives the identical conclusion $\operatorname{tr}(B) = \operatorname{tr}(A)$. Thus similar matrices possess equal trace.
$$\textbf{Q.E.D.}$$