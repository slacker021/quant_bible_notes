---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $m, n, p$ be nonnegative integers, and let $A$ be an $m$-by-$n$ matrix and $B$ be an $n$-by-$p$ matrix with entries in $\mathbb{F}$ ([[Chapter 3 - Matrices]]). Taking $m = n = p = 2$ over $\mathbb{F}$ with $A = \begin{pmatrix} 1_{\mathbb{F}} & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix}$ and $B = \begin{pmatrix} 1_{\mathbb{F}} & 0_{\mathbb{F}} \\ 1_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix}$—for which $(AB)_{\cdot, 1} = \begin{pmatrix} 1_{\mathbb{F}} + 1_{\mathbb{F}} \\ 1_{\mathbb{F}} \end{pmatrix} = A B_{\cdot, 1}$ and $(AB)_{1, \cdot} = \begin{pmatrix} 1_{\mathbb{F}} + 1_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix} = A_{1, \cdot} B$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
# Proposition 1
Consider first the boundary cases for $k \in \{1, \dots, p\}$:

- **Empty Column Index Set ($p = 0$):** If $p = 0$, then $\{1, \dots, p\}$ is empty, so $(AB)_{\cdot, k} = A B_{\cdot, k}$ holds vacuously.
- **Zero Row Count ($m = 0$ with $p \ge 1$):** Fix $k \in \{1, \dots, p\}$. Both $(AB)_{\cdot, k}$ and $A B_{\cdot, k}$ are $0$-by-$1$ matrices, hence both equal the unique empty $0$-by-$1$ matrix.
- **Zero Inner Dimension ($n = 0$ with $m, p \ge 1$):** Fix $k \in \{1, \dots, p\}$. Every entry of $AB$ is the empty sum $0_{\mathbb{F}}$, so $(AB)_{\cdot, k} = 0_{m, 1}$; meanwhile $B_{\cdot, k}$ is $0$-by-$1$, so every entry of $A B_{\cdot, k}$ is likewise the empty sum $0_{\mathbb{F}}$, giving $A B_{\cdot, k} = 0_{m, 1} = (AB)_{\cdot, k}$.

Assume henceforth that $m, n, p \ge 1$, and fix $k \in \{1, \dots, p\}$. Because $AB$ is $m$-by-$p$, its $k$-th column $(AB)_{\cdot, k}$ is an $m$-by-$1$ matrix; because $A$ is $m$-by-$n$ and $B_{\cdot, k}$ is $n$-by-$1$, their product $A B_{\cdot, k}$ is also an $m$-by-$1$ matrix ([[Chapter 3 - Matrices]]). Fix an arbitrary row index $j \in \{1, \dots, m\}$. By definition of column slices and matrix multiplication:
$$
\begin{gather}
((AB)_{\cdot, k})_{j, 1} = (AB)_{j, k} = \sum_{r=1}^n A_{j, r} B_{r, k} \tag{1}
\end{gather}
$$
Meanwhile, the $(j, 1)$-entry of $A B_{\cdot, k}$ is:
$$
\begin{gather}
(A B_{\cdot, k})_{j, 1} = \sum_{r=1}^n A_{j, r} (B_{\cdot, k})_{r, 1} = \sum_{r=1}^n A_{j, r} B_{r, k} \tag{2}
\end{gather}
$$
Because step 1 and step 2 are equal for every $j \in \{1, \dots, m\}$ and both $(AB)_{\cdot, k}$ and $A B_{\cdot, k}$ are $m$-by-$1$ matrices, $(AB)_{\cdot, k} = A B_{\cdot, k}$.

---
# Proposition 2
Consider first the boundary cases for $j \in \{1, \dots, m\}$:

- **Empty Row Index Set ($m = 0$):** If $m = 0$, then $\{1, \dots, m\}$ is empty, so $(AB)_{j, \cdot} = A_{j, \cdot} B$ holds vacuously.
- **Zero Column Count ($p = 0$ with $m \ge 1$):** Fix $j \in \{1, \dots, m\}$. Both $(AB)_{j, \cdot}$ and $A_{j, \cdot} B$ are $1$-by-$0$ matrices, hence both equal the unique empty $1$-by-$0$ matrix.
- **Zero Inner Dimension ($n = 0$ with $m, p \ge 1$):** Fix $j \in \{1, \dots, m\}$. Every entry of $(AB)_{j, \cdot}$ and $A_{j, \cdot} B$ equals the empty sum $0_{\mathbb{F}}$, so both equal $0_{1, p}$.

Assume henceforth that $m, n, p \ge 1$, and fix $j \in \{1, \dots, m\}$. Both $(AB)_{j, \cdot}$ and $A_{j, \cdot} B$ are $1$-by-$p$ matrices ([[Chapter 3 - Matrices]]). Fix an arbitrary column index $k \in \{1, \dots, p\}$. By definition of row slices and matrix multiplication:
$$
\begin{gather}
((AB)_{j, \cdot})_{1, k} = (AB)_{j, k} = \sum_{r=1}^n A_{j, r} B_{r, k} \tag{3}
\end{gather}
$$
Meanwhile, the $(1, k)$-entry of $A_{j, \cdot} B$ is:
$$
\begin{gather}
(A_{j, \cdot} B)_{1, k} = \sum_{r=1}^n (A_{j, \cdot})_{1, r} B_{r, k} = \sum_{r=1}^n A_{j, r} B_{r, k} \tag{4}
\end{gather}
$$
Because step 3 and step 4 are equal for every $k \in \{1, \dots, p\}$ and both $(AB)_{j, \cdot}$ and $A_{j, \cdot} B$ are $1$-by-$p$ matrices, $(AB)_{j, \cdot} = A_{j, \cdot} B$.
$$\textbf{Q.E.D.}$$