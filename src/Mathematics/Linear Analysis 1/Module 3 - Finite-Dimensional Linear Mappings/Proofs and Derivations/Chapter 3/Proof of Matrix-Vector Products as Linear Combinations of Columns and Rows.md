---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $m, n, p$ be nonnegative integers, let $A$ be an $m$-by-$n$ [[Chapter 3 - Matrices|matrix]] with entries in $\mathbb{F}$, let $b$ be an $n$-by-$1$ column matrix with entries $b_{r, 1} := b_r \in \mathbb{F}$ ($1 \le r \le n$), let $a$ be a $1$-by-$n$ row matrix with entries $a_{1, r} := a_r \in \mathbb{F}$ ($1 \le r \le n$), and let $B$ be an $n$-by-$p$ matrix with entries in $\mathbb{F}$. Taking $m = n = p = 2$ over $\mathbb{F}$ with $A = B = \begin{pmatrix} 1_{\mathbb{F}} & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix}$, $b = \begin{pmatrix} 1_{\mathbb{F}} \\ 1_{\mathbb{F}} \end{pmatrix}$, and $a = \begin{pmatrix} 1_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix}$—where $Ab = \begin{pmatrix} 1_{\mathbb{F}} + 1_{\mathbb{F}} \\ 1_{\mathbb{F}} \end{pmatrix} = 1_{\mathbb{F}} A_{\cdot, 1} + 1_{\mathbb{F}} A_{\cdot, 2}$ and $aB = \begin{pmatrix} 1_{\mathbb{F}} & 1_{\mathbb{F}} + 1_{\mathbb{F}} \end{pmatrix} = 1_{\mathbb{F}} B_{1, \cdot} + 1_{\mathbb{F}} B_{2, \cdot}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
# Proposition 1
Consider first the boundary cases:

- **Zero Row Count ($m = 0$):** If $m = 0$, then $Ab$ is the unique empty $0$-by-$1$ matrix; likewise, every column $A_{\cdot, r}$ ($1 \le r \le n$) is the unique empty $0$-by-$1$ matrix, so the linear combination $\sum_{r=1}^n b_r A_{\cdot, r}$ (including the empty sum when $n = 0$) is also the unique empty $0$-by-$1$ matrix, whence $Ab = \sum_{r=1}^n b_r A_{\cdot, r}$.
- **Zero Column Count ($n = 0$ with $m \ge 1$):** If $n = 0$ and $m \ge 1$, then $b$ is the empty $0$-by-$1$ matrix, so every entry of $Ab$ equals the empty sum $0_{\mathbb{F}}$, matching the empty linear combination $0_{m, 1}$ of the $0$ columns of $A$ in $\mathbb{F}^{m, 1}$.

Assume henceforth that $m \ge 1$ and $n \ge 1$. Because $A \in \mathbb{F}^{m, n}$ and $b \in \mathbb{F}^{n, 1}$, both $Ab$ and $\sum_{r=1}^n b_r A_{\cdot, r}$ [[Chapter 3 - Matrices|belong to]] $\mathbb{F}^{m, 1}$. Fix an arbitrary row index $k \in \{1, \dots, m\}$. By definition of matrix multiplication:
$$
\begin{gather}
(Ab)_{k, 1} = \sum_{r=1}^n A_{k, r} b_r \tag{1}
\end{gather}
$$
Meanwhile, by the definitions of [[Chapter 3 - Matrices|matrix addition, scalar multiplication, and column slices]], together with commutativity of multiplication in $\mathbb{F}$:
$$
\begin{gather}
\left(\sum_{r=1}^n b_r A_{\cdot, r}\right)_{k, 1} = \sum_{r=1}^n b_r (A_{\cdot, r})_{k, 1} = \sum_{r=1}^n b_r A_{k, r} = \sum_{r=1}^n A_{k, r} b_r \tag{2}
\end{gather}
$$
Comparing step 1 and step 2 shows that $Ab$ and $\sum_{r=1}^n b_r A_{\cdot, r}$ agree in row $k$ for every $k \in \{1, \dots, m\}$. Because both are $m$-by-$1$ matrices, $Ab = b_1 A_{\cdot, 1} + \cdots + b_n A_{\cdot, n}$.

---
# Proposition 2
Consider first the boundary cases:

- **Zero Column Count ($p = 0$):** If $p = 0$, then $aB$ is the unique empty $1$-by-$0$ matrix; likewise, every row $B_{r, \cdot}$ ($1 \le r \le n$) is the unique empty $1$-by-$0$ matrix, so the linear combination $\sum_{r=1}^n a_r B_{r, \cdot}$ (including the empty sum when $n = 0$) is also the unique empty $1$-by-$0$ matrix, whence $aB = \sum_{r=1}^n a_r B_{r, \cdot}$.
- **Zero Row Count ($n = 0$ with $p \ge 1$):** If $n = 0$ and $p \ge 1$, then $a$ is the empty $1$-by-$0$ matrix, so every entry of $aB$ equals the empty sum $0_{\mathbb{F}}$, matching the empty linear combination $0_{1, p}$ of the $0$ rows of $B$ in $\mathbb{F}^{1, p}$.

Assume henceforth that $n \ge 1$ and $p \ge 1$. Because $a \in \mathbb{F}^{1, n}$ and $B \in \mathbb{F}^{n, p}$, both $aB$ and $\sum_{r=1}^n a_r B_{r, \cdot}$ [[Chapter 3 - Matrices|belong to]] $\mathbb{F}^{1, p}$. Fix an arbitrary column index $k \in \{1, \dots, p\}$. By definition of matrix multiplication:
$$
\begin{gather}
(aB)_{1, k} = \sum_{r=1}^n a_r B_{r, k} \tag{3}
\end{gather}
$$
Meanwhile, by the definitions of [[Chapter 3 - Matrices|matrix addition, scalar multiplication, and row slices]]:
$$
\begin{gather}
\left(\sum_{r=1}^n a_r B_{r, \cdot}\right)_{1, k} = \sum_{r=1}^n a_r (B_{r, \cdot})_{1, k} = \sum_{r=1}^n a_r B_{r, k} \tag{4}
\end{gather}
$$
Comparing step 3 and step 4 shows that $aB$ and $\sum_{r=1}^n a_r B_{r, \cdot}$ agree in column $k$ for every $k \in \{1, \dots, p\}$. Because both are $1$-by-$p$ matrices, $aB = a_1 B_{1, \cdot} + \cdots + a_n B_{n, \cdot}$.
$$\textbf{Q.E.D.}$$