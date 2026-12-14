---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $m, c, n$ be nonnegative integers, and let $C$ be an $m$-by-$c$ [[Chapter 3 - Matrices|matrix]] and $R$ be a $c$-by-$n$ matrix with entries in $\mathbb{F}$. Taking $m = c = n = 2$ over $\mathbb{F}$ with $C = \begin{pmatrix} 1_{\mathbb{F}} & 0_{\mathbb{F}} \\ 1_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix}$ and $R = \begin{pmatrix} 1_{\mathbb{F}} & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix}$—for which $(CR)_{\cdot, 2} = \begin{pmatrix} 1_{\mathbb{F}} \\ 1_{\mathbb{F}} + 1_{\mathbb{F}} \end{pmatrix} = 1_{\mathbb{F}} C_{\cdot, 1} + 1_{\mathbb{F}} C_{\cdot, 2}$ and $(CR)_{2, \cdot} = \begin{pmatrix} 1_{\mathbb{F}} & 1_{\mathbb{F}} + 1_{\mathbb{F}} \end{pmatrix} = 1_{\mathbb{F}} R_{1, \cdot} + 1_{\mathbb{F}} R_{2, \cdot}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
# Proposition 1
Consider first the boundary cases for $k \in \{1, \dots, n\}$:

- **Empty Column Index Set ($n = 0$):** If $n = 0$, then $\{1, \dots, n\}$ is empty, so the statement holds vacuously.
- **Zero Row Count ($m = 0$ with $n \ge 1$):** Fix $k \in \{1, \dots, n\}$. Then $(CR)_{\cdot, k}$ and every column $C_{\cdot, r}$ ($1 \le r \le c$) are the unique empty $0$-by-$1$ matrix, so $(CR)_{\cdot, k}$ equals the corresponding linear combination of columns of $C$.
- **Zero Inner Dimension ($c = 0$ with $m, n \ge 1$):** Fix $k \in \{1, \dots, n\}$. Every entry of $CR$ equals the empty sum $0_{\mathbb{F}}$, so $(CR)_{\cdot, k} = 0_{m, 1}$, which equals the empty linear combination of the $0$ columns of $C$ in $\mathbb{F}^{m, 1}$.

Assume henceforth that $m, c, n \ge 1$, and fix $k \in \{1, \dots, n\}$. By [[Proof of Columns and Rows of a Matrix Product|Proposition 1 on columns and rows of a matrix product]], column $k$ of $CR$ satisfies:
$$
\begin{gather}
(CR)_{\cdot, k} = C R_{\cdot, k} \tag{1}
\end{gather}
$$
Because $C$ is $m$-by-$c$ and $R_{\cdot, k}$ is the $c$-by-$1$ [[Chapter 3 - Matrices|column matrix]] with entries $R_{1, k}, \dots, R_{c, k}$, applying [[Proof of Matrix-Vector Products as Linear Combinations of Columns and Rows|Proposition 1 on matrix-vector products as linear combinations of columns and rows]] to step 1 gives:
$$
\begin{gather}
(CR)_{\cdot, k} = C R_{\cdot, k} = \sum_{r=1}^c R_{r, k} C_{\cdot, r} \tag{2}
\end{gather}
$$
Step 2 proves that column $k$ of $CR$ is a linear combination of the columns of $C$ with coefficients $R_{1, k}, \dots, R_{c, k}$ coming from column $k$ of $R$.

---
# Proposition 2
Consider first the boundary cases for $j \in \{1, \dots, m\}$:

- **Empty Row Index Set ($m = 0$):** If $m = 0$, then $\{1, \dots, m\}$ is empty, so the statement holds vacuously.
- **Zero Column Count ($n = 0$ with $m \ge 1$):** Fix $j \in \{1, \dots, m\}$. Then $(CR)_{j, \cdot}$ and every row $R_{r, \cdot}$ ($1 \le r \le c$) are the unique empty $1$-by-$0$ matrix, so $(CR)_{j, \cdot}$ equals the corresponding linear combination of rows of $R$.
- **Zero Inner Dimension ($c = 0$ with $m, n \ge 1$):** Fix $j \in \{1, \dots, m\}$. Every entry of $CR$ equals the empty sum $0_{\mathbb{F}}$, so $(CR)_{j, \cdot} = 0_{1, n}$, which equals the empty linear combination of the $0$ rows of $R$ in $\mathbb{F}^{1, n}$.

Assume henceforth that $m, c, n \ge 1$, and fix $j \in \{1, \dots, m\}$. By [[Proof of Columns and Rows of a Matrix Product|Proposition 2 on columns and rows of a matrix product]], row $j$ of $CR$ satisfies:
$$
\begin{gather}
(CR)_{j, \cdot} = C_{j, \cdot} R \tag{3}
\end{gather}
$$
Because $C_{j, \cdot}$ is the $1$-by-$c$ [[Chapter 3 - Matrices|row matrix]] with entries $C_{j, 1}, \dots, C_{j, c}$ and $R$ is $c$-by-$n$, applying [[Proof of Matrix-Vector Products as Linear Combinations of Columns and Rows|Proposition 2 on matrix-vector products as linear combinations of columns and rows]] to step 3 gives:
$$
\begin{gather}
(CR)_{j, \cdot} = C_{j, \cdot} R = \sum_{r=1}^c C_{j, r} R_{r, \cdot} \tag{4}
\end{gather}
$$
Step 4 proves that row $j$ of $CR$ is a linear combination of the rows of $R$ with coefficients $C_{j, 1}, \dots, C_{j, c}$ coming from row $j$ of $C$.
$$\textbf{Q.E.D.}$$