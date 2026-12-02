---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $m, n, p$ be nonnegative integers, let $A$ be an $m$-by-$n$ matrix and $B$ be an $n$-by-$p$ matrix with entries in $\mathbb{F}$ ([[Chapter 3 - Matrices]]), and let $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, p\}$. Taking $m = n = p = 2$ over $\mathbb{F}$ with $A = \begin{pmatrix} 1_{\mathbb{F}} & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix}$, $B = \begin{pmatrix} 1_{\mathbb{F}} & 0_{\mathbb{F}} \\ 1_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix}$, $j = 1$, and $k = 1$—where $(AB)_{1, 1} = 1_{\mathbb{F}} + 1_{\mathbb{F}} = A_{1, \cdot} B_{\cdot, 1}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($m = 0$, $p = 0$, or $n = 0$)
1. **Empty Row or Column Index Set ($m = 0$ or $p = 0$):** If $m = 0$ or $p = 0$, then $\{1, \dots, m\} \times \{1, \dots, p\}$ is empty, so the universal quantification over $1 \le j \le m$ and $1 \le k \le p$ holds vacuously.
2. **Zero Inner Dimension ($n = 0$ with $m, p \ge 1$):** Fix $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, p\}$. When $n = 0$, $A_{j, \cdot}$ is a $1$-by-$0$ matrix and $B_{\cdot, k}$ is a $0$-by-$1$ matrix. By definition of matrix multiplication ([[Chapter 3 - Matrices]]), both $(AB)_{j, k}$ and the $(1, 1)$-entry of $A_{j, \cdot} B_{\cdot, k}$ equal the empty sum $0_{\mathbb{F}}$, so under the canonical identification of a $1$-by-$1$ matrix with its sole entry, $(AB)_{j, k} = A_{j, \cdot} B_{\cdot, k}$.

---
### Direct Entry Comparison ($m, n, p \ge 1$)
Assume henceforth that $m \ge 1$, $n \ge 1$, and $p \ge 1$, and fix arbitrary $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, p\}$. By definition of matrix multiplication ([[Chapter 3 - Matrices]]):
$$
\begin{gather}
(AB)_{j, k} = \sum_{r=1}^n A_{j, r} B_{r, k} \tag{1}
\end{gather}
$$
By definition of row and column slices ([[Chapter 3 - Matrices]]), $A_{j, \cdot}$ is the $1$-by-$n$ matrix with $(1, r)$-entry $(A_{j, \cdot})_{1, r} = A_{j, r}$ for $1 \le r \le n$, and $B_{\cdot, k}$ is the $n$-by-$1$ matrix with $(r, 1)$-entry $(B_{\cdot, k})_{r, 1} = B_{r, k}$ for $1 \le r \le n$. Applying the definition of matrix multiplication to the product of the $1$-by-$n$ matrix $A_{j, \cdot}$ and the $n$-by-$1$ matrix $B_{\cdot, k}$ produces the $1$-by-$1$ matrix whose $(1, 1)$-entry is:
$$
\begin{gather}
(A_{j, \cdot} B_{\cdot, k})_{1, 1} = \sum_{r=1}^n (A_{j, \cdot})_{1, r} (B_{\cdot, k})_{r, 1} = \sum_{r=1}^n A_{j, r} B_{r, k} \tag{2}
\end{gather}
$$
Comparing step 1 and step 2 and invoking the convention identifying a $1$-by-$1$ matrix with its entry ([[Chapter 3 - Matrices]]) yields:
$$
\begin{gather}
(AB)_{j, k} = A_{j, \cdot} B_{\cdot, k} \tag{3}
\end{gather}
$$
Step 3 completes the proof for all $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, p\}$.
$$\textbf{Q.E.D.}$$