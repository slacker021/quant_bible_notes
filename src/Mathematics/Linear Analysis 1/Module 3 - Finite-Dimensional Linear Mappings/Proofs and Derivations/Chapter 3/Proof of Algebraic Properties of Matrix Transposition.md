---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $m, n, p$ be positive integers ($m, n, p \ge 1$; the boundary cases where any dimension is $0$ are also addressed in Proposition 2), let $A, B \in \mathbb{F}^{m, n}$ and $C \in \mathbb{F}^{n, p}$, and let $\lambda \in \mathbb{F}$. Recall from [[Chapter 3 - Matrices]] that for any $r$-by-$s$ matrix $M$, its transpose $M^{\mathrm{t}}$ is the $s$-by-$r$ matrix defined by $(M^{\mathrm{t}})_{k, j} := M_{j, k}$ for all $1 \le k \le s$ and $1 \le j \le r$ (and the unique empty $s$-by-$r$ matrix when $r = 0$ or $s = 0$). Taking $m = n = p = 2$ over $\mathbb{F}$ with $A = \begin{pmatrix} 1_{\mathbb{F}} & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix}$, $B = \begin{pmatrix} 1_{\mathbb{F}} & 0_{\mathbb{F}} \\ 0_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix}$, $C = \begin{pmatrix} 1_{\mathbb{F}} & 0_{\mathbb{F}} \\ 1_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix}$, and $\lambda := 1_{\mathbb{F}} + 1_{\mathbb{F}}$—where $(AC)^{\mathrm{t}} = \begin{pmatrix} 1_{\mathbb{F}} + 1_{\mathbb{F}} & 1_{\mathbb{F}} \\ 1_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix} = C^{\mathrm{t}} A^{\mathrm{t}}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
# Proposition 1
By [[Proof of Vector Space Structure and Dimension of Matrix Spaces|the vector space structure of matrix spaces]], $\mathbb{F}^{m, n}$ and $\mathbb{F}^{n, m}$ are vector spaces over $\mathbb{F}$. Define $\Phi : \mathbb{F}^{m, n} \to \mathbb{F}^{n, m}$ by $\Phi(X) := X^{\mathrm{t}}$ for all $X \in \mathbb{F}^{m, n}$.

1. **Additivity:** For arbitrary $A, B \in \mathbb{F}^{m, n}$, both $(A + B)^{\mathrm{t}}$ and $A^{\mathrm{t}} + B^{\mathrm{t}}$ lie in $\mathbb{F}^{n, m}$. For every $k \in \{1, \dots, n\}$ and $j \in \{1, \dots, m\}$, the definitions of [[Chapter 3 - Matrices|transpose and matrix addition]] give:
$$
\begin{gather}
((A + B)^{\mathrm{t}})_{k, j} = (A + B)_{j, k} = A_{j, k} + B_{j, k} = (A^{\mathrm{t}})_{k, j} + (B^{\mathrm{t}})_{k, j} = (A^{\mathrm{t}} + B^{\mathrm{t}})_{k, j} \tag{1}
\end{gather}
$$
Because step 1 holds for all $k$ and $j$, $\Phi(A + B) = (A + B)^{\mathrm{t}} = A^{\mathrm{t}} + B^{\mathrm{t}} = \Phi(A) + \Phi(B)$.
2. **Homogeneity:** For arbitrary $\lambda \in \mathbb{F}$ and $A \in \mathbb{F}^{m, n}$, both $(\lambda A)^{\mathrm{t}}$ and $\lambda A^{\mathrm{t}}$ lie in $\mathbb{F}^{n, m}$. For every $k \in \{1, \dots, n\}$ and $j \in \{1, \dots, m\}$, the definitions of [[Chapter 3 - Matrices|transpose and scalar multiplication]] give:
$$
\begin{gather}
((\lambda A)^{\mathrm{t}})_{k, j} = (\lambda A)_{j, k} = \lambda A_{j, k} = \lambda (A^{\mathrm{t}})_{k, j} = (\lambda A^{\mathrm{t}})_{k, j} \tag{2}
\end{gather}
$$
Because step 2 holds for all $k$ and $j$, $\Phi(\lambda A) = (\lambda A)^{\mathrm{t}} = \lambda A^{\mathrm{t}} = \lambda \Phi(A)$. Together with additivity, this establishes $\Phi \in \mathcal{L}(\mathbb{F}^{m, n}, \mathbb{F}^{n, m})$ as a [[Chapter 1 - Vector Space of Linear Maps|linear map]].
3. **Involution:** For any $A \in \mathbb{F}^{m, n}$, $(A^{\mathrm{t}})^{\mathrm{t}}$ is an $m$-by-$n$ matrix, and for every $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, n\}$:
$$
\begin{gather}
((A^{\mathrm{t}})^{\mathrm{t}})_{j, k} = (A^{\mathrm{t}})_{k, j} = A_{j, k} \tag{3}
\end{gather}
$$
Because step 3 holds for all $j$ and $k$, $(A^{\mathrm{t}})^{\mathrm{t}} = A$.

---
# Proposition 2
Allowing $m, n, p$ to be arbitrary nonnegative integers, let $A$ be $m$-by-$n$ and $C$ be $n$-by-$p$. Then $AC$ is $m$-by-$p$, so $(AC)^{\mathrm{t}}$ is $p$-by-$m$; likewise $C^{\mathrm{t}}$ is $p$-by-$n$ and $A^{\mathrm{t}}$ is $n$-by-$m$, so $C^{\mathrm{t}} A^{\mathrm{t}}$ is defined and is $p$-by-$m$.

- **Boundary Case ($m = 0$, $p = 0$, or $n = 0$):** If $m = 0$ or $p = 0$, both $(AC)^{\mathrm{t}}$ and $C^{\mathrm{t}} A^{\mathrm{t}}$ are the unique empty $p$-by-$m$ matrix. If $m, p \ge 1$ and $n = 0$, then every entry of $AC$ and of $C^{\mathrm{t}} A^{\mathrm{t}}$ equals the empty sum $0_{\mathbb{F}}$, so both $(AC)^{\mathrm{t}}$ and $C^{\mathrm{t}} A^{\mathrm{t}}$ equal $0_{p, m}$.
- **General Case ($m, n, p \ge 1$):** Fix arbitrary $k \in \{1, \dots, p\}$ and $j \in \{1, \dots, m\}$. By the definitions of [[Chapter 3 - Matrices|transpose and matrix multiplication]] and commutativity of multiplication in $\mathbb{F}$:
$$
\begin{align}
((AC)^{\mathrm{t}})_{k, j} &= (AC)_{j, k} \\[2mm]
&= \sum_{r=1}^n A_{j, r} C_{r, k} \\[2mm]
&= \sum_{r=1}^n C_{r, k} A_{j, r} \\[2mm]
&= \sum_{r=1}^n (C^{\mathrm{t}})_{k, r} (A^{\mathrm{t}})_{r, j} \\[2mm]
&= (C^{\mathrm{t}} A^{\mathrm{t}})_{k, j} \tag{4}
\end{align}
$$
Because step 4 holds for all $k \in \{1, \dots, p\}$ and $j \in \{1, \dots, m\}$ and both $(AC)^{\mathrm{t}}$ and $C^{\mathrm{t}} A^{\mathrm{t}}$ are $p$-by-$m$ matrices, $(AC)^{\mathrm{t}} = C^{\mathrm{t}} A^{\mathrm{t}}$.
$$\textbf{Q.E.D.}$$