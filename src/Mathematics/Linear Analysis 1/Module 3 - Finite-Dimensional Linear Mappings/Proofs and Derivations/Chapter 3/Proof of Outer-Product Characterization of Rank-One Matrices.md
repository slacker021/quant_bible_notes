---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $m$ and $n$ be positive integers ($m, n \ge 1$), and let $A \in \mathbb{F}^{m, n}$ be a nonzero matrix ($A \neq 0_{m, n}$). Recall from [[Chapter 3 - Matrices|the definition of matrix rank]] that the rank of $A$ is its column rank $\dim \operatorname{span}(A_{\cdot, 1}, \dots, A_{\cdot, n})$ in [[Proof of Vector Space Structure and Dimension of Matrix Spaces|the vector space]] $\mathbb{F}^{m, 1}$. Taking $m = 2$, $n = 3$ over $\mathbb{F}$ with $A = \begin{pmatrix} 1_{\mathbb{F}} & 1_{\mathbb{F}} + 1_{\mathbb{F}} & 0_{\mathbb{F}} \\ 1_{\mathbb{F}} & 1_{\mathbb{F}} + 1_{\mathbb{F}} & 0_{\mathbb{F}} \end{pmatrix}$—which is nonzero, has rank $1$, and factors as $A_{j, k} = c_j d_k$ with $(c_1, c_2) = (1_{\mathbb{F}}, 1_{\mathbb{F}}) \in \mathbb{F}^2$ and $(d_1, d_2, d_3) = (1_{\mathbb{F}}, 1_{\mathbb{F}} + 1_{\mathbb{F}}, 0_{\mathbb{F}}) \in \mathbb{F}^3$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously. Note that the argument below applies uniformly at the boundaries $m = 1$ or $n = 1$ as well as for $m, n \ge 2$.

---
### Forward Direction ($\operatorname{rank}(A) = 1$ Implies Outer-Product Factorization)
Assume that $\operatorname{rank}(A) = 1$. Because the column rank of $A$ equals $c = 1 \ge 1$, [[Proof of Column-Row Factorization|column-row factorization]] guarantees the existence of an $m$-by-$1$ matrix $C \in \mathbb{F}^{m, 1}$ and a $1$-by-$n$ matrix $R \in \mathbb{F}^{1, n}$ such that:
$$
\begin{gather}
A = CR \tag{1}
\end{gather}
$$
Define $c := (c_1, \dots, c_m) \in \mathbb{F}^m$ by $c_j := C_{j, 1}$ for each $j \in \{1, \dots, m\}$, and define $d := (d_1, \dots, d_n) \in \mathbb{F}^n$ by $d_k := R_{1, k}$ for each $k \in \{1, \dots, n\}$. By [[Chapter 3 - Matrices|the definition of matrix multiplication]] applied to step 1, for every $j \in \{1, \dots, m\}$ and every $k \in \{1, \dots, n\}$:
$$
\begin{gather}
A_{j, k} = (CR)_{j, k} = \sum_{r=1}^1 C_{j, r} R_{r, k} = C_{j, 1} R_{1, k} = c_j d_k \tag{2}
\end{gather}
$$
Moreover, because $A \neq 0_{m, n}$, there exists $(j_0, k_0) \in \{1, \dots, m\} \times \{1, \dots, n\}$ with $c_{j_0} d_{k_0} = A_{j_0, k_0} \neq 0_{\mathbb{F}}$, forcing $c_{j_0} \neq 0_{\mathbb{F}}$ and $d_{k_0} \neq 0_{\mathbb{F}}$, so $c \in \mathbb{F}^m \setminus \{0_{\mathbb{F}^m}\}$ and $d \in \mathbb{F}^n \setminus \{0_{\mathbb{F}^n}\}$.

---
### Reverse Direction (Outer-Product Factorization of a Nonzero Matrix Implies $\operatorname{rank}(A) = 1$)
Conversely, assume there exist $c = (c_1, \dots, c_m) \in \mathbb{F}^m$ and $d = (d_1, \dots, d_n) \in \mathbb{F}^n$ such that:
$$
\begin{gather}
A_{j, k} = c_j d_k \qquad \text{for all } j \in \{1, \dots, m\} \text{ and } k \in \{1, \dots, n\} \tag{3}
\end{gather}
$$
Because $A \neq 0_{m, n}$, there exist indices $j_0 \in \{1, \dots, m\}$ and $k_0 \in \{1, \dots, n\}$ such that $A_{j_0, k_0} \neq 0_{\mathbb{F}}$. By step 3, $c_{j_0} d_{k_0} = A_{j_0, k_0} \neq 0_{\mathbb{F}}$, which forces both $c_{j_0} \neq 0_{\mathbb{F}}$ and $d_{k_0} \neq 0_{\mathbb{F}}$ (and hence $c \neq 0_{\mathbb{F}^m}$ and $d \neq 0_{\mathbb{F}^n}$).

Define the column vector $u \in \mathbb{F}^{m, 1}$ by $u_{j, 1} := c_j$ for every $j \in \{1, \dots, m\}$. Because $u_{j_0, 1} = c_{j_0} \neq 0_{\mathbb{F}}$, $u \neq 0_{m, 1}$. Consequently, the one-element list $(u)$ is linearly independent in $\mathbb{F}^{m, 1}$: if $\lambda \in \mathbb{F}$ satisfies $\lambda u = 0_{m, 1}$, then evaluating row $j_0$ yields $\lambda c_{j_0} = 0_{\mathbb{F}}$, and multiplying by $c_{j_0}^{-1}$ gives $\lambda = 0_{\mathbb{F}}$.

For each column index $k \in \{1, \dots, n\}$ and row index $j \in \{1, \dots, m\}$, step 3 gives:
$$
\begin{gather}
(A_{\cdot, k})_{j, 1} = A_{j, k} = c_j d_k = d_k u_{j, 1} = (d_k u)_{j, 1} \tag{4}
\end{gather}
$$
Step 4 shows that $A_{\cdot, k} = d_k u$ for every $k \in \{1, \dots, n\}$, so every column of $A$ lies in $\operatorname{span}(u)$. Because $\operatorname{span}(u)$ is a subspace of $\mathbb{F}^{m, 1}$, this yields:
$$
\begin{gather}
\operatorname{span}(A_{\cdot, 1}, \dots, A_{\cdot, n}) \subseteq \operatorname{span}(u) \tag{5}
\end{gather}
$$
Conversely, taking $k = k_0$ in step 4 gives $A_{\cdot, k_0} = d_{k_0} u$; because $d_{k_0} \neq 0_{\mathbb{F}}$, multiplying by $d_{k_0}^{-1}$ yields $u = d_{k_0}^{-1} A_{\cdot, k_0} \in \operatorname{span}(A_{\cdot, 1}, \dots, A_{\cdot, n})$, whence:
$$
\begin{gather}
\operatorname{span}(u) \subseteq \operatorname{span}(A_{\cdot, 1}, \dots, A_{\cdot, n}) \tag{6}
\end{gather}
$$
Combining step 5 and step 6 gives $\operatorname{span}(A_{\cdot, 1}, \dots, A_{\cdot, n}) = \operatorname{span}(u)$. Because $(u)$ is linearly independent in $\mathbb{F}^{m, 1}$ and spans $\operatorname{span}(A_{\cdot, 1}, \dots, A_{\cdot, n})$, $(u)$ is a basis of $\operatorname{span}(A_{\cdot, 1}, \dots, A_{\cdot, n})$ of length $1$. By [[Proof of Invariance of Basis Length|invariance of basis length]] and [[Chapter 3 - Matrices|the definition of rank]], $\operatorname{rank}(A) = 1$.
$$\textbf{Q.E.D.}$$