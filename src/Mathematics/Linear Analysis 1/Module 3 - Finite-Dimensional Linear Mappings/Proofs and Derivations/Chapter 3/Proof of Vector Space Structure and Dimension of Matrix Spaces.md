---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $m$ and $n$ be positive integers ($m, n \ge 1$), and let $\mathbb{F}^{m, n}$ denote the set of all $m$-by-$n$ matrices with entries in $\mathbb{F}$, equipped with [[Chapter 3 - Matrices|entrywise addition and scalar multiplication]] $(A + B)_{j, k} := A_{j, k} + B_{j, k}$ and $(\lambda A)_{j, k} := \lambda A_{j, k}$. Taking $m = 2$ and $n = 3$ over $\mathbb{F}$, the matrix $A := \begin{pmatrix} 1_{\mathbb{F}} & 0_{\mathbb{F}} & 0_{\mathbb{F}} \\ 0_{\mathbb{F}} & 1_{\mathbb{F}} & 0_{\mathbb{F}} \end{pmatrix} \in \mathbb{F}^{2, 3}$ has $(1, 1)$-entry $1_{\mathbb{F}} \neq 0_{\mathbb{F}}$ (hence is distinct from the all-zero array), supplying an explicit non-degenerate witness satisfying all hypotheses simultaneously. Note that at the boundary $m = 1$ and $n = 1$, every $1$-by-$1$ matrix is determined by its sole $(1, 1)$-entry in $\mathbb{F}$.

---
# Proposition 1
Because $A + B$ and $\lambda A$ are $m$-by-$n$ matrices with entries in $\mathbb{F}$ whenever $A, B \in \mathbb{F}^{m, n}$ and $\lambda \in \mathbb{F}$, $\mathbb{F}^{m, n}$ is closed under matrix addition and scalar multiplication. Recall that two matrices $X, Y \in \mathbb{F}^{m, n}$ are equal if and only if $X_{j, k} = Y_{j, k}$ for every $j \in \{1, \dots, m\}$ and every $k \in \{1, \dots, n\}$. Fix arbitrary $A, B, C \in \mathbb{F}^{m, n}$ and $\lambda, \mu \in \mathbb{F}$, and let $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, n\}$ be arbitrary:

1. **Commutativity of Addition:** By commutativity of addition in $\mathbb{F}$:
$$
\begin{gather}
(A + B)_{j, k} = A_{j, k} + B_{j, k} = B_{j, k} + A_{j, k} = (B + A)_{j, k} \tag{1}
\end{gather}
$$
Hence $A + B = B + A$.
2. **Associativity of Addition:** By associativity of addition in $\mathbb{F}$:
$$
\begin{gather}
((A + B) + C)_{j, k} = (A_{j, k} + B_{j, k}) + C_{j, k} = A_{j, k} + (B_{j, k} + C_{j, k}) = (A + (B + C))_{j, k} \tag{2}
\end{gather}
$$
Hence $(A + B) + C = A + (B + C)$.
3. **Additive Identity:** Define $0_{m, n} \in \mathbb{F}^{m, n}$ by $(0_{m, n})_{j, k} := 0_{\mathbb{F}}$ for all $j, k$. Then:
$$
\begin{gather}
(A + 0_{m, n})_{j, k} = A_{j, k} + 0_{\mathbb{F}} = A_{j, k} \tag{3}
\end{gather}
$$
Hence $A + 0_{m, n} = A$.
4. **Additive Inverse:** For each $A \in \mathbb{F}^{m, n}$, define $-A \in \mathbb{F}^{m, n}$ by $(-A)_{j, k} := -A_{j, k}$, where $-A_{j, k}$ is the additive inverse of $A_{j, k}$ in $\mathbb{F}$. Then:
$$
\begin{gather}
(A + (-A))_{j, k} = A_{j, k} + (-A_{j, k}) = 0_{\mathbb{F}} = (0_{m, n})_{j, k} \tag{4}
\end{gather}
$$
Hence $A + (-A) = 0_{m, n}$.
5. **Multiplicative Identity:** By the multiplicative identity axiom in $\mathbb{F}$:
$$
\begin{gather}
(1_{\mathbb{F}} A)_{j, k} = 1_{\mathbb{F}} A_{j, k} = A_{j, k} \tag{5}
\end{gather}
$$
Hence $1_{\mathbb{F}} A = A$.
6. **Associativity of Scalar Multiplication:** By associativity of multiplication in $\mathbb{F}$:
$$
\begin{gather}
((\lambda \mu) A)_{j, k} = (\lambda \mu) A_{j, k} = \lambda (\mu A_{j, k}) = (\lambda (\mu A))_{j, k} \tag{6}
\end{gather}
$$
Hence $(\lambda \mu) A = \lambda (\mu A)$.
7. **Distributive Properties:** By distributivity of multiplication over addition in $\mathbb{F}$:
$$
\begin{gather}
(\lambda (A + B))_{j, k} = \lambda (A_{j, k} + B_{j, k}) = \lambda A_{j, k} + \lambda B_{j, k} = (\lambda A + \lambda B)_{j, k} \tag{7}
\end{gather}
$$
and
$$
\begin{gather}
((\lambda + \mu) A)_{j, k} = (\lambda + \mu) A_{j, k} = \lambda A_{j, k} + \mu A_{j, k} = (\lambda A + \mu A)_{j, k} \tag{8}
\end{gather}
$$
Hence $\lambda (A + B) = \lambda A + \lambda B$ and $(\lambda + \mu) A = \lambda A + \mu A$.

Steps 1 through 8 verify all eight vector space axioms, proving that $\mathbb{F}^{m, n}$ is a vector space over $\mathbb{F}$.

---
# Proposition 2
For each $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, n\}$, define the standard matrix unit $E_{j, k} \in \mathbb{F}^{m, n}$ by:
$$
\begin{gather}
(E_{j, k})_{r, s} := \begin{cases} 1_{\mathbb{F}}, & \text{if } (r, s) = (j, k), \\ 0_{\mathbb{F}}, & \text{if } (r, s) \neq (j, k), \end{cases} \qquad (1 \le r \le m,\; 1 \le s \le n) \tag{9}
\end{gather}
$$
Because $m, n \ge 1$, the list of all $E_{j, k}$ ordered lexicographically by $(j, k)$ has length $mn \ge 1$. These matrices are pairwise distinct: if $(j, k) \neq (r, s)$, then $(E_{j, k})_{j, k} = 1_{\mathbb{F}} \neq 0_{\mathbb{F}} = (E_{r, s})_{j, k}$.

1. **Spanning Property:** Let $A \in \mathbb{F}^{m, n}$ be arbitrary. Consider the linear combination $\sum_{j=1}^m \sum_{k=1}^n A_{j, k} E_{j, k} \in \mathbb{F}^{m, n}$. For arbitrary $r \in \{1, \dots, m\}$ and $s \in \{1, \dots, n\}$, step 9 gives:
$$
\begin{gather}
\left(\sum_{j=1}^m \sum_{k=1}^n A_{j, k} E_{j, k}\right)_{r, s} = \sum_{j=1}^m \sum_{k=1}^n A_{j, k} (E_{j, k})_{r, s} = A_{r, s} \cdot 1_{\mathbb{F}} = A_{r, s} \tag{10}
\end{gather}
$$
Because step 10 holds for every $(r, s)$, $A = \sum_{j=1}^m \sum_{k=1}^n A_{j, k} E_{j, k}$, proving that the list $(E_{j, k})$ spans $\mathbb{F}^{m, n}$.
2. **Linear Independence:** Suppose scalars $c_{j, k} \in \mathbb{F}$ ($1 \le j \le m$, $1 \le k \le n$) satisfy:
$$
\begin{gather}
\sum_{j=1}^m \sum_{k=1}^n c_{j, k} E_{j, k} = 0_{m, n} \tag{11}
\end{gather}
$$
Evaluating the $(r, s)$-entry of both sides of step 11 for arbitrary $r \in \{1, \dots, m\}$ and $s \in \{1, \dots, n\}$ via step 9 yields:
$$
\begin{gather}
c_{r, s} = \sum_{j=1}^m \sum_{k=1}^n c_{j, k} (E_{j, k})_{r, s} = (0_{m, n})_{r, s} = 0_{\mathbb{F}} \tag{12}
\end{gather}
$$
Because step 12 gives $c_{r, s} = 0_{\mathbb{F}}$ for all $r, s$, the list $(E_{j, k})$ is linearly independent in $\mathbb{F}^{m, n}$.

Therefore $(E_{j, k})$ is a basis of $\mathbb{F}^{m, n}$ of length $mn$, so $\mathbb{F}^{m, n}$ is finite-dimensional and [[Proof of Invariance of Basis Length|invariance of basis length]] establishes $\dim \mathbb{F}^{m, n} = mn$.
$$\textbf{Q.E.D.}$$