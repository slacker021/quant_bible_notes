---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $n \ge 1$ be a positive integer, and let $A = (v_1 \;\cdots\; v_n) \in \mathbb{F}^{n,n}$ be an $n \times n$ [[Chapter 3 - Matrices|square matrix]] over $\mathbb{F}$ with columns $v_1, \dots, v_n \in \mathbb{F}^n$. Let $\delta : (\mathbb{F}^n)^n \to \mathbb{F}$ denote the [[Chapter 3 - Determinants|column determinant form]] $\delta(u_1, \dots, u_n) := \det(u_1 \;\cdots\; u_n)$, so $\delta \in (\mathbb{F}^n)^{(n)}_{\mathrm{alt}}$ is an alternating $n$-linear form on $\mathbb{F}^n$. For any statement involving two distinct columns or rows, assume $n \ge 2$ (for $n = 1$, no pair of distinct columns or rows exists).

Taking $n = 2$ and $A = \begin{pmatrix} 1 & 2 \\ 3 & 4 \end{pmatrix}$ ($\det A = -2$) supplies an explicit **Non-Vacuity Witness**: swapping columns yields $B = \begin{pmatrix} 2 & 1 \\ 4 & 3 \end{pmatrix}$ with $\det B = 2 = -\det A$; scaling row $1$ by $c = 5$ yields $\begin{pmatrix} 5 & 10 \\ 3 & 4 \end{pmatrix}$ with determinant $-10 = 5 \det A$; adding $2$ times column $1$ to column $2$ yields $\begin{pmatrix} 1 & 4 \\ 3 & 10 \end{pmatrix}$ with determinant $-2 = \det A$; and for $(m_1, m_2) = (2, 1) \in \operatorname{perm}_2$, $\operatorname{sign}(2, 1) = -1$ and $\det(v_2 \;\; v_1) = 2 = \operatorname{sign}(2, 1)\det A$.

---
### Part (a): Equal Columns or Equal Rows
First suppose that two distinct columns of $A$ are equal, so $v_j = v_k$ for some $j, k \in \{1, \dots, n\}$ with $j \neq k$. Because $\delta \in (\mathbb{F}^n)^{(n)}_{\mathrm{alt}}$, the [[Chapter 2 - Alternating Multilinear Forms|definition of an alternating multilinear form]] immediately gives
$$
\det A = \delta(v_1, \dots, v_n) = 0.
$$
Now suppose that two distinct rows $j$ and $k$ ($j \neq k$) of $A$ are equal. Then the $j$-th and $k$-th columns of $A^{\mathrm{t}}$ are equal. Applying the column case to $A^{\mathrm{t}}$ together with [[Proof of Determinant of Transpose, Dual, and Adjoint|the transpose determinant identity]] yields $\det A = \det(A^{\mathrm{t}}) = 0$.

---
### Part (b): Swapping Two Columns or Two Rows
First suppose that $B$ is obtained from $A$ by swapping two distinct columns $j$ and $k$ ($1 \le j < k \le n$), so
$$
B = (v_1 \;\cdots\; v_{j-1} \; v_k \; v_{j+1} \;\cdots\; v_{k-1} \; v_j \; v_{k+1} \;\cdots\; v_n).
$$
Because $\delta \in (\mathbb{F}^n)^{(n)}_{\mathrm{alt}}$, [[Proof of Sign Reversal Under Pairwise Slot Transposition|sign reversal under pairwise slot transposition]] implies
$$
\det B = \delta(v_1, \dots, v_k, \dots, v_j, \dots, v_n) = -\delta(v_1, \dots, v_j, \dots, v_k, \dots, v_n) = -\det A,
$$
and hence $\det A = -\det B$.

Now suppose that $B$ is obtained from $A$ by swapping two distinct rows $j$ and $k$ ($j \neq k$). Then $B^{\mathrm{t}}$ is obtained from $A^{\mathrm{t}}$ by swapping columns $j$ and $k$. By [[Proof of Determinant of Transpose, Dual, and Adjoint|the transpose determinant identity]] and the column case applied to $A^{\mathrm{t}}$,
$$
\det A = \det(A^{\mathrm{t}}) = -\det(B^{\mathrm{t}}) = -\det B.
$$

---
### Part (c): Scaling One Column or One Row
Fix $k \in \{1, \dots, n\}$ and $c \in \mathbb{F}$. First suppose that $B$ is obtained from $A$ by multiplying column $k$ by $c$, so $B = (v_1 \;\cdots\; v_{k-1} \; cv_k \; v_{k+1} \;\cdots\; v_n)$. By [[Chapter 2 - Alternating Multilinear Forms|linearity]] of $\delta \in (\mathbb{F}^n)^{(n)}_{\mathrm{alt}}$ in the $k$-th slot,
$$
\det B = \delta(v_1, \dots, cv_k, \dots, v_n) = c\,\delta(v_1, \dots, v_k, \dots, v_n) = c\,\det A.
$$
Now suppose that $B$ is obtained from $A$ by multiplying row $k$ by $c$. Then $B^{\mathrm{t}}$ is obtained from $A^{\mathrm{t}}$ by multiplying column $k$ by $c$. By [[Proof of Determinant of Transpose, Dual, and Adjoint|the transpose determinant identity]] and the column case applied to $A^{\mathrm{t}}$,
$$
\det B = \det(B^{\mathrm{t}}) = c\,\det(A^{\mathrm{t}}) = c\,\det A.
$$

---
### Part (d): Adding a Scalar Multiple of One Column to Another Column
Fix distinct indices $j, k \in \{1, \dots, n\}$ ($j \neq k$) and a scalar $c \in \mathbb{F}$. Let $B$ be obtained from $A$ by replacing column $j$ with $v_j + c v_k$ while leaving all other columns unchanged. By [[Chapter 2 - Alternating Multilinear Forms|linearity]] of $\delta$ in the $j$-th slot,
$$
\det B = \delta(v_1, \dots, v_j + c v_k, \dots, v_n) = \delta(v_1, \dots, v_j, \dots, v_n) + c\,\delta(v_1, \dots, v_k, \dots, v_n). \tag{1}
$$
In the second term on the right-hand side of step 1, the vector $v_k$ occupies both the $j$-th slot and the $k$-th slot (with $j \neq k$). Because $\delta \in (\mathbb{F}^n)^{(n)}_{\mathrm{alt}}$, $\delta(v_1, \dots, v_k, \dots, v_n) = 0$. Therefore step 1 reduces to $\det B = \delta(v_1, \dots, v_n) = \det A$.

---
### Part (e): Adding a Scalar Multiple of One Row to Another Row
Fix distinct indices $j, k \in \{1, \dots, n\}$ ($j \neq k$) and a scalar $c \in \mathbb{F}$. Let $B$ be obtained from $A$ by adding $c$ times row $k$ to row $j$ while leaving all other rows unchanged. Then $B^{\mathrm{t}}$ is obtained from $A^{\mathrm{t}}$ by adding $c$ times column $k$ to column $j$. Applying [[Proof of Determinant of Transpose, Dual, and Adjoint|the transpose determinant identity]] and Part (d) to $A^{\mathrm{t}}$ gives
$$
\det B = \det(B^{\mathrm{t}}) = \det(A^{\mathrm{t}}) = \det A.
$$

---
### Column Permutation Scaling
Let $(m_1, \dots, m_n) \in \operatorname{perm}_n$ be an arbitrary permutation of $(1, \dots, n)$. Because $\delta \in (\mathbb{F}^n)^{(n)}_{\mathrm{alt}}$, [[Proof of Permutation Equivariance of Alternating Multilinear Forms|permutation equivariance of alternating multilinear forms]] yields
$$
\det(v_{m_1} \;\cdots\; v_{m_n}) = \delta(v_{m_1}, \dots, v_{m_n}) = \operatorname{sign}(m_1, \dots, m_n)\,\delta(v_1, \dots, v_n) = \operatorname{sign}(m_1, \dots, m_n)\,\det A.
$$

$$
\textbf{Q.E.D.}
$$
