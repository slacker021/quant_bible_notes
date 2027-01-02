---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $n \ge 1$ be a positive integer, and let $A \in \mathbb{F}^{n,n}$ be an $n$-by-$n$ [[Chapter 3 - Matrices|matrix]] with columns $v_1, \dots, v_n \in \mathbb{F}^n$. Let $(e_1, \dots, e_n)$ denote the standard basis of $\mathbb{F}^n$. When $n \ge 2$, for each $j, k \in \{1, \dots, n\}$, let $A^{(j,k)} \in \mathbb{F}^{n-1, n-1}$ denote the $(n - 1)$-by-$(n - 1)$ submatrix obtained from $A$ by deleting row $j$ and column $k$, and define the $(j, k)$-cofactor of $A$ by
$$
C_{j,k}(A) := (-1)^{j+k} \det A^{(j,k)}. \tag{1}
$$
Define the classical adjugate $\operatorname{adj}(A) \in \mathbb{F}^{n,n}$ by $\bigl(\operatorname{adj}(A)\bigr)_{k,j} := C_{j,k}(A)$ for all $j, k \in \{1, \dots, n\}$ when $n \ge 2$, and by $\operatorname{adj}(A) := (1)$ when $n = 1$.

Taking $n = 2$, $A = \begin{pmatrix} 2 & 1 \\ 1 & 3 \end{pmatrix}$, and $b = (5, 5)^{\mathrm{t}}$ supplies an explicit **Non-Vacuity Witness**: $\det A = 2 \cdot 3 - 1 \cdot 1 = 5 \neq 0$, $\operatorname{adj}(A) = \begin{pmatrix} 3 & -1 \\ -1 & 2 \end{pmatrix}$ satisfies $A \operatorname{adj}(A) = \operatorname{adj}(A) A = 5 I_2$, and $x = (2, 1)^{\mathrm{t}}$ satisfies $Ax = b$ with $x_1 = \det(A_{[1 \leftarrow b]})/\det A = 10/5 = 2$ and $x_2 = \det(A_{[2 \leftarrow b]})/\det A = 5/5 = 1$.

---
### Laplace Cofactor Expansion ($n \ge 2$)
Assume $n \ge 2$ and fix a column index $k \in \{1, \dots, n\}$. Expressing the $k$-th column of $A$ in the standard basis gives $v_k = \sum_{j=1}^n A_{j,k} e_j$. Because the determinant of an $n$-by-$n$ matrix is an [[Chapter 3 - Determinants|alternating multilinear form in its columns]], linearity in the $k$-th column yields
$$
\det A = \det(v_1, \dots, v_{k-1}, v_k, v_{k+1}, \dots, v_n) = \sum_{j=1}^n A_{j,k} \det(v_1, \dots, v_{k-1}, e_j, v_{k+1}, \dots, v_n). \tag{2}
$$

Fix $j \in \{1, \dots, n\}$ and set $B_{j,k} := (v_1, \dots, v_{k-1}, e_j, v_{k+1}, \dots, v_n) \in \mathbb{F}^{n,n}$. Move column $k$ (which equals $e_j$) to the first column position by $k - 1$ adjacent column swaps (with columns $k - 1, k - 2, \dots, 1$), and then move row $j$ to the first row position by $j - 1$ adjacent row swaps (with rows $j - 1, j - 2, \dots, 1$). Let $\widetilde{B} \in \mathbb{F}^{n,n}$ denote the resulting matrix. Since each column swap and each row swap [[Chapter 3 - Determinants|reverses the sign of the determinant]],
$$
\det B_{j,k} = (-1)^{(k-1)+(j-1)} \det \widetilde{B} = (-1)^{j+k} \det \widetilde{B}. \tag{3}
$$
In $\widetilde{B}$, the first column is $e_1 = (1, 0, \dots, 0)^{\mathrm{t}}$ (so $\widetilde{B}_{1,1} = 1$ and $\widetilde{B}_{i_1, 1} = 0$ for all $i_1 \neq 1$), while deleting row $1$ and column $1$ of $\widetilde{B}$ leaves the remaining $n - 1$ rows and $n - 1$ columns of $A$ in their original relative order, namely $A^{(j,k)}$. By [[Chapter 3 - Determinants|the permutation formula for the determinant]],
$$
\det \widetilde{B} = \sum_{(i_1, \dots, i_n) \in \operatorname{perm}_n} \operatorname{sign}(i_1, \dots, i_n)\, \widetilde{B}_{i_1, 1} \widetilde{B}_{i_2, 2} \cdots \widetilde{B}_{i_n, n}.
$$
Every summand with $i_1 \neq 1$ vanishes because $\widetilde{B}_{i_1, 1} = 0$. When $i_1 = 1$, the map $(1, i_2, \dots, i_n) \mapsto (i_2 - 1, \dots, i_n - 1)$ is a bijection onto $\operatorname{perm}_{n-1}$; moreover, $1$ precedes every $i_r > 1$ and thus contributes zero inversions, so by the [[Chapter 2 - Alternating Multilinear Forms|inversion-count definition of permutation sign]], $\operatorname{sign}(1, i_2, \dots, i_n) = \operatorname{sign}(i_2 - 1, \dots, i_n - 1)$. Writing $m_s := i_{s+1} - 1$ for $s \in \{1, \dots, n - 1\}$ and noting $\widetilde{B}_{i_{s+1}, s+1} = \bigl(A^{(j,k)}\bigr)_{m_s, s}$ gives
$$
\det \widetilde{B} = \sum_{(m_1, \dots, m_{n-1}) \in \operatorname{perm}_{n-1}} \operatorname{sign}(m_1, \dots, m_{n-1}) \bigl(A^{(j,k)}\bigr)_{m_1, 1} \cdots \bigl(A^{(j,k)}\bigr)_{m_{n-1}, n-1} = \det A^{(j,k)}. \tag{4}
$$
Combining steps 1, 2, 3, and 4 establishes the column cofactor expansion
$$
\det A = \sum_{j=1}^n A_{j,k} C_{j,k}(A) \quad \text{for every } k \in \{1, \dots, n\}. \tag{5}
$$

To deduce row cofactor expansion, fix a row index $j \in \{1, \dots, n\}$ and apply step 5 to the transpose $A^{\mathrm{t}}$ along column $j$. Since $(A^{\mathrm{t}})_{k,j} = A_{j,k}$ and $(A^{\mathrm{t}})^{(k,j)} = \bigl(A^{(j,k)}\bigr)^{\mathrm{t}}$, [[Chapter 3 - Determinants|invariance of the determinant under transposition]] gives $C_{k,j}(A^{\mathrm{t}}) = (-1)^{k+j}\det\bigl((A^{(j,k)})^{\mathrm{t}}\bigr) = C_{j,k}(A)$. Hence
$$
\det A = \det(A^{\mathrm{t}}) = \sum_{k=1}^n (A^{\mathrm{t}})_{k,j} C_{k,j}(A^{\mathrm{t}}) = \sum_{k=1}^n A_{j,k} C_{j,k}(A) \quad \text{for every } j \in \{1, \dots, n\}. \tag{6}
$$

---
### Classical Adjugate Identity
If $n = 1$, then $A = (A_{1,1})$, $\operatorname{adj}(A) = (1)$, and $A\operatorname{adj}(A) = \operatorname{adj}(A)A = (A_{1,1}) = (\det A)I_1$.

Assume now that $n \ge 2$, and let $i, j \in \{1, \dots, n\}$. The $(i, j)$-entry of $A \operatorname{adj}(A)$ is
$$
\bigl(A \operatorname{adj}(A)\bigr)_{i,j} = \sum_{k=1}^n A_{i,k} \bigl(\operatorname{adj}(A)\bigr)_{k,j} = \sum_{k=1}^n A_{i,k} C_{j,k}(A). \tag{7}
$$
- If $i = j$, step 7 equals $\sum_{k=1}^n A_{i,k} C_{i,k}(A) = \det A$ by step 6.
- If $i \neq j$, let $\widehat{A} \in \mathbb{F}^{n,n}$ be the matrix obtained from $A$ by replacing row $j$ with row $i$ while leaving all other rows unchanged. Because rows $i$ and $j$ of $\widehat{A}$ are equal, the [[Chapter 3 - Determinants|equal-row property of determinants]] gives $\det \widehat{A} = 0$. On the other hand, deleting row $j$ from $\widehat{A}$ produces the same submatrices as deleting row $j$ from $A$, so $\widehat{A}^{(j,k)} = A^{(j,k)}$ and hence $C_{j,k}(\widehat{A}) = C_{j,k}(A)$ for every $k \in \{1, \dots, n\}$. Applying step 6 to $\widehat{A}$ along row $j$ yields
  $$
  0 = \det \widehat{A} = \sum_{k=1}^n \widehat{A}_{j,k} C_{j,k}(\widehat{A}) = \sum_{k=1}^n A_{i,k} C_{j,k}(A) = \bigl(A \operatorname{adj}(A)\bigr)_{i,j}.
  $$
Thus $\bigl(A \operatorname{adj}(A)\bigr)_{i,j} = (\det A)\delta_{i,j}$ for all $i, j \in \{1, \dots, n\}$, so $A \operatorname{adj}(A) = (\det A)I_n$.

Similarly, the $(i, j)$-entry of $\operatorname{adj}(A) A$ is
$$
\bigl(\operatorname{adj}(A) A\bigr)_{i,j} = \sum_{k=1}^n \bigl(\operatorname{adj}(A)\bigr)_{i,k} A_{k,j} = \sum_{k=1}^n A_{k,j} C_{k,i}(A). \tag{8}
$$
- If $i = j$, step 8 equals $\sum_{k=1}^n A_{k,i} C_{k,i}(A) = \det A$ by step 5.
- If $i \neq j$, let $\widetilde{A} \in \mathbb{F}^{n,n}$ be obtained from $A$ by replacing column $i$ with column $j$. Then columns $i$ and $j$ of $\widetilde{A}$ are equal, so the [[Chapter 3 - Determinants|equal-column property of determinants]] gives $\det \widetilde{A} = 0$, whereas $C_{k,i}(\widetilde{A}) = C_{k,i}(A)$ for all $k \in \{1, \dots, n\}$. Applying step 5 to $\widetilde{A}$ along column $i$ yields $\bigl(\operatorname{adj}(A) A\bigr)_{i,j} = 0$.
Thus $\operatorname{adj}(A) A = (\det A) I_n$.

---
### Cramer's Rule
Suppose now that $\det A \neq 0$ and $b \in \mathbb{F}^n$. By the [[Chapter 3 - Determinants|invertibility criterion for the determinant]], $A$ is invertible, and the linear system $Ax = b$ has a [[Chapter 4 - Invertibility and Isomorphisms|unique solution]] $x = A^{-1}b = (x_1, \dots, x_n)^{\mathrm{t}} \in \mathbb{F}^n$. For each $k \in \{1, \dots, n\}$, let $A_{[k \leftarrow b]} := (v_1, \dots, v_{k-1}, b, v_{k+1}, \dots, v_n) \in \mathbb{F}^{n,n}$ denote the matrix obtained from $A$ by replacing its $k$-th column $v_k$ with $b$.

Since $Ax = b$ means $b = \sum_{m=1}^n x_m v_m$, substituting this expansion into the $k$-th column of $A_{[k \leftarrow b]}$ and using the fact that the determinant is an [[Chapter 3 - Determinants|alternating multilinear form in its columns]] gives
$$
\begin{aligned}
\det A_{[k \leftarrow b]} &= \det\!\left(v_1, \dots, v_{k-1}, \sum_{m=1}^n x_m v_m, v_{k+1}, \dots, v_n\right) \\
&= \sum_{m=1}^n x_m \det(v_1, \dots, v_{k-1}, v_m, v_{k+1}, \dots, v_n) \\
&= x_k \det(v_1, \dots, v_{k-1}, v_k, v_{k+1}, \dots, v_n) \\
&= x_k \det A,
\end{aligned}
$$
because for every $m \neq k$, the matrix $(v_1, \dots, v_{k-1}, v_m, v_{k+1}, \dots, v_n)$ has two equal columns (columns $m$ and $k$) and therefore [[Chapter 3 - Determinants|zero determinant]]. Dividing by $\det A \neq 0$ yields
$$
x_k = \frac{\det A_{[k \leftarrow b]}}{\det A} \quad \text{for every } k \in \{1, \dots, n\}.
$$

$$
\textbf{Q.E.D.}
$$
