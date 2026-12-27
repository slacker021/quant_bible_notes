---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $m$ and $n$ be positive integers ($m, n \ge 1$), and let $A \in \mathbb{F}^{m, n}$ be an $m$-by-$n$ matrix with entries in $\mathbb{F}$ whose [[Chapter 3 - Matrices|column rank]] is $c \ge 1$. Taking $m = 2$, $n = 3$, and $A = \begin{pmatrix} 1_{\mathbb{F}} & 0_{\mathbb{F}} & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 1_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix} \in \mathbb{F}^{2, 3}$—whose column rank is $c = 2$ and which factors as $CR = \begin{pmatrix} 1_{\mathbb{F}} & 0_{\mathbb{F}} \\ 0_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix} \begin{pmatrix} 1_{\mathbb{F}} & 0_{\mathbb{F}} & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 1_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously. Note that the hypothesis $c \ge 1$ excludes the boundary matrix $A = 0_{m, n}$ of column rank $0$, for which $\mathbb{F}^{m, c}$ and $\mathbb{F}^{c, n}$ are not [[Chapter 3 - Matrices|defined]] (whereas for $A \neq 0_{m, n}$, at least one column is nonzero, ensuring $c \ge 1$).

---
### Basis Reduction for the Column Space and Construction of $C$
By the [[Proof of Vector Space Structure and Dimension of Matrix Spaces|vector space structure and dimension of matrix spaces]], $\mathbb{F}^{m, 1}$ is a vector space over $\mathbb{F}$ of dimension $m$. Each [[Chapter 3 - Matrices|column]] $A_{\cdot, 1}, \dots, A_{\cdot, n}$ of $A$ is an element of $\mathbb{F}^{m, 1}$. Let
$$
\begin{gather}
U := \operatorname{span}(A_{\cdot, 1}, \dots, A_{\cdot, n}) \subseteq \mathbb{F}^{m, 1} \tag{1}
\end{gather}
$$
denote the span of the columns of $A$ in $\mathbb{F}^{m, 1}$. Because [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]], $U$ is a subspace of $\mathbb{F}^{m, 1}$ (hence a vector space over $\mathbb{F}$) containing $A_{\cdot, 1}, \dots, A_{\cdot, n}$; being spanned by a finite list, $U$ is finite-dimensional. By definition of the [[Chapter 3 - Matrices|column rank]], $\dim U = c \ge 1$.

Because the finite list $A_{\cdot, 1}, \dots, A_{\cdot, n}$ lies in $U$ and spans $U$ in step 1, [[Proof that Every Spanning List Contains a Basis|every spanning list contains a basis]], so some sublist of $A_{\cdot, 1}, \dots, A_{\cdot, n}$ is a basis of $U$. By [[Proof of Invariance of Basis Length|invariance of basis length]], every basis of $U$ has length $\dim U = c$. Denote this basis sublist of columns by:
$$
\begin{gather}
v_1, \dots, v_c \in \mathbb{F}^{m, 1} \tag{2}
\end{gather}
$$
Form the $m$-by-$c$ matrix $C \in \mathbb{F}^{m, c}$ whose $r$-th column is $C_{\cdot, r} := v_r$ for each $r \in \{1, \dots, c\}$ (specifically, $C_{j, r} := (v_r)_{j, 1}$ for all $1 \le j \le m$ and $1 \le r \le c$).

---
### Construction of $R$ and Verification of $A = CR$
Fix an arbitrary column index $k \in \{1, \dots, n\}$. By step 1, $A_{\cdot, k} \in U$. Because $C_{\cdot, 1}, \dots, C_{\cdot, c}$ is the basis of $U$ in step 2, the [[Proof of the Unique Representation Criterion for a Basis|unique representation criterion for a basis]] guarantees the existence of unique scalars $R_{1, k}, \dots, R_{c, k} \in \mathbb{F}$ such that:
$$
\begin{gather}
A_{\cdot, k} = \sum_{r=1}^c R_{r, k} C_{\cdot, r} \tag{3}
\end{gather}
$$
Because $k \in \{1, \dots, n\}$ was arbitrary, step 3 uniquely determines a scalar $R_{r, k} \in \mathbb{F}$ for each $r \in \{1, \dots, c\}$ and $k \in \{1, \dots, n\}$. Define $R \in \mathbb{F}^{c, n}$ to be the $c$-by-$n$ matrix whose entry in row $r$, column $k$ is this scalar $R_{r, k}$.

Because $C \in \mathbb{F}^{m, c}$ and $R \in \mathbb{F}^{c, n}$, the [[Chapter 3 - Matrices|matrix product]] $CR$ is defined and belongs to $\mathbb{F}^{m, n}$. For each $k \in \{1, \dots, n\}$, [[Proof of Matrix Multiplication as Linear Combinations of Columns and Rows|Proposition 1 on matrix multiplication as linear combinations of columns and rows]] implies that column $k$ of $CR$ is the linear combination of the columns of $C$ with coefficients coming from column $k$ of $R$; combining this with step 3 yields:
$$
\begin{gather}
(CR)_{\cdot, k} = \sum_{r=1}^c R_{r, k} C_{\cdot, r} = A_{\cdot, k} \tag{4}
\end{gather}
$$
Because step 4 holds for every $k \in \{1, \dots, n\}$ and both $CR$ and $A$ are $m$-by-$n$ matrices, $A = CR$.
$$\textbf{Q.E.D.}$$