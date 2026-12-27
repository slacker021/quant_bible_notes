---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $m$ and $n$ be positive integers ($m, n \ge 1$), and let $T \in \mathcal{L}(\mathbb{F}^{n, 1}, \mathbb{F}^{m, 1})$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]] between [[Chapter 3 - Matrices|column spaces]]. Taking $m = n = 2$ over $\mathbb{F}$ with $T\begin{pmatrix} x_1 \\ x_2 \end{pmatrix} := \begin{pmatrix} x_1 + x_2 \\ x_2 \end{pmatrix}$—represented by $A = \begin{pmatrix} 1_{\mathbb{F}} & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix} \in \mathbb{F}^{2, 2}$ so that $Tx = Ax$ for every $x \in \mathbb{F}^{2, 1}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously. (Note that at the degenerate boundary $m = 0$ or $n = 0$, every $x \in \mathbb{F}^{n, 1}$ maps to $0_{m, 1}$, matching $Ax$ for the unique empty $m$-by-$n$ matrix $A$.)

---
### Standard Column Bases and Identity of Coordinate Vectors
By [[Proof of Vector Space Structure and Dimension of Matrix Spaces|Proposition 2 on standard matrix units]], the $n$ standard matrix units $e_1^{(n)}, \dots, e_n^{(n)} \in \mathbb{F}^{n, 1}$ (where $(e_k^{(n)})_{r, 1} := 1_{\mathbb{F}}$ if $r = k$ and $0_{\mathbb{F}}$ otherwise) form a basis of $\mathbb{F}^{n, 1}$, and the $m$ standard matrix units $e_1^{(m)}, \dots, e_m^{(m)} \in \mathbb{F}^{m, 1}$ form a basis of $\mathbb{F}^{m, 1}$.

Let $x = \begin{pmatrix} x_1 \\ \vdots \\ x_n \end{pmatrix} \in \mathbb{F}^{n, 1}$ be arbitrary. As shown in [[Proof of Vector Space Structure and Dimension of Matrix Spaces|that same basis result]], $x$ expands uniquely in the basis $e_1^{(n)}, \dots, e_n^{(n)}$ as:
$$
\begin{gather}
x = \sum_{k=1}^n x_k e_k^{(n)} \tag{1}
\end{gather}
$$
By [[Chapter 4 - Invertibility and Isomorphisms|definition of the matrix of a vector]], step 1 implies that the coordinate column $\mathcal{M}(x) \in \mathbb{F}^{n, 1}$ of $x$ with respect to the basis $e_1^{(n)}, \dots, e_n^{(n)}$ equals $x$ itself:
$$
\begin{gather}
\mathcal{M}(x) = \begin{pmatrix} x_1 \\ \vdots \\ x_n \end{pmatrix} = x \tag{2}
\end{gather}
$$
Identically, for every $y \in \mathbb{F}^{m, 1}$, its coordinate column $\mathcal{M}(y) \in \mathbb{F}^{m, 1}$ with respect to the basis $e_1^{(m)}, \dots, e_m^{(m)}$ satisfies:
$$
\begin{gather}
\mathcal{M}(y) = y \tag{3}
\end{gather}
$$

---
### Matrix-Multiplication Formula
Define $A \in \mathbb{F}^{m, n}$ to be the [[Chapter 3 - Matrices|matrix of the linear map]] $T$ with respect to the bases $e_1^{(n)}, \dots, e_n^{(n)}$ of $\mathbb{F}^{n, 1}$ and $e_1^{(m)}, \dots, e_m^{(m)}$ of $\mathbb{F}^{m, 1}$:
$$
\begin{gather}
A := \mathcal{M}\big(T,\, (e_1^{(n)}, \dots, e_n^{(n)}),\, (e_1^{(m)}, \dots, e_m^{(m)})\big) \in \mathbb{F}^{m, n} \tag{4}
\end{gather}
$$
Let $x \in \mathbb{F}^{n, 1}$ be arbitrary. Applying step 3 to $y := Tx \in \mathbb{F}^{m, 1}$, invoking the [[Proof of Action of a Linear Map via Matrix Multiplication|matrix-multiplication action of a linear map]], and substituting step 2 and step 4 yields:
$$
\begin{gather}
Tx = \mathcal{M}(Tx) = \mathcal{M}(T)\mathcal{M}(x) = Ax \tag{5}
\end{gather}
$$
Because step 5 holds for every $x \in \mathbb{F}^{n, 1}$, $Tx = Ax$ for all $x \in \mathbb{F}^{n, 1}$, establishing existence.

---
### Uniqueness
Suppose $B \in \mathbb{F}^{m, n}$ also satisfies $Tx = Bx$ for every $x \in \mathbb{F}^{n, 1}$. Fix an arbitrary column index $k \in \{1, \dots, n\}$. Expressing [[Proof of Matrix-Vector Products as Linear Combinations of Columns and Rows|a matrix-vector product as a linear combination of the columns]] and using the definition of $e_k^{(n)}$ yields $B e_k^{(n)} = \sum_{r=1}^n (e_k^{(n)})_{r, 1} B_{\cdot, r} = B_{\cdot, k}$ and identically $A e_k^{(n)} = A_{\cdot, k}$. Evaluating both representations at $x := e_k^{(n)} \in \mathbb{F}^{n, 1}$ therefore gives:
$$
\begin{gather}
B_{\cdot, k} = B e_k^{(n)} = T e_k^{(n)} = A e_k^{(n)} = A_{\cdot, k} \tag{6}
\end{gather}
$$
Because step 6 holds for every $k \in \{1, \dots, n\}$, comparing row $j$ of both columns yields $B_{j, k} = (B_{\cdot, k})_{j, 1} = (A_{\cdot, k})_{j, 1} = A_{j, k}$ for all $j \in \{1, \dots, m\}$ and all $k \in \{1, \dots, n\}$, whence $B = A$. Therefore, $A \in \mathbb{F}^{m, n}$ is the unique matrix satisfying $Tx = Ax$ for every $x \in \mathbb{F}^{n, 1}$.
$$\textbf{Q.E.D.}$$