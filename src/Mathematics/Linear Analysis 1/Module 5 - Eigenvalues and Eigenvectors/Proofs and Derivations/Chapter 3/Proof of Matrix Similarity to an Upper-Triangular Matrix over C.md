---
dg-publish: true
---
Let $n \ge 1$ be a positive integer and let $B \in \mathbb{C}^{n, n}$ be a [[Chapter 3 - Matrices|square matrix]] with [[Chapter 1 - Scalar Fields and Coordinate Spaces|complex entries]]. Let $e_1, \dots, e_n$ denote the [[Chapter 2 - Bases|standard basis]] of [[Proof of Algebraic Properties of Fn|$\mathbb{C}^n$]]. Taking $n = 2$ and $B = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ with $A = \begin{pmatrix} 1 & 1 \\ -i & i \end{pmatrix}$—for which $A^{-1} B A = \begin{pmatrix} i & 0 \\ 0 & -i \end{pmatrix}$ is upper triangular, and $\widetilde{A} = \begin{pmatrix} 1 & 1 \\ i & -i \end{pmatrix}$ yields $\widetilde{A}^{-1} B \widetilde{A} = \begin{pmatrix} -i & 0 \\ 0 & i \end{pmatrix}$—supplies an explicit non-degenerate witness satisfying the corollary.

---
### Operator Realization and Basis Transformation
By [[Proof of Matrix-Representation Isomorphism|the matrix-representation isomorphism]], the coordinate map $T \mapsto \mathcal{M}\big(T, (e_1, \dots, e_n)\big)$ from $\mathcal{L}(\mathbb{C}^n)$ to $\mathbb{C}^{n, n}$ is an isomorphism, so there exists a unique linear operator $T \in \mathcal{L}(\mathbb{C}^n)$ satisfying:
$$
\begin{gather}
\mathcal{M}\big(T, (e_1, \dots, e_n)\big) = B. \tag{1}
\end{gather}
Applying Part 1 of [[Proof of Complex Upper- and Lower-Triangularizability|complex upper- and lower-triangularizability]] to $T \in \mathcal{L}(\mathbb{C}^n)$ yields a basis $u_1, \dots, u_n$ of $\mathbb{C}^n$ such that:
$$
\begin{gather}
U := \mathcal{M}\big(T, (u_1, \dots, u_n)\big) \in \mathbb{C}^{n, n} \tag{2}
\end{gather}
is upper triangular. Define the change-of-basis matrix:
$$
\begin{gather}
A := \mathcal{M}\big(I_{\mathbb{C}^n}, (u_1, \dots, u_n), (e_1, \dots, e_n)\big) \in \mathbb{C}^{n, n}. \tag{3}
\end{gather}
By [[Proof of Invertibility of Change-of-Basis Matrices|invertibility of change-of-basis matrices]], $A$ is invertible. Applying [[Proof of the Change-of-Basis Formula|the change-of-basis formula]] with step 1, step 2, and step 3 yields:
$$
\begin{gather}
A^{-1} B A = U, \tag{4}
\end{gather}
so $A^{-1} B A$ is upper triangular.

Similarly, applying Part 2 of [[Proof of Complex Upper- and Lower-Triangularizability|complex upper- and lower-triangularizability]] to $T \in \mathcal{L}(\mathbb{C}^n)$ yields a basis $\widetilde{u}_1, \dots, \widetilde{u}_n$ of $\mathbb{C}^n$ such that $\widetilde{U} := \mathcal{M}\big(T, (\widetilde{u}_1, \dots, \widetilde{u}_n)\big)$ is lower triangular; setting $\widetilde{A} := \mathcal{M}\big(I_{\mathbb{C}^n}, (\widetilde{u}_1, \dots, \widetilde{u}_n), (e_1, \dots, e_n)\big) \in \mathbb{C}^{n, n}$ produces an invertible matrix satisfying $\widetilde{A}^{-1} B \widetilde{A} = \widetilde{U}$, which is lower triangular by the exact same invocation of [[Proof of Invertibility of Change-of-Basis Matrices|invertibility of change-of-basis matrices]] and [[Proof of the Change-of-Basis Formula|the change-of-basis formula]].
$$\textbf{Q.E.D.}$$