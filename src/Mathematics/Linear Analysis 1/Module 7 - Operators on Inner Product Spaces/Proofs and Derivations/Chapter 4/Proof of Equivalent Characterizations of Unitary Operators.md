---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ be a finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product space]] over $\mathbb{F}$ with additive identity $0_V \in V$, inner product $\langle \cdot, \cdot \rangle$, and induced norm $\|\cdot\|$, let $(e_1, \dots, e_n)$ be an [[Chapter 2 - Orthonormal Bases|orthonormal basis]] of $V$ with $n := \dim V \ge 0$, and let $S \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]]. Recall that $S$ is called a unitary operator if $S$ is an invertible isometry. Taking $V = \mathbb{R}^2$ with the Euclidean inner product, standard orthonormal basis $(e_1, e_2)$, and $S(x_1, x_2) := (-x_2, x_1)$—which is an invertible isometry with $S^{-1}(x_1, x_2) = (x_2, -x_1) = S^*(x_1, x_2)$, $S^* S = S S^* = I_{\mathbb{R}^2}$, orthonormal basis $(Se_1, Se_2) = ((0, 1), (-1, 0))$, orthonormal rows in $\mathcal{M}(S, (e_1, e_2))$, and unitary adjoint $S^*$—supplies an explicit **Non-Vacuity Witness** satisfying all six conditions (a)–(f) simultaneously.

---
### Boundary Case ($\dim V = 0$)
If $n = \dim V = 0$, then [[Proof of Uniqueness of Basis Classification|$V = \{0_V\}$]] and $S = I_V = S^* = S^{-1}$. Then $S$ is an invertible isometry, $S^* S = S S^* = I_V$, $S$ is invertible with $S^{-1} = S^*$, the empty list $()$ mapped by $S$ is the orthonormal basis $()$ of $V$, the empty $0$-by-$0$ matrix $\mathcal{M}(S, () )$ has no rows (which vacuously form an orthonormal basis of $\mathbb{F}^0$), and $S^* = I_V$ is unitary. Thus all six conditions (a)–(f) hold simultaneously. Assume henceforth that $n \ge 1$.

---
### (a) $\implies$ (b): Unitary Implies $S^* S = S S^* = I_V$
Suppose $S$ is a unitary operator, so $S$ is an invertible isometry. Because $S$ is an isometry, the [[Proof of Equivalent Characterizations of Isometries|equivalent characterizations of isometries]] give:
$$
\begin{gather}
S^* S = I_V. \tag{1}
\end{gather}
$$
Multiplying step 1 on the right by $S^{-1}$ yields $S^* = S^{-1}$. Multiplying on the left by $S$ then gives $S S^* = S S^{-1} = I_V$, so $S^* S = S S^* = I_V$.

---
### (b) $\implies$ (c): $S^* S = S S^* = I_V$ Implies $S$ Invertible with $S^{-1} = S^*$
Suppose $S^* S = S S^* = I_V$. By the definition of invertibility of a linear operator, $S$ is invertible and $S^{-1} = S^*$.

---
### (c) $\implies$ (d): $S^{-1} = S^*$ Implies Orthonormal Image Basis
Suppose $S$ is invertible and $S^{-1} = S^*$. Then $S^* S = S^{-1} S = I_V$. By the [[Proof of Equivalent Characterizations of Isometries|equivalent characterizations of isometries]], $(Se_1, \dots, Se_n)$ is an orthonormal list in $V$. Because the length of this list equals $n = \dim V$, the fact that [[Proof of Full-Length Orthonormal Lists Are Orthonormal Bases|full-length orthonormal lists are orthonormal bases]] implies that $(Se_1, \dots, Se_n)$ is an orthonormal basis of $V$.

---
### (d) $\implies$ (e): Orthonormal Image Basis Implies Orthonormal Matrix Rows
Suppose $(Se_1, \dots, Se_n)$ is an orthonormal basis of $V$. In particular, $(Se_1, \dots, Se_n)$ is an orthonormal list in $V$, so the [[Proof of Equivalent Characterizations of Isometries|equivalent characterizations of isometries]] imply that $S$ is an isometry. For any $v \in V$ with $Sv = 0_V$, $\|v\| = \|Sv\| = \|0_V\| = 0$, whence $v = 0_V$; thus $S$ is injective. Because $V$ is finite-dimensional, injectivity of $S$ implies [[Proof of Injectivity, Surjectivity, and Rank-Nullity Duality of the Adjoint|invertibility of $S$]], so $S$ is a unitary operator.

By the already-established implication (a) $\implies$ (b), $S S^* = I_V$. Applying the [[Proof of Algebraic Properties of the Adjoint|algebraic properties of the adjoint]] gives:
$$
(S^*)^* S^* = S S^* = I_V.
$$
By the [[Proof of Equivalent Characterizations of Isometries|equivalent characterizations of isometries]], $S^*$ is an isometry and the columns $c_1, \dots, c_n \in \mathbb{F}^n$ of $\mathcal{M}(S^*, (e_1, \dots, e_n))$ form an orthonormal list in $\mathbb{F}^n$ with respect to the Euclidean inner product. By the [[Proof of Matrix Representation of the Adjoint in Orthonormal Bases|matrix representation of the adjoint in orthonormal bases]], $\mathcal{M}(S^*, (e_1, \dots, e_n)) = \mathcal{M}(S, (e_1, \dots, e_n))^*$, so the $j$-th row $r_j \in \mathbb{F}^n$ of $\mathcal{M}(S, (e_1, \dots, e_n))$ satisfies $r_j = \overline{c_j}$ (entrywise complex conjugate) for each $j \in \{1, \dots, n\}$. Consequently, for all $j, k \in \{1, \dots, n\}$:
$$
\begin{gather}
\langle r_j, r_k \rangle_{\mathbb{F}^n} = \langle \overline{c_j}, \overline{c_k} \rangle_{\mathbb{F}^n} = \overline{\langle c_j, c_k \rangle_{\mathbb{F}^n}} = \begin{cases} 1 & \text{if } j = k, \\ 0 & \text{if } j \neq k. \end{cases} \tag{2}
\end{gather}
$$
Thus $(r_1, \dots, r_n)$ is an orthonormal list of length $n = \dim \mathbb{F}^n$ in $\mathbb{F}^n$. Because [[Proof of Full-Length Orthonormal Lists Are Orthonormal Bases|full-length orthonormal lists are orthonormal bases]], the rows of $\mathcal{M}(S, (e_1, \dots, e_n))$ form an orthonormal basis of $\mathbb{F}^n$.

---
### (e) $\implies$ (f): Orthonormal Matrix Rows Imply $S^*$ Is Unitary
Suppose the rows $r_1, \dots, r_n$ of $\mathcal{M}(S, (e_1, \dots, e_n))$ form an orthonormal basis of $\mathbb{F}^n$ with respect to the Euclidean inner product. By the [[Proof of Matrix Representation of the Adjoint in Orthonormal Bases|matrix representation of the adjoint in orthonormal bases]], the columns $c_1, \dots, c_n$ of $\mathcal{M}(S^*, (e_1, \dots, e_n))$ satisfy $c_j = \overline{r_j}$ for all $j \in \{1, \dots, n\}$. By the same conjugation identity as in step 2, $(c_1, \dots, c_n)$ is an orthonormal list in $\mathbb{F}^n$. By the [[Proof of Equivalent Characterizations of Isometries|equivalent characterizations of isometries]], $S^*$ is an isometry. As noted in the proof of (d) $\implies$ (e), every isometry on the finite-dimensional space $V$ is injective and hence invertible, so $S^*$ is a unitary operator.

---
### (f) $\implies$ (a): $S^*$ Unitary Implies $S$ Unitary
Suppose $S^*$ is a unitary operator. Applying the already-established chain (a) $\implies$ (b) $\implies$ (c) $\implies$ (d) $\implies$ (e) $\implies$ (f) to the unitary operator $S^*$ shows that $(S^*)^*$ is a unitary operator. By the [[Proof of Algebraic Properties of the Adjoint|algebraic properties of the adjoint]], $(S^*)^* = S$, so $S$ is a unitary operator.
$$\textbf{Q.E.D.}$$