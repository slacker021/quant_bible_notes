---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $M, n \in \mathbb{Z}_{\ge 1}$, and let $A \in \mathbb{F}^{M, n}$ be an $M$-by-$n$ matrix of rank $m := \operatorname{rank}(A) \ge 0$. Equip $\mathbb{F}^n$, $\mathbb{F}^M$, and $\mathbb{F}^m$ (when $m \ge 1$) with their [[Proof of Algebraic Properties of Fn|standard Euclidean]] [[Chapter 1 - Inner Products and Norms|inner products]]. Taking $\mathbb{F} = \mathbb{R}$, $M = 3$, $n = 2$, and
$$
A = \begin{pmatrix} 3 & 0 \\ 0 & 0 \\ 0 & 4 \end{pmatrix}
$$
of rank $m = 2$—which admits the reduced factorization $A = B D C^*$ with $B = \begin{pmatrix} 0 & 1 \\ 0 & 0 \\ 1 & 0 \end{pmatrix}$, $D = \begin{pmatrix} 4 & 0 \\ 0 & 3 \end{pmatrix}$, $C = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ and the full factorization $A = U \Sigma V^*$ with unitary $U = \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\ 1 & 0 & 0 \end{pmatrix}$, $\Sigma = \begin{pmatrix} 4 & 0 \\ 0 & 3 \\ 0 & 0 \end{pmatrix}$, and unitary $V = C$—supplies an explicit non-degenerate **Non-Vacuity Witness** satisfying both factorizations simultaneously.

---
### Boundary Case ($m = 0$, i.e., $A = 0_{M, n}$)
If $m = 0$, then $A = 0_{M, n}$ is the $M$-by-$n$ zero matrix. For the full singular value decomposition, taking the unitary identity matrices $U := I_M \in \mathbb{F}^{M, M}$ and $V := I_n \in \mathbb{F}^{n, n}$ together with the $M$-by-$n$ diagonal matrix $\Sigma := 0_{M, n}$ yields $A = U \Sigma V^*$. For the reduced factorization $A = B D C^*$, the hypothesis $m \ge 1$ is required so that the column counts of $B \in \mathbb{F}^{M, m}$ and $C \in \mathbb{F}^{n, m}$ and the size of $D \in \mathbb{F}^{m, m}$ are positive. Assume henceforth that $m \ge 1$.

---
### Part 1: Reduced Matrix Singular Value Decomposition ($A = B D C^*$)
Let $T \in \mathcal{L}(\mathbb{F}^n, \mathbb{F}^M)$ be the linear map defined by $T v := A v$ for all $v \in \mathbb{F}^n$ (identifying elements of $\mathbb{F}^n$ and $\mathbb{F}^M$ with column vectors), so that the matrix of $T$ with respect to the standard bases of $\mathbb{F}^n$ and $\mathbb{F}^M$ equals $A$. Because $\operatorname{rank}(A) = m$, the column space of $A$ has dimension $m$, whence $\dim \operatorname{range} T = m$.

By the [[Proof of Fundamental Subspace Bases and Uniqueness of Singular Values from an SVD|singular value decomposition for linear maps]], $T$ has $m$ positive singular values $s_1 \ge \dots \ge s_m > 0$, and there exist orthonormal lists $(e_1, \dots, e_m)$ in $\mathbb{F}^n$ and $(f_1, \dots, f_m)$ in $\mathbb{F}^M$ such that:
$$
\begin{gather}
A v = T v = \sum_{k=1}^m s_k \langle v, e_k \rangle_{\mathbb{F}^n} f_k \qquad (\forall v \in \mathbb{F}^n). \tag{1}
\end{gather}
$$
Define:
- $B \in \mathbb{F}^{M, m}$ to be the $M$-by-$m$ matrix with columns $f_1, \dots, f_m$ (orthonormal columns in $\mathbb{F}^M$);
- $D \in \mathbb{F}^{m, m}$ to be the $m$-by-$m$ diagonal matrix with diagonal entries $s_1, \dots, s_m > 0$;
- $C \in \mathbb{F}^{n, m}$ to be the $n$-by-$m$ matrix with columns $e_1, \dots, e_m$ (orthonormal columns in $\mathbb{F}^n$).

Let $(u_1, \dots, u_m)$ denote the standard basis of $\mathbb{F}^m$. For each $k \in \{1, \dots, m\}$, the definition of matrix-vector multiplication gives $C u_k = e_k$ and $D u_k = s_k u_k$, so $B(D u_k) = s_k B u_k = s_k f_k$. On the other hand, evaluating step 1 at $v = e_k$ and using the orthonormality relation $\langle e_k, e_j \rangle_{\mathbb{F}^n} = \delta_{kj}$ gives $A e_k = s_k f_k$. Hence:
$$
(A C - B D) u_k = A(C u_k) - B(D u_k) = A e_k - s_k f_k = s_k f_k - s_k f_k = 0_{\mathbb{F}^M} \qquad (\forall k \in \{1, \dots, m\}).
$$
Because $A C - B D$ vanishes on the basis $(u_1, \dots, u_m)$ of $\mathbb{F}^m$, it follows that $A C = B D$. Multiplying both sides on the right by the conjugate transpose $C^* \in \mathbb{F}^{m, n}$ gives:
$$
\begin{gather}
A C C^* = B D C^*. \tag{2}
\end{gather}
$$
Set $U_0 := \operatorname{span}(e_1, \dots, e_m) \subseteq \mathbb{F}^n$. Because $\mathbb{F}^n$ is finite-dimensional, [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement|the orthogonal complement decomposition]] yields $\mathbb{F}^n = U_0 \oplus U_0^\perp$.
1. For each $k \in \{1, \dots, m\}$, the $j$-th entry of $C^* e_k \in \mathbb{F}^m$ is $\sum_{i=1}^n \overline{(e_j)_i} (e_k)_i = \langle e_k, e_j \rangle_{\mathbb{F}^n} = \delta_{kj}$, so $C^* e_k = u_k$. Consequently, $C C^* e_k = C u_k = e_k$, and thus $A C C^* e_k = A e_k$. By linearity, $A C C^* v = A v$ for all $v \in U_0$.
2. For any $v \in U_0^\perp$, $\langle v, e_k \rangle_{\mathbb{F}^n} = 0_{\mathbb{F}}$ for all $k \in \{1, \dots, m\}$. Step 1 then gives $A v = 0_{\mathbb{F}^M}$, while the $k$-th entry of $C^* v$ is $\langle v, e_k \rangle_{\mathbb{F}^n} = 0_{\mathbb{F}}$, so $C^* v = 0_{\mathbb{F}^m}$ and $A C C^* v = 0_{\mathbb{F}^M} = A v$.

Because the matrices $A C C^*$ and $A$ agree on both $U_0$ and $U_0^\perp$, they agree on all of $\mathbb{F}^n = U_0 \oplus U_0^\perp$, so $A C C^* = A$. Substituting this into step 2 yields the reduced singular value decomposition:
$$
A = B D C^*.
$$

---
### Part 2: Full Matrix Singular Value Decomposition ($A = U \Sigma V^*$)
Because $(f_1, \dots, f_m)$ is an orthonormal list in the finite-dimensional inner product space $\mathbb{F}^M$ and $(e_1, \dots, e_m)$ is an orthonormal list in the finite-dimensional inner product space $\mathbb{F}^n$, [[Proof of Extension of an Orthonormal List to an Orthonormal Basis|extending an orthonormal list to an orthonormal basis]] produces vectors $f_{m+1}, \dots, f_M \in \mathbb{F}^M$ and $e_{m+1}, \dots, e_n \in \mathbb{F}^n$ such that $(f_1, \dots, f_M)$ is an orthonormal basis of $\mathbb{F}^M$ and $(e_1, \dots, e_n)$ is an orthonormal basis of $\mathbb{F}^n$.

Define:
- $U \in \mathbb{F}^{M, M}$ to be the $M$-by-$M$ matrix with columns $f_1, \dots, f_M$;
- $V \in \mathbb{F}^{n, n}$ to be the $n$-by-$n$ matrix with columns $e_1, \dots, e_n$;
- $\Sigma \in \mathbb{F}^{M, n}$ to be the $M$-by-$n$ diagonal matrix with $\Sigma_{k, k} := s_k$ for $1 \le k \le m$ and all other entries equal to $0_{\mathbb{F}}$.

Because the columns of $U$ form an orthonormal basis of $\mathbb{F}^M$ and the columns of $V$ form an orthonormal basis of $\mathbb{F}^n$, [[Proof of Equivalent Characterizations of Unitary Matrices|the characterization of unitary matrices]] implies that $U$ and $V$ are unitary matrices; in particular, $V V^* = I_n$.

Let $(\varepsilon_1, \dots, \varepsilon_n)$ be the standard basis of $\mathbb{F}^n$ and $(\tilde{\varepsilon}_1, \dots, \tilde{\varepsilon}_M)$ be the standard basis of $\mathbb{F}^M$. For each $k \in \{1, \dots, n\}$, $V \varepsilon_k = e_k$, and:
- if $1 \le k \le m$, step 1 gives $A V \varepsilon_k = A e_k = s_k f_k$, while $\Sigma \varepsilon_k = s_k \tilde{\varepsilon}_k$ gives $U \Sigma \varepsilon_k = s_k U \tilde{\varepsilon}_k = s_k f_k$;
- if $m < k \le n$, then $\langle e_k, e_j \rangle_{\mathbb{F}^n} = 0_{\mathbb{F}}$ for all $1 \le j \le m$, so step 1 gives $A V \varepsilon_k = A e_k = 0_{\mathbb{F}^M}$, while $\Sigma \varepsilon_k = 0_{\mathbb{F}^M}$ gives $U \Sigma \varepsilon_k = 0_{\mathbb{F}^M}$.

Thus $A V \varepsilon_k = U \Sigma \varepsilon_k$ for every $k \in \{1, \dots, n\}$, whence $A V = U \Sigma$. Multiplying on the right by $V^*$ and using $V V^* = I_n$ yields the full singular value decomposition:
$$
A = U \Sigma V^*.
$$
$$\textbf{Q.E.D.}$$