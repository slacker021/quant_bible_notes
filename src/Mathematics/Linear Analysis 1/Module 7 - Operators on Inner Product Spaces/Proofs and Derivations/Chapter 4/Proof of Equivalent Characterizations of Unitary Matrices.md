---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $n \ge 1$ be a positive integer, let $\mathbb{F}^n$ be equipped with the [[Chapter 1 - Inner Products and Norms|Euclidean inner product]] $\langle u, w \rangle := \sum_{r=1}^n u_r \overline{w_r}$ and induced Euclidean norm $\|v\| := \sqrt{\langle v, v \rangle}$, and let $Q \in \mathbb{F}^{n,n}$ be an $n$-by-$n$ matrix with conjugate transpose $Q^*$ ($Q^*_{j,k} = \overline{Q_{k,j}}$) and $n$-by-$n$ identity matrix $I$. Elements of $\mathbb{F}^n$ are identified with $n$-by-$1$ column vectors, and $(e_1, \dots, e_n)$ denotes the standard orthonormal basis of $\mathbb{F}^n$. Let $T \in \mathcal{L}(\mathbb{F}^n)$ be the linear operator defined by $Tv := Qv$ for all $v \in \mathbb{F}^n$, so that its [[Chapter 3 - Matrices|matrix representation]] is $\mathcal{M}(T, (e_1, \dots, e_n)) = Q$. Because $(e_1, \dots, e_n)$ is an orthonormal basis of $\mathbb{F}^n$, the [[Proof of Matrix Representation of the Adjoint in Orthonormal Bases|matrix representation of the adjoint in orthonormal bases]] gives $\mathcal{M}(T^*, (e_1, \dots, e_n)) = Q^*$, so $T^* v = Q^* v$ for all $v \in \mathbb{F}^n$.

Taking $n = 2$, $\mathbb{F} = \mathbb{R}$, and
$$
Q = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}
$$
supplies an explicit **Non-Vacuity Witness**: its columns $(0, 1)$ and $(-1, 0)$ form an orthonormal list in $\mathbb{R}^2$, its rows $(0, -1)$ and $(1, 0)$ form an orthonormal list in $\mathbb{R}^2$, $\|Q(x_1, x_2)\| = \|(-x_2, x_1)\| = \|(x_1, x_2)\|$ for all $(x_1, x_2) \in \mathbb{R}^2$, and $Q^* Q = Q^T Q = I = Q Q^T = Q Q^*$.

The equivalence of the four conditions (a) $Q$ is unitary (its columns form an orthonormal list in $\mathbb{F}^n$), (b) the rows of $Q$ form an orthonormal list in $\mathbb{F}^n$, (c) $\|Qv\| = \|v\|$ for all $v \in \mathbb{F}^n$, and (d) $Q^* Q = Q Q^* = I$ is established below.

---
### (a) $\implies$ (d): Orthonormal Columns Imply $Q^* Q = Q Q^* = I$
Suppose the columns $q_1, \dots, q_n \in \mathbb{F}^n$ of $Q$ form an orthonormal list in $\mathbb{F}^n$, so $\langle q_k, q_j \rangle = \delta_{kj}$ for all $j, k \in \{1, \dots, n\}$. For every $j, k \in \{1, \dots, n\}$, the $(j, k)$-entry of $Q^* Q$ is
$$
\begin{gather}
(Q^* Q)_{j,k} = \sum_{r=1}^n (Q^*)_{j,r} Q_{r,k} = \sum_{r=1}^n Q_{r,k} \overline{Q_{r,j}} = \langle q_k, q_j \rangle = \delta_{kj} = I_{j,k}. \tag{1}
\end{gather}
$$
Step 1 implies $Q^* Q = I$. Passing to the associated operator $T \in \mathcal{L}(\mathbb{F}^n)$ via the [[Chapter 3 - Matrices|injective matrix representation map]], $T^* T = I_{\mathcal{L}(\mathbb{F}^n)}$. If $v \in \ker(T)$, then $Tv = 0$ and hence $v = T^* T v = T^*(0) = 0$, so $T$ is injective. Because $\mathbb{F}^n$ is finite-dimensional, injectivity of $T$ implies that $T$ is [[Chapter 3 - Invertibility and Isomorphisms|invertible]]. Multiplying $T^* T = I_{\mathcal{L}(\mathbb{F}^n)}$ on the right by $T^{-1}$ gives $T^* = T^{-1}$, whence $T T^* = T T^{-1} = I_{\mathcal{L}(\mathbb{F}^n)}$. Taking matrices with respect to $(e_1, \dots, e_n)$ yields $Q Q^* = I$. Therefore $Q^* Q = Q Q^* = I$.

---
### (d) $\implies$ (c): $Q^* Q = Q Q^* = I$ Implies Norm Preservation
Suppose $Q^* Q = Q Q^* = I$. Then $T^* T = I_{\mathcal{L}(\mathbb{F}^n)}$. For every $v \in \mathbb{F}^n$, the defining property of the adjoint gives
$$
\|Qv\|^2 = \|Tv\|^2 = \langle Tv, Tv \rangle = \langle T^* T v, v \rangle = \langle v, v \rangle = \|v\|^2.
$$
Because both $\|Qv\|$ and $\|v\|$ are nonnegative real numbers, taking square roots gives $\|Qv\| = \|v\|$ for every $v \in \mathbb{F}^n$.

---
### (c) $\implies$ (a): Norm Preservation Implies Orthonormal Columns
Suppose $\|Qv\| = \|v\|$ for every $v \in \mathbb{F}^n$, so $\|Tv\| = \|v\|$ for all $v \in \mathbb{F}^n$. By the [[Proof of Algebraic Properties of the Adjoint|algebraic properties of the adjoint]], the operator $I_{\mathcal{L}(\mathbb{F}^n)} - T^* T$ is self-adjoint, and for every $v \in \mathbb{F}^n$,
$$
\langle (I_{\mathcal{L}(\mathbb{F}^n)} - T^* T)v, v \rangle = \langle v, v \rangle - \langle T^* T v, v \rangle = \|v\|^2 - \langle Tv, Tv \rangle = \|v\|^2 - \|Tv\|^2 = 0.
$$
By [[Proof of Real and Complex Quadratic-Form Vanishing for Self-Adjoint Operators|quadratic-form vanishing for self-adjoint operators]], $I_{\mathcal{L}(\mathbb{F}^n)} - T^* T = 0_{\mathcal{L}(\mathbb{F}^n)}$, i.e., $T^* T = I_{\mathcal{L}(\mathbb{F}^n)}$. Because the $k$-th column of $Q$ is $q_k = Qe_k = Te_k$ for each $k \in \{1, \dots, n\}$, every pair $j, k \in \{1, \dots, n\}$ satisfies
$$
\langle q_k, q_j \rangle = \langle Te_k, Te_j \rangle = \langle T^* T e_k, e_j \rangle = \langle e_k, e_j \rangle = \delta_{kj}.
$$
Thus the columns $q_1, \dots, q_n$ of $Q$ form an orthonormal list in $\mathbb{F}^n$, so $Q$ is a unitary matrix.

---
### (d) $\iff$ (b): $Q^* Q = Q Q^* = I$ If and Only If Rows Are Orthonormal
Let $r_1, \dots, r_n \in \mathbb{F}^n$ denote the rows of $Q$, so $r_j = (Q_{j,1}, \dots, Q_{j,n})$ for each $j \in \{1, \dots, n\}$. For all $j, k \in \{1, \dots, n\}$, the $(j, k)$-entry of $Q Q^*$ is
$$
\begin{gather}
(Q Q^*)_{j,k} = \sum_{m=1}^n Q_{j,m} (Q^*)_{m,k} = \sum_{m=1}^n Q_{j,m} \overline{Q_{k,m}} = \langle r_j, r_k \rangle. \tag{2}
\end{gather}
$$
If (d) holds, then $Q Q^* = I$, so step 2 gives $\langle r_j, r_k \rangle = I_{j,k} = \delta_{jk}$ for all $j, k \in \{1, \dots, n\}$. Hence $r_1, \dots, r_n$ form an orthonormal list in $\mathbb{F}^n$, proving (d) $\implies$ (b).

Conversely, suppose (b) holds, so $\langle r_j, r_k \rangle = \delta_{jk}$ for all $j, k \in \{1, \dots, n\}$. By step 2, $(Q Q^*)_{j,k} = \delta_{jk} = I_{j,k}$ for all $j, k \in \{1, \dots, n\}$, so $Q Q^* = I$. Passing to $T \in \mathcal{L}(\mathbb{F}^n)$ gives $T T^* = I_{\mathcal{L}(\mathbb{F}^n)}$. If $v \in \ker(T^*)$, then $T^* v = 0$ and hence $v = T(T^* v) = T(0) = 0$, so $T^*$ is injective. Because $\mathbb{F}^n$ is finite-dimensional, $T^*$ is [[Chapter 3 - Invertibility and Isomorphisms|invertible]]. Multiplying $T T^* = I_{\mathcal{L}(\mathbb{F}^n)}$ on the left by $(T^*)^{-1}$ gives $T = (T^*)^{-1}$, whence $T^* T = (T^*)^{-1} T^* = I_{\mathcal{L}(\mathbb{F}^n)}$. Taking matrices with respect to $(e_1, \dots, e_n)$ yields $Q^* Q = I$. Combined with $Q Q^* = I$, this proves (b) $\implies$ (d).

Combining (a) $\implies$ (d) $\implies$ (c) $\implies$ (a) and (d) $\iff$ (b) establishes the full equivalence (a) $\iff$ (b) $\iff$ (c) $\iff$ (d).
$$\textbf{Q.E.D.}$$
