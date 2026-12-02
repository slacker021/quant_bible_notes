---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), and let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = \mathbb{F}^2$ ($n = 2$) over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with the nilpotent shift $N(x_1, x_2) := (x_2, 0_{\mathbb{F}})$ ($\operatorname{tr} N = 0_{\mathbb{F}}$) and the projection $P(x_1, x_2) := (x_1, 0_{\mathbb{F}})$ ($\operatorname{tr} P = 1_{\mathbb{F}} = \dim\operatorname{range} P$), together with the standard inner product on $\mathbb{F}^2$ ([[Chapter 1 - Inner Products and Norms]]) where $T(x_1, x_2) := (i x_1, 2x_2)$ over $\mathbb{C}$ satisfies $\operatorname{tr}(T') = 2 + i = \operatorname{tr} T$ and $\operatorname{tr}(T^*) = 2 - i = \overline{\operatorname{tr} T}$, supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

If $n = 0$, then $V = \{0_V\}$ ([[Chapter 3 - Dimension]]), so $\mathcal{L}(V) = \{0_{\mathcal{L}(V)}\}$ and $V' = \{0_{V'}\}$. Every operator on $\{0_V\}$ is both nilpotent and a projection of range dimension $0$, and its trace is the empty sum $0_{\mathbb{F}}$; hence $\operatorname{tr} N = 0_{\mathbb{F}}$, $\operatorname{tr} P = 0 = \dim\operatorname{range} P$, $\operatorname{tr}(T') = 0_{\mathbb{F}} = \operatorname{tr} T$, and $\operatorname{tr}(T^*) = 0_{\mathbb{F}} = \overline{\operatorname{tr} T}$. Assume henceforth that $n \ge 1$.

---
### Part 1 (Trace of a Nilpotent Operator)
Suppose $N \in \mathcal{L}(V)$ is nilpotent ([[Chapter 1 - Generalized Eigenvectors and Nilpotent Operators]]). Because $n \ge 1$, [[Proof of Strictly Upper-Triangular Matrix Representation of a Nilpotent Operator]] yields a basis $\mathcal{B} = (v_1, \dots, v_n)$ of $V$ with respect to which the matrix $\mathcal{M}(N, \mathcal{B}) \in \mathbb{F}^{n \times n}$ ([[Chapter 3 - Matrices]]) is strictly upper-triangular; that is,
$$
\begin{gather}
\mathcal{M}(N, \mathcal{B})_{k,k} = 0_{\mathbb{F}} \quad \text{for all } k \in \{1, \dots, n\}. \tag{1}
\end{gather}
Because the trace of a linear operator equals the sum of the diagonal entries of its matrix with respect to any basis of $V$, step 1 gives
$$
\begin{gather}
\operatorname{tr} N = \sum_{k=1}^n \mathcal{M}(N, \mathcal{B})_{k,k} = \sum_{k=1}^n 0_{\mathbb{F}} = 0_{\mathbb{F}}. \tag{2}
\end{gather}

---
### Part 2 (Trace of a Projection Operator)
Suppose $P \in \mathcal{L}(V)$ is a projection, meaning $P^2 = P$. For any $u \in \operatorname{range} P$, writing $u = P v$ for some $v \in V$ gives $P u = P^2 v = P v = u$. For any $v \in V$, the decomposition $v = P v + (v - P v)$ satisfies $P v \in \operatorname{range} P$ and $P(v - P v) = P v - P^2 v = 0_V$, so $v - P v \in \operatorname{null} P$; moreover, if $w \in \operatorname{range} P \cap \operatorname{null} P$, then $w = P w = 0_V$. Hence
$$
\begin{gather}
V = \operatorname{range} P \oplus \operatorname{null} P \tag{3}
\end{gather}
by [[Chapter 3 - Subspaces, Sums, and Direct Sums]] and [[Chapter 2 - Null Spaces and Ranges]].

Set $r := \dim\operatorname{range} P$ and $m := \dim\operatorname{null} P$; by step 3 and [[Chapter 3 - Dimension]], $r + m = n$. Let $(u_1, \dots, u_r)$ be a basis of $\operatorname{range} P$ and $(w_1, \dots, w_m)$ be a basis of $\operatorname{null} P$ (allowing either tuple to be empty when $r = 0$ or $m = 0$). By step 3 and [[Chapter 2 - Bases]], the concatenated tuple $\mathcal{B} := (u_1, \dots, u_r, w_1, \dots, w_m)$ is a basis of $V$. Because $P u_j = u_j$ for every $j \in \{1, \dots, r\}$ and $P w_\ell = 0_V$ for every $\ell \in \{1, \dots, m\}$, the diagonal entries of $\mathcal{M}(P, \mathcal{B})$ are $1_{\mathbb{F}}$ in the first $r$ positions and $0_{\mathbb{F}}$ in the last $m$ positions. Summing the diagonal entries yields
$$
\begin{gather}
\operatorname{tr} P = \sum_{j=1}^r 1_{\mathbb{F}} + \sum_{\ell=1}^m 0_{\mathbb{F}} = r \cdot 1_{\mathbb{F}} = \dim\operatorname{range} P. \tag{4}
\end{gather}

---
### Part 3 (Trace of a Dual Operator)
Let $T' \in \mathcal{L}(V')$ denote the dual map of $T$ on the dual space $V'$ ([[Chapter 6 - Duality]]). Fix any basis $\mathcal{B} = (v_1, \dots, v_n)$ of $V$, and let $\mathcal{B}' = (\varphi_1, \dots, \varphi_n)$ be the corresponding dual basis of $V'$ ([[Chapter 6 - Duality]]). By the matrix-transpose identity for dual maps in [[Chapter 6 - Duality]],
$$
\begin{gather}
\mathcal{M}(T', \mathcal{B}') = \big(\mathcal{M}(T, \mathcal{B})\big)^T. \tag{5}
\end{gather}
In particular, $\mathcal{M}(T', \mathcal{B}')_{k,k} = \mathcal{M}(T, \mathcal{B})_{k,k}$ for every $k \in \{1, \dots, n\}$. Summing over $k \in \{1, \dots, n\}$ yields
$$
\begin{gather}
\operatorname{tr}(T') = \sum_{k=1}^n \mathcal{M}(T', \mathcal{B}')_{k,k} = \sum_{k=1}^n \mathcal{M}(T, \mathcal{B})_{k,k} = \operatorname{tr} T. \tag{6}
\end{gather}

---
### Part 4 (Trace of an Adjoint Operator)
Suppose $V$ is equipped with an inner product $\langle \cdot, \cdot \rangle$ over $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ ([[Chapter 1 - Inner Products and Norms]]), and let $T^* \in \mathcal{L}(V)$ be the adjoint of $T$ ([[Chapter 1 - Self-Adjoint and Normal Operators]]). By [[Chapter 2 - Orthonormal Bases]], $V$ admits an orthonormal basis $\mathcal{E} = (e_1, \dots, e_n)$. By [[Chapter 1 - Self-Adjoint and Normal Operators]], the matrix of $T^*$ with respect to $\mathcal{E}$ is the conjugate transpose of $\mathcal{M}(T, \mathcal{E})$, so each diagonal entry satisfies
$$
\begin{gather}
\mathcal{M}(T^*, \mathcal{E})_{k,k} = \langle T^* e_k, e_k \rangle = \langle e_k, T e_k \rangle = \overline{\langle T e_k, e_k \rangle} = \overline{\mathcal{M}(T, \mathcal{E})_{k,k}} \tag{7}
\end{gather}
for every $k \in \{1, \dots, n\}$. Summing step 7 over $k \in \{1, \dots, n\}$ and using additivity of complex conjugation gives
$$
\begin{gather}
\operatorname{tr}(T^*) = \sum_{k=1}^n \overline{\mathcal{M}(T, \mathcal{E})_{k,k}} = \overline{\sum_{k=1}^n \mathcal{M}(T, \mathcal{E})_{k,k}} = \overline{\operatorname{tr} T}. \tag{8}
\end{gather}
When $\mathbb{F} = \mathbb{R}$, complex conjugation acts as the identity, so step 8 reduces to $\operatorname{tr}(T^*) = \operatorname{tr} T$.
$$\textbf{Q.E.D.}$$
