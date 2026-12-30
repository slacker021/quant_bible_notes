---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), and let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). For $X, Y \in \mathcal{L}(V)$, denote their commutator by $[X, Y] := XY - YX$. Taking $V = \mathbb{F}^2$ ($n = 2$) over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2) := (x_2, x_1)$—whose standard-basis matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ has zero diagonal and trace $\operatorname{tr}(T) = 0_{\mathbb{F}}$, and which satisfies $T = [X, Y]$ for $X(x_1, x_2) := (x_1, 2x_2)$ and $Y(x_1, x_2) := (-x_2, x_1)$ since $(XY - YX)(x_1, x_2) = (-x_2, 2x_1) - (-2x_2, x_1) = (x_2, x_1)$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

The equivalence of conditions 1, 2, and 3 for operators $T \in \mathcal{L}(V)$ is established via the cycle $(2) \Rightarrow (1) \Rightarrow (3) \Rightarrow (2)$ in Parts 1 through 3; Part 4 deduces the corresponding matrix equivalence for $A \in \mathbb{F}^{n, n}$.

---
# Part 1
To prove $(2) \Rightarrow (1)$, assume that $T = [X, Y] = XY - YX$ for some $X, Y \in \mathcal{L}(V)$. By linearity of the operator trace and cyclic invariance $\operatorname{tr}(XY) = \operatorname{tr}(YX)$ ([[Proof of Linearity, Cyclic Invariance, and Non-Commutator Identity Obstruction of Operator Trace]]),
$$
\begin{gather}
\operatorname{tr}(T) = \operatorname{tr}(XY - YX) = \operatorname{tr}(XY) - \operatorname{tr}(YX) = 0_{\mathbb{F}}. \tag{1}
\end{gather}
$$
Step 1 establishes $(2) \Rightarrow (1)$ for every $n \ge 0$.

---
# Part 2
To prove $(1) \Rightarrow (3)$, assume that $\operatorname{tr}(T) = 0_{\mathbb{F}}$.

If $n = 0$, then $V = \{0_V\}$ ([[Chapter 3 - Dimension]]) and the empty ordered basis $\mathcal{B} = ()$ vacuously satisfies condition 3 (every main diagonal entry of the empty matrix $\mathcal{M}(T, \mathcal{B}) \in \mathbb{F}^{0, 0}$ equals $0_{\mathbb{F}}$).

For $n \ge 1$, it is established by induction on $n$ that for any finite-dimensional vector space $V$ of dimension $n \ge 1$ over $\mathbb{F}$ and any $T \in \mathcal{L}(V)$ with $\operatorname{tr}(T) = 0_{\mathbb{F}}$, there exists an ordered basis $\mathcal{B}$ of $V$ such that every diagonal entry of $\mathcal{M}(T, \mathcal{B})$ equals $0_{\mathbb{F}}$.

For the base case $n = 1$, let $\mathcal{B} = (v_1)$ be a basis of $V$ ([[Chapter 2 - Bases]]). Then $\mathcal{M}(T, \mathcal{B}) = (\lambda)$ for some $\lambda \in \mathbb{F}$ ([[Chapter 3 - Matrices]]), and equality of operator trace and matrix trace ([[Proof of Equality of Operator Trace and Matrix Trace]]) gives $0_{\mathbb{F}} = \operatorname{tr}(T) = \lambda$. Thus $\mathcal{M}(T, \mathcal{B}) = (0_{\mathbb{F}})$, whose sole diagonal entry is $0_{\mathbb{F}}$.

For the inductive step, let $n \ge 2$ and assume the claim holds for all vector spaces of dimension $n - 1$ over $\mathbb{F}$.

- **Subcase 2a ($T$ is a scalar multiple of $I_V$):** Suppose $T = c I_V$ for some $c \in \mathbb{F}$. By linearity of the trace and $\operatorname{tr}(I_V) = n \cdot 1_{\mathbb{F}}$ ([[Proof of Linearity, Cyclic Invariance, and Non-Commutator Identity Obstruction of Operator Trace]]), $0_{\mathbb{F}} = \operatorname{tr}(T) = c \operatorname{tr}(I_V) = (n \cdot 1_{\mathbb{F}}) c$. Because $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ has characteristic zero ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) and $n \ge 2$, the scalar $n \cdot 1_{\mathbb{F}}$ is nonzero, forcing $c = 0_{\mathbb{F}}$. Thus $T = 0_{\mathcal{L}(V)}$, and every ordered basis $\mathcal{B}$ of $V$ yields a zero matrix with zero diagonal.

- **Subcase 2b ($T$ is not a scalar multiple of $I_V$):** There must exist a vector $v_1 \in V$ such that $(v_1, T v_1)$ is linearly independent (hence $v_1 \neq 0_V$). Indeed, if $(v, Tv)$ were linearly dependent for every $v \in V$, then for each $v \in V \setminus \{0_V\}$ there would exist scalars $a, b \in \mathbb{F}$, not both $0_{\mathbb{F}}$, with $a v + b Tv = 0_V$; since $v \neq 0_V$, this forces $b \neq 0_{\mathbb{F}}$, so $Tv = \lambda_v v$ for $\lambda_v := -a/b \in \mathbb{F}$. For any linearly independent $u, w \in V$, one has $u + w \neq 0_V$ (so $\lambda_{u+w}$ is defined), and the relation $\lambda_u u + \lambda_w w = T(u + w) = \lambda_{u+w}(u + w)$ forces $\lambda_u = \lambda_{u+w} = \lambda_w$; for any linearly dependent nonzero $u, w \in V$, writing $w = \alpha u$ ($\alpha \neq 0_{\mathbb{F}}$) gives $\alpha \lambda_w u = T(\alpha u) = \alpha T u = \alpha \lambda_u u$ and forces $\lambda_w = \lambda_u$. Since $n \ge 2$, the set $V \setminus \{0_V\}$ is nonempty, so $\lambda_v = c$ would be constant on $V \setminus \{0_V\}$. Together with $T(0_V) = 0_V = c \cdot 0_V$, this would yield $T = c I_V$, a contradiction.

Set $v_2 := T v_1$, and extend the linearly independent pair $(v_1, v_2)$ to an ordered basis $\mathcal{B}_0 = (v_1, v_2, \dots, v_n)$ of $V$ ([[Chapter 2 - Bases]]). Let $W := \operatorname{span}(v_2, \dots, v_n)$, so that $V = \operatorname{span}(v_1) \oplus W$ ([[Chapter 3 - Subspaces, Sums, and Direct Sums]]) and $\dim W = n - 1 \ge 1$. Because $T v_1 = v_2 \in W$, the $(1, 1)$-entry of $\mathcal{M}(T, \mathcal{B}_0)$ is $0_{\mathbb{F}}$.

Because $V = \operatorname{span}(v_1) \oplus W$, every $v \in V$ decomposes uniquely as $v = \alpha v_1 + w$ with $\alpha \in \mathbb{F}$ and $w \in W$; defining $P_W(v) := w$ yields a linear projection $P_W \in \mathcal{L}(V)$ satisfying $P_W v_1 = 0_V$ and $P_W w = w$ for all $w \in W$. Since $\operatorname{range}(P_W T) \subseteq W$, the restriction $T_W := (P_W T)|_W$ belongs to $\mathcal{L}(W)$. With respect to the basis $(v_2, \dots, v_n)$ of $W$, $\mathcal{M}(T_W, (v_2, \dots, v_n))$ is the lower-right $(n - 1)$-by-$(n - 1)$ submatrix of $\mathcal{M}(T, \mathcal{B}_0)$, whence equality of operator trace and matrix trace ([[Proof of Equality of Operator Trace and Matrix Trace]]) gives
$$
\begin{gather}
\operatorname{tr}(T_W) = \sum_{k=2}^n \mathcal{M}(T, \mathcal{B}_0)_{k,k} = \operatorname{tr}(T) - \mathcal{M}(T, \mathcal{B}_0)_{1,1} = 0_{\mathbb{F}} - 0_{\mathbb{F}} = 0_{\mathbb{F}}. \tag{2}
\end{gather}
$$
By the inductive hypothesis applied to $T_W \in \mathcal{L}(W)$ (using step 2), there exists an ordered basis $(w_2, \dots, w_n)$ of $W$ such that $\mathcal{M}(T_W, (w_2, \dots, w_n))$ has all diagonal entries equal to $0_{\mathbb{F}}$. Because $V = \operatorname{span}(v_1) \oplus W$, the concatenated tuple $\mathcal{B} := (v_1, w_2, \dots, w_n)$ is an ordered basis of $V$ ([[Chapter 2 - Bases]]). Moreover, $T v_1 = v_2 \in W = \operatorname{span}(w_2, \dots, w_n)$ gives $\mathcal{M}(T, \mathcal{B})_{1,1} = 0_{\mathbb{F}}$, and for each $k \in \{2, \dots, n\}$, writing $T w_k = \alpha_k v_1 + u_k$ with $\alpha_k \in \mathbb{F}$ and $u_k \in W$ and applying $P_W$ gives $T_W w_k = P_W(T w_k) = u_k$, so $T w_k = \alpha_k v_1 + T_W w_k$ and therefore
$$
\begin{gather}
\mathcal{M}(T, \mathcal{B})_{k,k} = \mathcal{M}(T_W, (w_2, \dots, w_n))_{k-1, k-1} = 0_{\mathbb{F}}. \tag{3}
\end{gather}
$$
Step 3 completes the induction and establishes $(1) \Rightarrow (3)$ for every $n \ge 0$.

---
# Part 3
To prove $(3) \Rightarrow (2)$, let $\mathcal{B} = (u_1, \dots, u_n)$ be any ordered basis of $V$ (empty when $n = 0$) such that every main diagonal entry of $M := \mathcal{M}(T, \mathcal{B}) \in \mathbb{F}^{n, n}$ equals $0_{\mathbb{F}}$.

- **Case $n = 0$:** Here $V = \{0_V\}$ ([[Chapter 3 - Dimension]]), so $\mathcal{L}(V) = \{0_{\mathcal{L}(V)}\}$ and $T = 0_{\mathcal{L}(V)} = [0_{\mathcal{L}(V)}, 0_{\mathcal{L}(V)}]$.
- **Case $n = 1$:** Here $\mathcal{M}(T, \mathcal{B}) = (0_{\mathbb{F}})$, so $T = 0_{\mathcal{L}(V)} = [I_V, I_V]$ ([[Chapter 3 - Matrices]]).
- **Case $n \ge 2$:** Define matrices $B, C \in \mathbb{F}^{n, n}$ by
$$
\begin{gather}
B := \operatorname{diag}(1_{\mathbb{F}}, 2 \cdot 1_{\mathbb{F}}, \dots, n \cdot 1_{\mathbb{F}}), \qquad C_{j,k} := \begin{cases}
\dfrac{M_{j,k}}{(j - k) \cdot 1_{\mathbb{F}}} & \text{if } j \neq k, \\[3mm]
0_{\mathbb{F}} & \text{if } j = k,
\end{cases} \tag{4}
\end{gather}
$$
where $(j - k) \cdot 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$ for all $j \neq k$ because $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ has characteristic zero ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]). Direct entrywise evaluation of $BC - CB$ using step 4 gives, for every $j, k \in \{1, \dots, n\}$,
$$
\begin{gather}
(BC - CB)_{j,k} = (j \cdot 1_{\mathbb{F}}) C_{j,k} - C_{j,k}(k \cdot 1_{\mathbb{F}}) = \big((j - k) \cdot 1_{\mathbb{F}}\big) C_{j,k} = M_{j,k}, \tag{5}
\end{gather}
$$
where the final equality holds for $j \neq k$ by canceling $(j - k) \cdot 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$, and for $j = k$ because both sides equal $0_{\mathbb{F}}$ (as $C_{j,j} = 0_{\mathbb{F}} = M_{j,j}$). Hence $M = BC - CB$. Because the matrix map $\mathcal{M}(\cdot, \mathcal{B}) : \mathcal{L}(V) \to \mathbb{F}^{n, n}$ is an algebra isomorphism ([[Chapter 3 - Matrices]] and [[Chapter 4 - Invertibility and Isomorphisms]]), there exist unique operators $X, Y \in \mathcal{L}(V)$ satisfying $\mathcal{M}(X, \mathcal{B}) = B$ and $\mathcal{M}(Y, \mathcal{B}) = C$, and step 5 yields
$$
\begin{gather}
\mathcal{M}(T, \mathcal{B}) = M = BC - CB = \mathcal{M}(XY - YX, \mathcal{B}), \tag{6}
\end{gather}
$$
whence $T = XY - YX = [X, Y]$ by injectivity of $\mathcal{M}(\cdot, \mathcal{B})$.

Step 6 together with the cases $n = 0, 1$ establishes $(3) \Rightarrow (2)$ for all $n \ge 0$, completing the equivalence of conditions 1, 2, and 3 for every $T \in \mathcal{L}(V)$.

---
# Part 4
For the matrix formulation, let $n \ge 0$ and $A \in \mathbb{F}^{n, n}$. If $n = 0$, then $A$ is the unique empty matrix in $\mathbb{F}^{0, 0}$, which satisfies $\operatorname{tr}(A) = 0_{\mathbb{F}}$, $A = AA - AA$, and is vacuously similar to a matrix with all main diagonal entries equal to $0_{\mathbb{F}}$. Assume $n \ge 1$, set $V := \mathbb{F}^{n, 1}$ with its standard ordered basis $\mathcal{E}$ ([[Chapter 3 - Matrices]]), and let $T_A \in \mathcal{L}(\mathbb{F}^{n, 1})$ be the unique operator satisfying $\mathcal{M}(T_A, \mathcal{E}) = A$ under the algebra isomorphism $\mathcal{M}(\cdot, \mathcal{E}) : \mathcal{L}(\mathbb{F}^{n, 1}) \to \mathbb{F}^{n, n}$ ([[Chapter 4 - Invertibility and Isomorphisms]]).

1. By equality of operator trace and matrix trace ([[Proof of Equality of Operator Trace and Matrix Trace]]), $\operatorname{tr}(A) = \operatorname{tr}(\mathcal{M}(T_A, \mathcal{E})) = \operatorname{tr}(T_A)$.
2. Because $\mathcal{M}(\cdot, \mathcal{E})$ is an algebra isomorphism, $A = BC - CB$ for some $B, C \in \mathbb{F}^{n, n}$ if and only if $T_A = [X, Y]$ for some $X, Y \in \mathcal{L}(\mathbb{F}^{n, 1})$ (via $B = \mathcal{M}(X, \mathcal{E})$ and $C = \mathcal{M}(Y, \mathcal{E})$).
3. By the change-of-basis formula ([[Chapter 4 - Invertibility and Isomorphisms]]), a matrix $D \in \mathbb{F}^{n, n}$ is similar to $A$ ($D = P^{-1} A P$ for some invertible $P \in \mathbb{F}^{n, n}$) if and only if $D = \mathcal{M}(T_A, \mathcal{B})$ for some ordered basis $\mathcal{B}$ of $\mathbb{F}^{n, 1}$ (namely, the basis formed by the columns of $P$).

Therefore, conditions 1, 2, and 3 for $A$ are respectively equivalent to conditions 1, 2, and 3 for $T_A$, so Parts 1 through 3 establish the matrix equivalence as well.
$$\textbf{Q.E.D.}$$
