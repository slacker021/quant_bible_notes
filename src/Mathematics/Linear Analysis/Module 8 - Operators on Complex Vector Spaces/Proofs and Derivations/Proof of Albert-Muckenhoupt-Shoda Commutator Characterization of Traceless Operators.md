---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), and let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). For $A, B \in \mathcal{L}(V)$, denote their commutator by $[A, B] := AB - BA$. Taking $V = \mathbb{F}^2$ ($n = 2$) over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2) := (x_2, x_1)$—which satisfies $\operatorname{tr} T = 0_{\mathbb{F}}$ and $T = [A, B]$ for $A(x_1, x_2) := (x_1, 2x_2)$ and $B(x_1, x_2) := (-x_2, x_1)$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Step 1 (Sufficiency: Every Commutator is Traceless)
Assume that $T = [A, B] = AB - BA$ for some $A, B \in \mathcal{L}(V)$. By linearity of the trace and the cyclicity identity $\operatorname{tr}(AB) = \operatorname{tr}(BA)$,
$$
\begin{gather}
\operatorname{tr} T = \operatorname{tr}(AB - BA) = \operatorname{tr}(AB) - \operatorname{tr}(BA) = 0_{\mathbb{F}}. \tag{1}
\end{gather}
This establishes sufficiency for every $n \ge 0$.

---
### Step 2 (Boundary Cases for Necessity: $n = 0$ and $n = 1$)
Assume now that $\operatorname{tr} T = 0_{\mathbb{F}}$.

- **Case $n = 0$:** Here $V = \{0_V\}$ ([[Chapter 3 - Dimension]]), so $\mathcal{L}(V) = \{0_{\mathcal{L}(V)}\}$ and $T = 0_{\mathcal{L}(V)} = [0_{\mathcal{L}(V)}, 0_{\mathcal{L}(V)}]$.
- **Case $n = 1$:** Let $(v_1)$ be a basis of $V$ ([[Chapter 2 - Bases]]). Then $\mathcal{M}(T, (v_1)) = (\lambda)$ for some $\lambda \in \mathbb{F}$ ([[Chapter 3 - Matrices]]), whence $0_{\mathbb{F}} = \operatorname{tr} T = \lambda$. Thus $T = 0_{\mathcal{L}(V)} = [I_V, I_V]$.

Assume henceforth that $n \ge 2$.

---
### Step 3 (Basis with Zero Diagonal for Traceless Operators)
It is established by induction on $n \ge 1$ that for any finite-dimensional vector space $V$ of dimension $n \ge 1$ over $\mathbb{F}$ and any $T \in \mathcal{L}(V)$ with $\operatorname{tr} T = 0_{\mathbb{F}}$, there exists a basis $\mathcal{B}$ of $V$ such that every diagonal entry of $\mathcal{M}(T, \mathcal{B})$ equals $0_{\mathbb{F}}$.

For the base case $n = 1$, Step 2 shows $T = 0_{\mathcal{L}(V)}$, so every basis $\mathcal{B}$ gives $\mathcal{M}(T, \mathcal{B}) = (0_{\mathbb{F}})$.

For the inductive step, let $n \ge 2$ and assume the claim holds for all vector spaces of dimension $n - 1$ over $\mathbb{F}$.

- **Subcase 3a ($T$ is a scalar multiple of $I_V$):** Suppose $T = c I_V$ for some $c \in \mathbb{F}$. Then $0_{\mathbb{F}} = \operatorname{tr} T = n c$. Because $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ has characteristic zero and $n \ge 2$, this forces $c = 0_{\mathbb{F}}$, so $T = 0_{\mathcal{L}(V)}$ and every basis $\mathcal{B}$ yields a zero matrix with zero diagonal.

- **Subcase 3b ($T$ is not a scalar multiple of $I_V$):** There must exist a nonzero vector $v_1 \in V$ such that $(v_1, T v_1)$ is linearly independent. Indeed, if $(v, Tv)$ were linearly dependent for every $v \in V$, then for every $v \in V \setminus \{0_V\}$ there would exist $\lambda_v \in \mathbb{F}$ with $Tv = \lambda_v v$. For any linearly independent $u, w \in V$, the relation $\lambda_u u + \lambda_w w = T(u + w) = \lambda_{u+w}(u + w)$ would force $\lambda_u = \lambda_{u+w} = \lambda_w$, while for linearly dependent nonzero $u, w$ writing $w = \alpha u$ ($\alpha \neq 0_{\mathbb{F}}$) gives $\alpha \lambda_w u = T(\alpha u) = \alpha T u = \alpha \lambda_u u$ and forces $\lambda_w = \lambda_u$. Hence $\lambda_v = c$ would be constant on $V \setminus \{0_V\}$, yielding $T = c I_V$, a contradiction.

Set $v_2 := T v_1$, and extend the linearly independent pair $(v_1, v_2)$ to a basis $\mathcal{B}_0 = (v_1, v_2, \dots, v_n)$ of $V$ ([[Chapter 2 - Bases]]). Let $W := \operatorname{span}(v_2, \dots, v_n)$, so that $V = \operatorname{span}(v_1) \oplus W$ ([[Chapter 3 - Subspaces, Sums, and Direct Sums]]) and $\dim W = n - 1$. Because $T v_1 = v_2 \in W$, the $(1, 1)$-entry of $\mathcal{M}(T, \mathcal{B}_0)$ is $0_{\mathbb{F}}$.

Let $P_W \in \mathcal{L}(V)$ be the projection onto $W$ along $\operatorname{span}(v_1)$ ($P_W v_1 = 0_V$ and $P_W w = w$ for all $w \in W$), and define $T_W := (P_W T)|_W \in \mathcal{L}(W)$. With respect to the basis $(v_2, \dots, v_n)$ of $W$, $\mathcal{M}(T_W, (v_2, \dots, v_n))$ is the lower-right $(n - 1) \times (n - 1)$ submatrix of $\mathcal{M}(T, \mathcal{B}_0)$, whence
$$
\begin{gather}
\operatorname{tr}(T_W) = \sum_{k=2}^n \mathcal{M}(T, \mathcal{B}_0)_{k,k} = \operatorname{tr} T - \mathcal{M}(T, \mathcal{B}_0)_{1,1} = 0_{\mathbb{F}} - 0_{\mathbb{F}} = 0_{\mathbb{F}}. \tag{2}
\end{gather}
By the inductive hypothesis applied to $T_W \in \mathcal{L}(W)$, there exists a basis $(w_2, \dots, w_n)$ of $W$ such that $\mathcal{M}(T_W, (w_2, \dots, w_n))$ has all diagonal entries equal to $0_{\mathbb{F}}$. Because $V = \operatorname{span}(v_1) \oplus W$, the concatenated tuple $\mathcal{B} := (v_1, w_2, \dots, w_n)$ is a basis of $V$ ([[Chapter 2 - Bases]]). Moreover, $T v_1 \in W = \operatorname{span}(w_2, \dots, w_n)$ gives $\mathcal{M}(T, \mathcal{B})_{1,1} = 0_{\mathbb{F}}$, and for each $k \in \{2, \dots, n\}$, writing $T w_k = \alpha_k v_1 + T_W w_k$ with $\alpha_k \in \mathbb{F}$ and $T_W w_k \in W$ shows that
$$
\begin{gather}
\mathcal{M}(T, \mathcal{B})_{k,k} = \mathcal{M}(T_W, (w_2, \dots, w_n))_{k-1, k-1} = 0_{\mathbb{F}}. \tag{3}
\end{gather}
This completes the induction.

---
### Step 4 (Explicit Commutator Construction for Zero-Diagonal Matrices)
Let $\mathcal{B} = (u_1, \dots, u_n)$ be a basis of $V$ supplied by Step 3, so $M := \mathcal{M}(T, \mathcal{B}) \in \mathbb{F}^{n \times n}$ satisfies $M_{j,j} = 0_{\mathbb{F}}$ for all $j \in \{1, \dots, n\}$. Define matrices $A_0, B_0 \in \mathbb{F}^{n \times n}$ by
$$
\begin{gather}
A_0 := \operatorname{diag}(1_{\mathbb{F}}, 2 \cdot 1_{\mathbb{F}}, \dots, n \cdot 1_{\mathbb{F}}), \qquad (B_0)_{j,k} := \begin{cases}
\dfrac{M_{j,k}}{(j - k) \cdot 1_{\mathbb{F}}} & \text{if } j \neq k, \\[3mm]
0_{\mathbb{F}} & \text{if } j = k,
\end{cases} \tag{4}
\end{gather}
where $(j - k) \cdot 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$ for all $j \neq k$ because $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ has characteristic zero. Direct entrywise evaluation of $A_0 B_0 - B_0 A_0$ gives, for every $j, k \in \{1, \dots, n\}$,
$$
\begin{gather}
(A_0 B_0 - B_0 A_0)_{j,k} = (j \cdot 1_{\mathbb{F}})(B_0)_{j,k} - (B_0)_{j,k}(k \cdot 1_{\mathbb{F}}) = \big((j - k) \cdot 1_{\mathbb{F}}\big)(B_0)_{j,k} = M_{j,k}. \tag{5}
\end{gather}
Hence $M = A_0 B_0 - B_0 A_0$. Because the matrix map $\mathcal{M}(\cdot, \mathcal{B}) : \mathcal{L}(V) \to \mathbb{F}^{n \times n}$ is an algebra isomorphism ([[Chapter 3 - Matrices]] and [[Chapter 4 - Invertibility and Isomorphisms]]), there exist unique operators $A, B \in \mathcal{L}(V)$ satisfying $\mathcal{M}(A, \mathcal{B}) = A_0$ and $\mathcal{M}(B, \mathcal{B}) = B_0$, and step 5 yields
$$
\begin{gather}
\mathcal{M}(T, \mathcal{B}) = M = A_0 B_0 - B_0 A_0 = \mathcal{M}(AB - BA, \mathcal{B}), \tag{6}
\end{gather}
whence $T = AB - BA = [A, B]$.
$$\textbf{Q.E.D.}$$
