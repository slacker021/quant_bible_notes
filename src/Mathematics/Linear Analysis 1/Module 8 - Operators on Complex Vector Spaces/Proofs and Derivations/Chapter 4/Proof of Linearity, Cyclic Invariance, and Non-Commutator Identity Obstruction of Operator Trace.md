---
dg-publish: true
---
Let $\mathbb{F}$ denote either the real field $\mathbb{R}$ or the complex field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_{\mathbb{F}} \in \mathbb{F}$ and multiplicative identity $1_{\mathbb{F}} \in \mathbb{F}$, let $V$ and $W$ be finite-dimensional vector spaces over $\mathbb{F}$ with additive identities $0_V \in V$ and $0_W \in W$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimensions $n := \dim V \ge 0$ and $m := \dim W \ge 0$ ([[Chapter 3 - Dimension]]), let $S, T, T_1, \dots, T_k \in \mathcal{L}(V)$ ($k \ge 2$), $A \in \mathcal{L}(V, W)$, and $B \in \mathcal{L}(W, V)$ be linear maps ([[Chapter 1 - Vector Space of Linear Maps]]), and let $\lambda \in \mathbb{F}$. Denote the commutator bracket by $[S, T] := ST - TS \in \mathcal{L}(V)$ ([[Chapter 5 - Commuting Operators]]). Fix ordered bases $\mathcal{B} = (v_1, \dots, v_n)$ of $V$ and $\mathcal{B}_W = (w_1, \dots, w_m)$ of $W$ ([[Chapter 2 - Bases]]; when $n = 0$ or $m = 0$, the corresponding basis is the empty tuple $()$). Taking $\mathbb{F} = \mathbb{C}$, $V = \mathbb{C}^2$ ($n = 2$), and $W = \mathbb{C}^3$ ($m = 3$) with their standard bases $\mathcal{B} = (e_1, e_2)$ and $\mathcal{B}_W = (f_1, f_2, f_3)$, $\lambda = 3$, $S(z_1, z_2) := (z_1 + z_2, 2z_2)$, $T(z_1, z_2) := (2z_1, z_1 + 3z_2)$, $A(z_1, z_2) := (z_1, z_2, 0_{\mathbb{C}})$, and $B(w_1, w_2, w_3) := (w_1, 2w_2)$—for which $\operatorname{tr}(S) = 3$, $\operatorname{tr}(T) = 5$, $\operatorname{tr}(S + T) = 8 = \operatorname{tr}(S) + \operatorname{tr}(T)$, $\operatorname{tr}(\lambda T) = 15 = \lambda \operatorname{tr}(T)$, $\operatorname{tr}(I_V) = 2 = n \cdot 1_{\mathbb{C}}$, $\operatorname{tr}(ST) = \operatorname{tr}\!\begin{pmatrix} 3 & 3 \\ 2 & 6 \end{pmatrix} = 9 = \operatorname{tr}\!\begin{pmatrix} 2 & 2 \\ 1 & 7 \end{pmatrix} = \operatorname{tr}(TS)$, $\operatorname{tr}(AB) = 1 + 2 + 0 = 3 = 1 + 2 = \operatorname{tr}(BA)$, and $\mathcal{M}([S, T], \mathcal{B}) = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$ with $\operatorname{tr}([S, T]) = 0_{\mathbb{C}}$ and $[S, T] \neq \alpha I_V$ for every $\alpha \in \mathbb{C} \setminus \{0_{\mathbb{C}}\}$ (and, taking $W = V$ with the isomorphism $P(z_1, z_2) := (z_1 + z_2, z_2)$, $\mathcal{M}(PTP^{-1}, \mathcal{B}) = \begin{pmatrix} 3 & 0 \\ 1 & 2 \end{pmatrix}$ gives $\operatorname{tr}(PTP^{-1}) = 5 = \operatorname{tr}(T)$)—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
# Part 1
By [[Proof of Equality of Operator Trace and Matrix Trace]], [[Proof of Linearity of Matrix Representation]], and linearity of the matrix trace ([[Proof of Linearity and Cyclic Commutativity of the Matrix Trace]])—all of which cover the empty-basis case $n = 0$ as well as $n \ge 1$—one obtains
$$
\begin{gather}
\operatorname{tr}(S + T) = \operatorname{tr}\!\big(\mathcal{M}(S + T, \mathcal{B})\big) = \operatorname{tr}\!\big(\mathcal{M}(S, \mathcal{B}) + \mathcal{M}(T, \mathcal{B})\big) = \operatorname{tr}\!\big(\mathcal{M}(S, \mathcal{B})\big) + \operatorname{tr}\!\big(\mathcal{M}(T, \mathcal{B})\big) = \operatorname{tr}(S) + \operatorname{tr}(T), \tag{1} \\[3mm]
\operatorname{tr}(\lambda T) = \operatorname{tr}\!\big(\mathcal{M}(\lambda T, \mathcal{B})\big) = \operatorname{tr}\!\big(\lambda \mathcal{M}(T, \mathcal{B})\big) = \lambda \operatorname{tr}\!\big(\mathcal{M}(T, \mathcal{B})\big) = \lambda \operatorname{tr}(T). \tag{2}
\end{gather}
$$
For the identity operator $I_V \in \mathcal{L}(V)$, if $n = 0$ then [[Proof of Equality of Operator Trace and Matrix Trace]] and the empty-sum definition of the matrix trace ([[Chapter 3 - Matrices]]) give $\operatorname{tr}(I_V) = \operatorname{tr}(\mathcal{M}(I_V, \mathcal{B})) = 0_{\mathbb{F}} = 0 \cdot 1_{\mathbb{F}}$. If $n \ge 1$, then $I_V v_r = v_r = 1_{\mathbb{F}} v_r + \sum_{j \neq r} 0_{\mathbb{F}} v_j$ for each $r \in \{1, \dots, n\}$, so $\mathcal{M}(I_V, \mathcal{B}) = I_n \in \mathbb{F}^{n, n}$ ([[Chapter 3 - Matrices]]). By [[Proof of Equality of Operator Trace and Matrix Trace]] and the definition of the matrix trace,
$$
\begin{gather}
\operatorname{tr}(I_V) = \operatorname{tr}(I_n) = \sum_{r=1}^n 1_{\mathbb{F}} = n \cdot 1_{\mathbb{F}}. \tag{3}
\end{gather}
$$
Thus step 3 holds for every $n \ge 0$. By steps 1 and 2, $\operatorname{tr} \in \mathcal{L}(\mathcal{L}(V), \mathbb{F}) = \big(\mathcal{L}(V)\big)'$ is a linear functional on $\mathcal{L}(V)$ ([[Chapter 1 - Vector Space of Linear Maps]], [[Chapter 6 - Duality]]).

---
# Part 2
For $A \in \mathcal{L}(V, W)$ and $B \in \mathcal{L}(W, V)$, one has $AB \in \mathcal{L}(W)$ and $BA \in \mathcal{L}(V)$. By [[Proof of Matrix of a Product of Linear Maps]] (which holds for all $n, m \ge 0$, including the empty-basis boundary cases $n = 0$ or $m = 0$),
$$
\begin{gather}
\mathcal{M}(AB, \mathcal{B}_W) = \mathcal{M}(A, \mathcal{B}, \mathcal{B}_W)\mathcal{M}(B, \mathcal{B}_W, \mathcal{B}), \qquad \mathcal{M}(BA, \mathcal{B}) = \mathcal{M}(B, \mathcal{B}_W, \mathcal{B})\mathcal{M}(A, \mathcal{B}, \mathcal{B}_W), \tag{4}
\end{gather}
$$
where $\mathcal{M}(A, \mathcal{B}, \mathcal{B}_W) \in \mathbb{F}^{m, n}$ and $\mathcal{M}(B, \mathcal{B}_W, \mathcal{B}) \in \mathbb{F}^{n, m}$. Applying [[Proof of Equality of Operator Trace and Matrix Trace]], step 4, and rectangular cyclic commutativity of the matrix trace ([[Proof of Linearity and Cyclic Commutativity of the Matrix Trace]], covering all $m, n \ge 0$) gives
$$
\begin{gather}
\operatorname{tr}(AB) = \operatorname{tr}\!\big(\mathcal{M}(AB, \mathcal{B}_W)\big) = \operatorname{tr}\!\big(\mathcal{M}(A, \mathcal{B}, \mathcal{B}_W)\mathcal{M}(B, \mathcal{B}_W, \mathcal{B})\big) = \operatorname{tr}\!\big(\mathcal{M}(B, \mathcal{B}_W, \mathcal{B})\mathcal{M}(A, \mathcal{B}, \mathcal{B}_W)\big) = \operatorname{tr}\!\big(\mathcal{M}(BA, \mathcal{B})\big) = \operatorname{tr}(BA). \tag{5}
\end{gather}
$$
For $k \ge 2$ operators $T_1, \dots, T_k \in \mathcal{L}(V)$, set $R := T_2 \cdots T_k \in \mathcal{L}(V)$ (with $R = T_2$ when $k = 2$; well-defined by associativity of composition in [[Proof of Algebraic Properties of Products of Linear Maps]]). Specializing step 5 to $W = V$, $A = T_1$, and $B = R$ yields
$$
\begin{gather}
\operatorname{tr}(T_1 T_2 \cdots T_k) = \operatorname{tr}(T_1 R) = \operatorname{tr}(R T_1) = \operatorname{tr}(T_2 \cdots T_k T_1). \tag{6}
\end{gather}
$$
Finally, let $P \in \mathcal{L}(V, W)$ be any isomorphism, with inverse $P^{-1} \in \mathcal{L}(W, V)$ satisfying $P^{-1} P = I_V$ ([[Proof of Uniqueness and Algebraic Laws of Operator Inverses]]). Then $PT \in \mathcal{L}(V, W)$ and $P^{-1} \in \mathcal{L}(W, V)$, so applying associativity of composition ([[Proof of Algebraic Properties of Products of Linear Maps]]), step 5 with $A = PT$ and $B = P^{-1}$, and $P^{-1} P = I_V$ yields
$$
\begin{gather}
\operatorname{tr}(P T P^{-1}) = \operatorname{tr}\!\big((PT)P^{-1}\big) = \operatorname{tr}\!\big(P^{-1}(PT)\big) = \operatorname{tr}\!\big((P^{-1}P)T\big) = \operatorname{tr}(I_V T) = \operatorname{tr}(T). \tag{7}
\end{gather}
$$
Note that step 7 holds for $n = 0$ as well, since an isomorphism forces $m = n = 0$ and both sides equal $0_{\mathbb{F}}$.

---
# Part 3
Specializing step 5 to $W = V$, $A = S$, and $B = T$ gives $\operatorname{tr}(ST) = \operatorname{tr}(TS)$. Applying Part 1 (steps 1 and 2 with $\lambda = -1_{\mathbb{F}}$) to $[S, T] = ST + (-1_{\mathbb{F}})TS$ yields
$$
\begin{gather}
\operatorname{tr}([S, T]) = \operatorname{tr}(ST - TS) = \operatorname{tr}(ST) - \operatorname{tr}(TS) = 0_{\mathbb{F}}. \tag{8}
\end{gather}
$$

---
# Part 4
Assume now that $n := \dim V \ge 1$, and let $\alpha \in \mathbb{F} \setminus \{0_{\mathbb{F}}\}$ be arbitrary (in particular, $\alpha = 1_{\mathbb{F}}$ covers the identity case $ST - TS = I_V$). Suppose for the sake of contradiction that there exist $S, T \in \mathcal{L}(V)$ such that $ST - TS = \alpha I_V$. Taking the operator trace of both sides and invoking steps 8, 2, and 3 gives
$$
\begin{gather}
0_{\mathbb{F}} = \operatorname{tr}([S, T]) = \operatorname{tr}(\alpha I_V) = \alpha \operatorname{tr}(I_V) = \alpha(n \cdot 1_{\mathbb{F}}). \tag{9}
\end{gather}
$$
Because $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ contains no nonzero zero divisors ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), $\alpha \neq 0_{\mathbb{F}}$, and $n \cdot 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$ for every integer $n \ge 1$ (since $\mathbb{R}$ and $\mathbb{C}$ have characteristic zero, so the $n$-fold sum of $1_{\mathbb{F}}$ equals the positive integer $n > 0$), one has $\alpha(n \cdot 1_{\mathbb{F}}) \neq 0_{\mathbb{F}}$, contradicting step 9. Consequently, no operators $S, T \in \mathcal{L}(V)$ satisfy $ST - TS = \alpha I_V$ (nor, in particular, $ST - TS = I_V$) whenever $\dim V \ge 1$. (In the degenerate boundary case $n = 0$, $V = \{0_V\}$ forces $\mathcal{L}(V) = \{0_{\mathcal{L}(V)}\}$ and $\alpha I_V = 0_{\mathcal{L}(V)} = [0_{\mathcal{L}(V)}, 0_{\mathcal{L}(V)}]$, demonstrating that the condition $\dim V \ge 1$ is sharp.)
$$\textbf{Q.E.D.}$$
