---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $U$, $V$, and $W$ be finite-dimensional vector spaces over $\mathbb{F}$ with fixed bases $u_1, \dots, u_p$ of $U$, $v_1, \dots, v_n$ of $V$, and $w_1, \dots, w_m$ of $W$ (where $p := \dim U \ge 0$, $n := \dim V \ge 0$, and $m := \dim W \ge 0$), and let $T \in \mathcal{L}(U, V)$ and $S \in \mathcal{L}(V, W)$ be [[Chapter 1 - Vector Space of Linear Maps|linear maps]]. By Proposition 1 of [[Proof of Algebraic Properties of Products of Linear Maps|algebraic properties of products of linear maps]], $ST \in \mathcal{L}(U, W)$, so [[Chapter 3 - Matrices|the matrix]] $\mathcal{M}(ST)$ is well-defined with respect to the bases $u_1, \dots, u_p$ and $w_1, \dots, w_m$. Taking $U = V = W = \mathbb{F}^2$ with [[Chapter 2 - Bases|standard bases]], $T(x_1, x_2) := (x_1 + x_2, x_2)$, and $S(y_1, y_2) := ((1_{\mathbb{F}} + 1_{\mathbb{F}})y_1, y_1 - y_2)$—for which $\mathcal{M}(S) = \begin{pmatrix} 1_{\mathbb{F}} + 1_{\mathbb{F}} & 0_{\mathbb{F}} \\ 1_{\mathbb{F}} & -1_{\mathbb{F}} \end{pmatrix}$, $\mathcal{M}(T) = \begin{pmatrix} 1_{\mathbb{F}} & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix}$, and $\mathcal{M}(ST) = \begin{pmatrix} 1_{\mathbb{F}} + 1_{\mathbb{F}} & 1_{\mathbb{F}} + 1_{\mathbb{F}} \\ 1_{\mathbb{F}} & 0_{\mathbb{F}} \end{pmatrix} = \mathcal{M}(S)\mathcal{M}(T)$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($p = 0$, $m = 0$, or $n = 0$)
1. **Zero Domain or Codomain ($p = 0$ or $m = 0$):** If $p = 0$ ($U = \{0_U\}$) or $m = 0$ ($W = \{0_W\}$), then $\mathcal{M}(ST)$ and $\mathcal{M}(S)\mathcal{M}(T)$ are both the unique empty $m$-by-$p$ matrix with no entries, so $\mathcal{M}(ST) = \mathcal{M}(S)\mathcal{M}(T)$ holds vacuously.
2. **Zero Intermediate Space ($n = 0$ with $m, p \ge 1$):** Assume $V = \{0_V\}$ and $m, p \ge 1$. For every $k \in \{1, \dots, p\}$, $Tu_k = 0_V$, so homogeneity of $S$ and the [[Proof of Elementary Arithmetic Properties of Vector Spaces|zero-scalar multiplication property]] give $(ST)u_k = S(0_V) = S(0_{\mathbb{F}} 0_V) = 0_{\mathbb{F}} S(0_V) = 0_W = \sum_{j=1}^m 0_{\mathbb{F}} w_j$. By [[Proof of the Unique Representation Criterion for a Basis|the unique representation criterion for a basis]], every entry of $\mathcal{M}(ST)$ equals $0_{\mathbb{F}}$. Meanwhile, $\mathcal{M}(S)$ is $m$-by-$0$ and $\mathcal{M}(T)$ is $0$-by-$p$, so every $(j, k)$-entry of $\mathcal{M}(S)\mathcal{M}(T)$ is the empty sum $0_{\mathbb{F}}$. Thus $\mathcal{M}(ST) = \mathcal{M}(S)\mathcal{M}(T)$.

---
### Double-Sum Expansion and Entry Comparison ($m, n, p \ge 1$)
Assume henceforth that $m \ge 1$, $n \ge 1$, and $p \ge 1$, and set $A := \mathcal{M}(S) \in \mathbb{F}^{m, n}$, $B := \mathcal{M}(T) \in \mathbb{F}^{n, p}$, and $C := \mathcal{M}(ST) \in \mathbb{F}^{m, p}$ as [[Chapter 3 - Matrices|matrices of linear maps]]. Fix an arbitrary index $k \in \{1, \dots, p\}$. By definition of $\mathcal{M}(T)$, $\mathcal{M}(S)$, and $\mathcal{M}(ST)$:
$$
\begin{gather}
Tu_k = \sum_{r=1}^n B_{r, k} v_r, \qquad Sv_r = \sum_{j=1}^m A_{j, r} w_j \quad (1 \le r \le n), \qquad (ST)u_k = \sum_{j=1}^m C_{j, k} w_j \tag{1}
\end{gather}
$$
By definition of [[Chapter 1 - Vector Space of Linear Maps|composition of linear maps]] and step 1, $(ST)u_k = S(Tu_k) = S\!\left(\sum_{r=1}^n B_{r, k} v_r\right)$. Applying additivity and homogeneity of $S$ inductively across the finite sum of $n$ terms, substituting the expansion of each $Sv_r$ from step 1, and rearranging the finite double sum via vector-addition associativity and commutativity, distributivity, and scalar-multiplication associativity in $W$ together with commutativity of multiplication in $\mathbb{F}$ gives:
$$
\begin{align}
(ST)u_k &= \sum_{r=1}^n B_{r, k} (Sv_r) \\[2mm]
&= \sum_{r=1}^n B_{r, k} \left(\sum_{j=1}^m A_{j, r} w_j\right) \\[2mm]
&= \sum_{r=1}^n \sum_{j=1}^m (A_{j, r} B_{r, k}) w_j \\[2mm]
&= \sum_{j=1}^m \left(\sum_{r=1}^n A_{j, r} B_{r, k}\right) w_j \tag{2}
\end{align}
$$
Equating the expansion of $(ST)u_k$ in step 1 with step 2 produces:
$$
\begin{gather}
\sum_{j=1}^m C_{j, k} w_j = \sum_{j=1}^m \left(\sum_{r=1}^n A_{j, r} B_{r, k}\right) w_j \tag{3}
\end{gather}
$$
Because $w_1, \dots, w_m$ is a basis of $W$, [[Proof of the Unique Representation Criterion for a Basis|the unique representation criterion for a basis]] applied to step 3 yields:
$$
\begin{gather}
C_{j, k} = \sum_{r=1}^n A_{j, r} B_{r, k} \tag{4}
\end{gather}
$$
for every $j \in \{1, \dots, m\}$ and every $k \in \{1, \dots, p\}$. By definition of [[Chapter 3 - Matrices|matrix multiplication]], the right side of step 4 equals $(AB)_{j, k}$. Because $C = \mathcal{M}(ST)$ and $AB = \mathcal{M}(S)\mathcal{M}(T)$ are both $m$-by-$p$ matrices with identical $(j, k)$-entries for all $j$ and $k$, $\mathcal{M}(ST) = \mathcal{M}(S)\mathcal{M}(T)$.
$$\textbf{Q.E.D.}$$