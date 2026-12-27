---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be finite-dimensional vector spaces over $\mathbb{F}$ with fixed bases $v_1, \dots, v_n$ of $V$ and $w_1, \dots, w_m$ of $W$ (where $n := \dim V \ge 0$ and $m := \dim W \ge 0$), let $S, T \in \mathcal{L}(V, W)$ be [[Chapter 1 - Vector Space of Linear Maps|linear maps]], and let $\lambda \in \mathbb{F}$. By the [[Proof of Vector Space Structure of the Space of Linear Maps|vector space structure]] of $\mathcal{L}(V, W)$, both $S + T$ and $\lambda T$ belong to $\mathcal{L}(V, W)$, so $\mathcal{M}(S)$, $\mathcal{M}(T)$, $\mathcal{M}(S + T)$, and $\mathcal{M}(\lambda T)$ are well-defined $m$-by-$n$ [[Chapter 3 - Matrices|matrices]] with respect to the same fixed bases $v_1, \dots, v_n$ and $w_1, \dots, w_m$. Taking $V = W = \mathbb{F}^2$ with the [[Chapter 2 - Bases|standard basis]] $e_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, $e_2 = (0_{\mathbb{F}}, 1_{\mathbb{F}})$, $S = I_{\mathbb{F}^2}$, $T(x_1, x_2) := (x_1 + x_2, x_2)$, and $\lambda := 1_{\mathbb{F}} + 1_{\mathbb{F}}$—where $(S + T)e_2 = (1_{\mathbb{F}}, 1_{\mathbb{F}} + 1_{\mathbb{F}})$ and $(\lambda T)e_1 = (1_{\mathbb{F}} + 1_{\mathbb{F}}, 0_{\mathbb{F}})$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
# Proposition 1
Consider the boundary case in which $n = 0$ (meaning $V = \{0_V\}$ with empty basis $()$) or $m = 0$ (meaning $W = \{0_W\}$ with empty basis $()$). Although the proposition and the [[Chapter 3 - Matrices|definition of matrix addition]] are stated for $m, n \ge 1$, extending entrywise addition vacuously (with empty index set) to empty arrays makes both $\mathcal{M}(S + T)$ and $\mathcal{M}(S) + \mathcal{M}(T)$ the unique $m$-by-$n$ matrix with no entries, so $\mathcal{M}(S + T) = \mathcal{M}(S) + \mathcal{M}(T)$ holds trivially.

Assume henceforth that $m \ge 1$ and $n \ge 1$, and set $A := \mathcal{M}(S)$, $B := \mathcal{M}(T)$, and $C := \mathcal{M}(S + T)$ in $\mathbb{F}^{m, n}$. By the [[Chapter 3 - Matrices|definition of the matrix of a linear map]], for every $k \in \{1, \dots, n\}$:
$$
\begin{gather}
Sv_k = \sum_{j=1}^m A_{j, k} w_j, \qquad Tv_k = \sum_{j=1}^m B_{j, k} w_j, \qquad (S + T)v_k = \sum_{j=1}^m C_{j, k} w_j \tag{1}
\end{gather}
$$
On the other hand, applying [[Chapter 1 - Vector Space of Linear Maps|pointwise addition]] in $\mathcal{L}(V, W)$ together with step 1 and the vector space axioms in $W$ (associativity and commutativity of addition, and distributivity of scalar multiplication over scalar addition) yields, for each $k \in \{1, \dots, n\}$:
$$
\begin{align}
(S + T)v_k &= Sv_k + Tv_k \\[2mm]
&= \sum_{j=1}^m A_{j, k} w_j + \sum_{j=1}^m B_{j, k} w_j \\[2mm]
&= \sum_{j=1}^m (A_{j, k} + B_{j, k}) w_j \tag{2}
\end{align}
$$
Equating the expansion of $(S + T)v_k$ in step 1 with step 2 gives:
$$
\begin{gather}
\sum_{j=1}^m C_{j, k} w_j = \sum_{j=1}^m (A_{j, k} + B_{j, k}) w_j \tag{3}
\end{gather}
$$
Because $w_1, \dots, w_m$ is a basis of $W$, the [[Proof of the Unique Representation Criterion for a Basis|unique representation criterion for a basis]] applied to step 3 forces:
$$
\begin{gather}
C_{j, k} = A_{j, k} + B_{j, k} \tag{4}
\end{gather}
$$
for all $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, n\}$. By the [[Chapter 3 - Matrices|definition of matrix addition]], $A_{j, k} + B_{j, k} = (A + B)_{j, k}$. Because $C$ and $A + B$ are both $m$-by-$n$ matrices with identical entries in step 4, $\mathcal{M}(S + T) = \mathcal{M}(S) + \mathcal{M}(T)$.

---
# Proposition 2
In the boundary case $n = 0$ or $m = 0$, extending entrywise scalar multiplication vacuously (with empty index set) to empty arrays makes both $\mathcal{M}(\lambda T)$ and $\lambda \mathcal{M}(T)$ the unique $m$-by-$n$ matrix with no entries, so $\mathcal{M}(\lambda T) = \lambda \mathcal{M}(T)$ holds trivially.

Assume henceforth that $m \ge 1$ and $n \ge 1$, and set $B := \mathcal{M}(T)$ and $D := \mathcal{M}(\lambda T)$ in $\mathbb{F}^{m, n}$. By the [[Chapter 3 - Matrices|definition of the matrix of a linear map]], for every $k \in \{1, \dots, n\}$:
$$
\begin{gather}
Tv_k = \sum_{j=1}^m B_{j, k} w_j, \qquad (\lambda T)v_k = \sum_{j=1}^m D_{j, k} w_j \tag{5}
\end{gather}
$$
Applying [[Chapter 1 - Vector Space of Linear Maps|pointwise scalar multiplication]] in $\mathcal{L}(V, W)$, step 5, and distributivity and scalar associativity in $W$ yields, for each $k \in \{1, \dots, n\}$:
$$
\begin{align}
(\lambda T)v_k &= \lambda(Tv_k) \\[2mm]
&= \lambda \sum_{j=1}^m B_{j, k} w_j \\[2mm]
&= \sum_{j=1}^m (\lambda B_{j, k}) w_j \tag{6}
\end{align}
$$
Equating the expansion of $(\lambda T)v_k$ in step 5 with step 6 gives:
$$
\begin{gather}
\sum_{j=1}^m D_{j, k} w_j = \sum_{j=1}^m (\lambda B_{j, k}) w_j \tag{7}
\end{gather}
$$
Because $w_1, \dots, w_m$ is a basis of $W$, the [[Proof of the Unique Representation Criterion for a Basis|unique representation criterion for a basis]] applied to step 7 forces:
$$
\begin{gather}
D_{j, k} = \lambda B_{j, k} \tag{8}
\end{gather}
$$
for all $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, n\}$. By the [[Chapter 3 - Matrices|definition of scalar multiplication of a matrix]], $\lambda B_{j, k} = (\lambda B)_{j, k}$. Because $D$ and $\lambda B$ are both $m$-by-$n$ matrices with identical entries in step 8, $\mathcal{M}(\lambda T) = \lambda \mathcal{M}(T)$.
$$\textbf{Q.E.D.}$$