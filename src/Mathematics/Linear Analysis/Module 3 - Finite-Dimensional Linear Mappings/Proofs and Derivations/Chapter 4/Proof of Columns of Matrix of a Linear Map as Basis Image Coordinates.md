---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be finite-dimensional vector spaces over $\mathbb{F}$ with fixed bases $v_1, \dots, v_n$ of $V$ and $w_1, \dots, w_m$ of $W$ where $n := \dim V \ge 1$ and $m := \dim W \ge 1$, let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]], and fix an integer $k \in \{1, \dots, n\}$. Taking $V = \mathbb{F}^2$ and $W = \mathbb{F}^2$ with [[Proof of Algebraic Properties of Fn|standard bases]] and $T(x_1, x_2) := (x_1 + 3x_2, 2x_1 + 5x_2)$—where $\mathcal{M}(T) = \begin{pmatrix} 1_{\mathbb{F}} & 3 \\ 2 & 5 \end{pmatrix}$ has second column $\begin{pmatrix} 3 \\ 5 \end{pmatrix} = \mathcal{M}(Te_2)$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously. (Note that in the boundary case $n = 0$, the domain basis is empty so there are no columns $1 \le k \le n$ to index; in the boundary case $m = 0$ with $n \ge 1$, both $\mathcal{M}(T)_{\cdot, k}$ and $\mathcal{M}(Tv_k)$ are the unique empty $0$-by-$1$ matrix.)

---
### Entrywise Comparison of $\mathcal{M}(T)_{\cdot, k}$ and $\mathcal{M}(T v_k)$
Set $A := \mathcal{M}(T) = \mathcal{M}(T, (v_1, \dots, v_n), (w_1, \dots, w_m)) \in \mathbb{F}^{m, n}$. By definition of the [[Chapter 3 - Matrices|matrix of a linear map]], the entries $A_{1, k}, \dots, A_{m, k} \in \mathbb{F}$ in column $k$ of $A$ are defined by the unique basis expansion of $Tv_k$ along $w_1, \dots, w_m$:
$$
\begin{gather}
T v_k = \sum_{j=1}^m A_{j, k} w_j = A_{1, k} w_1 + \cdots + A_{m, k} w_m \tag{1}
\end{gather}
$$
By definition of the [[Chapter 3 - Matrices|$k$-th column slice]], $\mathcal{M}(T)_{\cdot, k} = A_{\cdot, k} \in \mathbb{F}^{m, 1}$ is the $m$-by-$1$ column matrix:
$$
\begin{gather}
\mathcal{M}(T)_{\cdot, k} = \begin{pmatrix} A_{1, k} \\ \vdots \\ A_{m, k} \end{pmatrix} \tag{2}
\end{gather}
$$
On the other hand, by definition of the [[Chapter 4 - Invertibility and Isomorphisms|matrix of a vector]] with respect to the basis $w_1, \dots, w_m$ of $W$, $\mathcal{M}(T v_k) \in \mathbb{F}^{m, 1}$ is the $m$-by-$1$ column matrix:
$$
\begin{gather}
\mathcal{M}(T v_k) = \begin{pmatrix} b_1 \\ \vdots \\ b_m \end{pmatrix} \tag{3}
\end{gather}
$$
where $b_1, \dots, b_m \in \mathbb{F}$ are the scalars satisfying $T v_k = b_1 w_1 + \cdots + b_m w_m$. Equating this expansion with step 1 yields:
$$
\begin{gather}
\sum_{j=1}^m b_j w_j = T v_k = \sum_{j=1}^m A_{j, k} w_j \tag{4}
\end{gather}
$$
Because $w_1, \dots, w_m$ is a basis of $W$, the [[Proof of the Unique Representation Criterion for a Basis|Unique Representation Criterion for a Basis]] applied to step 4 forces $b_j = A_{j, k}$ for every $j \in \{1, \dots, m\}$. Comparing step 2 and step 3 entry by entry therefore establishes $\mathcal{M}(T)_{\cdot, k} = \mathcal{M}(T v_k)$.
$$\textbf{Q.E.D.}$$