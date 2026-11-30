---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be finite-dimensional vector spaces over $\mathbb{F}$ with fixed bases $v_1, \dots, v_n$ of $V$ and $w_1, \dots, w_m$ of $W$ ($n := \dim V \ge 0$, $m := \dim W \ge 0$), let $T \in \mathcal{L}(V, W)$ be a linear map ([[Chapter 1 - Vector Space of Linear Maps]]), and let $v \in V$. Taking $V = \mathbb{F}^2$ and $W = \mathbb{F}^2$ with standard bases ([[Proof of Algebraic Properties of Fn]]), $T(x_1, x_2) := (x_1 + x_2, 2x_2)$, and $v := (3, 1_{\mathbb{F}})$—where $\mathcal{M}(T) = \begin{pmatrix} 1_{\mathbb{F}} & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 2 \end{pmatrix}$, $\mathcal{M}(v) = \begin{pmatrix} 3 \\ 1_{\mathbb{F}} \end{pmatrix}$, and $\mathcal{M}(Tv) = \begin{pmatrix} 4 \\ 2 \end{pmatrix} = \mathcal{M}(T)\mathcal{M}(v)$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($m = 0$ or $n = 0$)
1. **Zero Codomain ($m = 0$):** Here $W = \{0_W\}$ and the codomain basis is empty, so both $\mathcal{M}(Tv)$ and $\mathcal{M}(T)\mathcal{M}(v)$ are the unique empty $0$-by-$1$ matrix ([[Chapter 3 - Matrices]], [[Chapter 4 - Invertibility and Isomorphisms]]), giving $\mathcal{M}(Tv) = \mathcal{M}(T)\mathcal{M}(v)$.
2. **Zero Domain ($n = 0$ with $m \ge 1$):** Here $V = \{0_V\}$, so $v = 0_V$ and $Tv = T(0_V) = 0_W$ by Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]], whence $\mathcal{M}(Tv) = 0_{m, 1}$ by [[Proof of the Unique Representation Criterion for a Basis]]. Meanwhile, $\mathcal{M}(T)$ is the empty $m$-by-$0$ matrix and $\mathcal{M}(v)$ is the empty $0$-by-$1$ matrix, so every entry of $\mathcal{M}(T)\mathcal{M}(v)$ is the empty sum $0_{\mathbb{F}}$, giving $\mathcal{M}(T)\mathcal{M}(v) = 0_{m, 1} = \mathcal{M}(Tv)$.

---
### Linearity of the Vector-Coordinate Map $\mathcal{M}_W : W \to \mathbb{F}^{m, 1}$ ($m \ge 1$)
Assume henceforth that $n \ge 1$ and $m \ge 1$. Denote by $\mathcal{M}_W : W \to \mathbb{F}^{m, 1}$ the vector-matrix map assigning to each $w \in W$ its coordinate column $\mathcal{M}(w) \in \mathbb{F}^{m, 1}$ with respect to $w_1, \dots, w_m$ ([[Chapter 4 - Invertibility and Isomorphisms]]). By [[Proof of Vector Space Structure and Dimension of Matrix Spaces]], $\mathbb{F}^{m, 1}$ is a vector space over $\mathbb{F}$.

Let $y, z \in W$ and $\lambda \in \mathbb{F}$ be arbitrary. By [[Proof of the Unique Representation Criterion for a Basis]], there exist unique tuples $(a_1, \dots, a_m), (c_1, \dots, c_m) \in \mathbb{F}^m$ such that $y = \sum_{j=1}^m a_j w_j$ and $z = \sum_{j=1}^m c_j w_j$, meaning $\mathcal{M}_W(y) = (a_1, \dots, a_m)^{\mathrm{t}}$ and $\mathcal{M}_W(z) = (c_1, \dots, c_m)^{\mathrm{t}}$. By the vector space axioms in $W$ and entrywise operations in $\mathbb{F}^{m, 1}$:
$$
\begin{gather}
y + z = \sum_{j=1}^m (a_j + c_j) w_j \implies \mathcal{M}_W(y + z) = \begin{pmatrix} a_1 + c_1 \\ \vdots \\ a_m + c_m \end{pmatrix} = \mathcal{M}_W(y) + \mathcal{M}_W(z), \tag{1} \\[2mm]
\lambda y = \sum_{j=1}^m (\lambda a_j) w_j \implies \mathcal{M}_W(\lambda y) = \begin{pmatrix} \lambda a_1 \\ \vdots \\ \lambda a_m \end{pmatrix} = \lambda \mathcal{M}_W(y) \tag{2}
\end{gather}
$$
Step 1 and step 2 prove that $\mathcal{M}_W \in \mathcal{L}(W, \mathbb{F}^{m, 1})$ ([[Chapter 1 - Vector Space of Linear Maps]]).

---
### Column-Combination Expansion ($n \ge 1$, $m \ge 1$)
Because $v_1, \dots, v_n$ is a basis of $V$, [[Proof of the Unique Representation Criterion for a Basis]] yields unique scalars $b_1, \dots, b_n \in \mathbb{F}$ such that $v = \sum_{k=1}^n b_k v_k$, so that by definition ([[Chapter 4 - Invertibility and Isomorphisms]]):
$$
\begin{gather}
\mathcal{M}(v) = \begin{pmatrix} b_1 \\ \vdots \\ b_n \end{pmatrix} \in \mathbb{F}^{n, 1} \tag{3}
\end{gather}
$$
Applying Proposition 3 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] to $T \in \mathcal{L}(V, W)$ gives:
$$
\begin{gather}
T v = T\!\left(\sum_{k=1}^n b_k v_k\right) = \sum_{k=1}^n b_k (T v_k) \tag{4}
\end{gather}
$$
Applying $\mathcal{M}_W \in \mathcal{L}(W, \mathbb{F}^{m, 1})$ via Proposition 3 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] to step 4, substituting $\mathcal{M}(T v_k) = \mathcal{M}(T)_{\cdot, k}$ from [[Proof of Columns of Matrix of a Linear Map as Basis Image Coordinates]], and applying Proposition 1 of [[Proof of Matrix-Vector Products as Linear Combinations of Columns and Rows]] with step 3 yields:
$$
\begin{align}
\mathcal{M}(Tv) &= \mathcal{M}_W\!\left(\sum_{k=1}^n b_k (T v_k)\right) \\[2mm]
&= \sum_{k=1}^n b_k \mathcal{M}(T v_k) \\[2mm]
&= \sum_{k=1}^n b_k \mathcal{M}(T)_{\cdot, k} \\[2mm]
&= \mathcal{M}(T) \mathcal{M}(v) \tag{5}
\end{align}
$$
Step 5 establishes $\mathcal{M}(Tv) = \mathcal{M}(T)\mathcal{M}(v)$.
$$\textbf{Q.E.D.}$$