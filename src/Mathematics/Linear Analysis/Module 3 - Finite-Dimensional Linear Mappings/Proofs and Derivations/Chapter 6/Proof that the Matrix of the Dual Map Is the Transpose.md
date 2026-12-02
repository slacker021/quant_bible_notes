---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be finite-dimensional vector spaces over $\mathbb{F}$ with unique additive identities $0_V \in V$ and $0_W \in W$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimensions $n := \dim V \ge 0$ and $m := \dim W \ge 0$, let $v_1, \dots, v_n$ be a basis of $V$ with dual basis $\varphi_1, \dots, \varphi_n$ of $V'$, let $w_1, \dots, w_m$ be a basis of $W$ with dual basis $\psi_1, \dots, \psi_m$ of $W'$ ([[Chapter 6 - Duality]], verified bases in [[Proof that the Dual Basis Is a Basis of the Dual Space]]), and let $T \in \mathcal{L}(V, W)$ be a linear map with dual map $T' \in \mathcal{L}(W', V')$ (Proposition 1 of [[Proof of Algebraic Properties of Dual Maps]]). Compute $\mathcal{M}(T) := \mathcal{M}\big(T, (v_1, \dots, v_n), (w_1, \dots, w_m)\big) \in \mathbb{F}^{m, n}$ and $\mathcal{M}(T') := \mathcal{M}\big(T', (\psi_1, \dots, \psi_m), (\varphi_1, \dots, \varphi_n)\big) \in \mathbb{F}^{n, m}$ ([[Chapter 3 - Matrices]]). Taking $V = W = \mathbb{F}^2$ with standard bases and their dual bases ([[Proof of Algebraic Properties of Fn]]) and $T(x_1, x_2) := (x_1 + 2x_2, 3x_1 + 4x_2)$—where $\mathcal{M}(T) = \begin{pmatrix} 1_{\mathbb{F}} & 2 \\ 3 & 4 \end{pmatrix}$ and $\mathcal{M}(T') = \begin{pmatrix} 1_{\mathbb{F}} & 3 \\ 2 & 4 \end{pmatrix} = (\mathcal{M}(T))^{\mathrm{t}}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($n = 0$ or $m = 0$)
If $n = 0$ or $m = 0$, then one or both of the bases $v_1, \dots, v_n$ and $w_1, \dots, w_m$ (and hence their dual bases $\varphi_1, \dots, \varphi_n$ and $\psi_1, \dots, \psi_m$) are empty lists. In this case $\mathcal{M}(T)$ is the unique empty $m$-by-$n$ matrix, whose transpose $(\mathcal{M}(T))^{\mathrm{t}}$ is the unique empty $n$-by-$m$ matrix ([[Chapter 3 - Matrices]]), coinciding with $\mathcal{M}(T') \in \mathbb{F}^{n, m}$.

---
### Entrywise Comparison for $m, n \ge 1$
Assume henceforth that $m \ge 1$ and $n \ge 1$, and set $A := \mathcal{M}(T) \in \mathbb{F}^{m, n}$ and $C := \mathcal{M}(T') \in \mathbb{F}^{n, m}$. By definition of the transpose ([[Chapter 3 - Matrices]]), $A^{\mathrm{t}} \in \mathbb{F}^{n, m}$ has the same dimensions as $C$ and satisfies $(A^{\mathrm{t}})_{k, j} = A_{j, k}$ for all $k \in \{1, \dots, n\}$ and $j \in \{1, \dots, m\}$.

Fix arbitrary indices $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, n\}$.

1. **Evaluation via $C = \mathcal{M}(T')$:** By definition of the matrix of $T' \in \mathcal{L}(W', V')$ with respect to the bases $\psi_1, \dots, \psi_m$ of $W'$ and $\varphi_1, \dots, \varphi_n$ of $V'$ ([[Chapter 3 - Matrices]]):
$$
\begin{gather}
T'(\psi_j) = \sum_{r=1}^n C_{r, j} \varphi_r \tag{1}
\end{gather}
$$
   Using $T'(\psi_j) = \psi_j \circ T$ ([[Chapter 6 - Duality]]), evaluating both sides of step 1 at $v_k \in V$, applying pointwise operations in $V'$ ([[Chapter 1 - Vector Space of Linear Maps]]), and substituting $\varphi_r(v_k) = 1_{\mathbb{F}}$ for $r = k$ and $\varphi_r(v_k) = 0_{\mathbb{F}}$ for $r \neq k$ gives:
$$
\begin{gather}
(\psi_j \circ T)(v_k) = \left(\sum_{r=1}^n C_{r, j} \varphi_r\right)(v_k) = \sum_{r=1}^n C_{r, j} \varphi_r(v_k) = C_{k, j} \tag{2}
\end{gather}
$$
2. **Evaluation via $A = \mathcal{M}(T)$:** By definition of the matrix of $T \in \mathcal{L}(V, W)$ with respect to the bases $v_1, \dots, v_n$ of $V$ and $w_1, \dots, w_m$ of $W$ ([[Chapter 3 - Matrices]]):
$$
\begin{gather}
T v_k = \sum_{r=1}^m A_{r, k} w_r \tag{3}
\end{gather}
$$
   Applying $\psi_j \in W' = \mathcal{L}(W, \mathbb{F})$ to step 3, invoking Proposition 3 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]], and substituting $\psi_j(w_r) = 1_{\mathbb{F}}$ for $r = j$ and $\psi_j(w_r) = 0_{\mathbb{F}}$ for $r \neq j$ gives:
$$
\begin{gather}
(\psi_j \circ T)(v_k) = \psi_j(T v_k) = \psi_j\!\left(\sum_{r=1}^m A_{r, k} w_r\right) = \sum_{r=1}^m A_{r, k} \psi_j(w_r) = A_{j, k} \tag{4}
\end{gather}
$$

Equating step 2 and step 4 yields $C_{k, j} = A_{j, k} = (A^{\mathrm{t}})_{k, j}$. Because this equality holds for every $k \in \{1, \dots, n\}$ and every $j \in \{1, \dots, m\}$, it follows that $C = A^{\mathrm{t}}$, that is, $\mathcal{M}(T') = (\mathcal{M}(T))^{\mathrm{t}}$.
$$\textbf{Q.E.D.}$$