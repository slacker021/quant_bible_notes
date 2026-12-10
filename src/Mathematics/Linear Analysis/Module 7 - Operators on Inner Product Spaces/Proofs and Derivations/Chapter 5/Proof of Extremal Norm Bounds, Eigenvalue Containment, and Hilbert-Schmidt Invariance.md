---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]] with additive identity $0_{\mathbb{F}}$, let $V$ and $W$ be finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product spaces]] over $\mathbb{F}$ with additive identities $0_V \in V$ and $0_W \in W$, inner products $\langle \cdot, \cdot \rangle_V$ and $\langle \cdot, \cdot \rangle_W$, and induced norms $\|\cdot\|_V$ and $\|\cdot\|_W$, and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. Set $n := \dim V \ge 0$ and $M := \dim W \ge 0$, and let $s_1 \ge \dots \ge s_n \ge 0$ denote the singular values of $T$. Taking $V = W = \mathbb{R}^2$ with the [[Proof of Algebraic Properties of Fn|Euclidean inner product]] and $T(x_1, x_2) := (3 x_1, 2 x_2)$—which has singular values $s_1 = 3, s_2 = 2$, eigenvalues $\lambda \in \{2, 3\}$ satisfying $s_2 \le |\lambda| \le s_1$, extremal norm bounds $2\|v\| \le \|T v\| \le 3\|v\|$, and Hilbert–Schmidt sum $\|T e_1\|^2 + \|T e_2\|^2 = \|T^* e_1\|^2 + \|T^* e_2\|^2 = 3^2 + 2^2 = 13$—supplies an explicit non-degenerate **Non-Vacuity Witness** satisfying all claims simultaneously.

---
### Boundary Case ($\dim V = 0$ or $\dim W = 0$)
If $n = 0$ (so $V = \{0_V\}$), then $T = 0_{\mathcal{L}(V, W)}$ and $T^* = 0_{\mathcal{L}(W, V)}$. All sums in Part 1 over an orthonormal basis of $V$ and over the empty list of singular values equal $0$, and $\|T^* w_j\|_V = 0$ for every orthonormal basis $(w_1, \dots, w_M)$ of $W$; in Part 2, the only vector $v = 0_V$ has no eigenvalues (no nonzero vectors exist in $V$), and if $M = 0$ while $n \ge 1$, then $T = 0_{\mathcal{L}(V, W)}$, $s_1 = \dots = s_n = 0$, and all sums and bounds hold trivially with $0 = 0$. Assume henceforth that $n \ge 1$ and $M \ge 1$.

---
### Part 1: Hilbert–Schmidt Invariance via Parseval's Identity
Let $(v_1, \dots, v_n)$ be any orthonormal basis of $V$ and let $(w_1, \dots, w_M)$ be any [[Proof of Existence of an Orthonormal Basis in Finite-Dimensional Spaces|orthonormal basis]] of $W$. For each $k \in \{1, \dots, n\}$, applying [[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates|Parseval's identity]] to $T v_k \in W$ with respect to the orthonormal basis $(w_1, \dots, w_M)$ of $W$ yields:
$$
\|T v_k\|_W^2 = \sum_{j=1}^M |\langle T v_k, w_j \rangle_W|^2.
$$
Summing over $k = 1, \dots, n$ and invoking the [[Proof of Linearity of the Adjoint Map|defining property of the adjoint]] ($\langle T v_k, w_j \rangle_W = \langle v_k, T^* w_j \rangle_V$) together with conjugate symmetry ($|\langle v_k, T^* w_j \rangle_V| = |\overline{\langle T^* w_j, v_k \rangle_V}| = |\langle T^* w_j, v_k \rangle_V|$) gives:
$$
\begin{gather}
\sum_{k=1}^n \|T v_k\|_W^2 = \sum_{k=1}^n \sum_{j=1}^M |\langle T v_k, w_j \rangle_W|^2 = \sum_{j=1}^M \sum_{k=1}^n |\langle T^* w_j, v_k \rangle_V|^2 = \sum_{j=1}^M \|T^* w_j\|_V^2, \tag{1}
\end{gather}
$$
where the final equality applies Parseval's identity in $V$ to each $T^* w_j \in V$ with respect to the orthonormal basis $(v_1, \dots, v_n)$.

Because the right-hand side of step 1 does not depend on $(v_1, \dots, v_n)$, the sum $\sum_{k=1}^n \|T v_k\|_W^2$ takes the same value for every orthonormal basis of $V$. Now let $(e_1, \dots, e_n)$ be an orthonormal basis of $V$ consisting of eigenvectors of the positive operator $T^* T$ such that $T^* T e_k = s_k^2 e_k$ for each $k \in \{1, \dots, n\}$ (guaranteed by the [[Proof of The Real Spectral Theorem|Real Spectral Theorem]] when $\mathbb{F} = \mathbb{R}$ and the [[Proof of The Complex Spectral Theorem|Complex Spectral Theorem]] when $\mathbb{F} = \mathbb{C}$, since $T^* T$ is self-adjoint and positive). For each $k \in \{1, \dots, n\}$:
$$
\|T e_k\|_W^2 = \langle T e_k, T e_k \rangle_W = \langle T^* T e_k, e_k \rangle_V = \langle s_k^2 e_k, e_k \rangle_V = s_k^2 \|e_k\|_V^2 = s_k^2.
$$
Summing over $k = 1, \dots, n$ and combining with step 1 yields, for every orthonormal basis $(v_1, \dots, v_n)$ of $V$ and every orthonormal basis $(w_1, \dots, w_M)$ of $W$:
$$
\sum_{k=1}^n \|T v_k\|_W^2 = \sum_{j=1}^M \|T^* w_j\|_V^2 = \sum_{k=1}^n \|T e_k\|_W^2 = \sum_{k=1}^n s_k^2.
$$

---
### Part 2: Extremal Norm Bounds and Eigenvalue Containment
Let $(e_1, \dots, e_n)$ be the orthonormal basis of $V$ from Part 1 satisfying $T^* T e_k = s_k^2 e_k$ for all $k \in \{1, \dots, n\}$. For any $v \in V$, [[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates|Fourier expansion and Parseval's identity]] give $v = \sum_{k=1}^n \langle v, e_k \rangle_V e_k$ and $\|v\|_V^2 = \sum_{k=1}^n |\langle v, e_k \rangle_V|^2$. Consequently:
$$
\begin{gather}
\|T v\|_W^2 = \langle T v, T v \rangle_W = \langle T^* T v, v \rangle_V = \left\langle \sum_{k=1}^n s_k^2 \langle v, e_k \rangle_V e_k, \, \sum_{j=1}^n \langle v, e_j \rangle_V e_j \right\rangle_V = \sum_{k=1}^n s_k^2 |\langle v, e_k \rangle_V|^2, \tag{2}
\end{gather}
$$
where the last equality uses $\langle e_k, e_j \rangle_V = \delta_{kj}$ and $\langle v, e_k \rangle_V \overline{\langle v, e_k \rangle_V} = |\langle v, e_k \rangle_V|^2$.

Because $s_n \le s_k \le s_1$ and $s_k \ge 0$ for all $k \in \{1, \dots, n\}$, it follows that $s_n^2 \le s_k^2 \le s_1^2$. Multiplying by $|\langle v, e_k \rangle_V|^2 \ge 0$ and summing over $k = 1, \dots, n$ in step 2 gives:
$$
s_n^2 \|v\|_V^2 = \sum_{k=1}^n s_n^2 |\langle v, e_k \rangle_V|^2 \le \|T v\|_W^2 \le \sum_{k=1}^n s_1^2 |\langle v, e_k \rangle_V|^2 = s_1^2 \|v\|_V^2.
$$
Taking nonnegative square roots (since $s_n, s_1, \|v\|_V, \|T v\|_W \ge 0$) establishes the extremal norm bounds:
$$
\begin{gather}
s_n \|v\|_V \le \|T v\|_W \le s_1 \|v\|_V \qquad (\forall v \in V). \tag{3}
\end{gather}
$$

Finally, suppose $W = V$ so $T \in \mathcal{L}(V)$, and let $\lambda \in \mathbb{F}$ be an eigenvalue of $T$. Then there exists a nonzero vector $v \in V$ ($v \neq 0_V$, so $\|v\|_V > 0$) such that $T v = \lambda v$. Applying step 3 to this eigenvector $v$ gives:
$$
s_n \|v\|_V \le \|T v\|_V = \|\lambda v\|_V = |\lambda| \|v\|_V \le s_1 \|v\|_V.
$$
Dividing throughout by $\|v\|_V > 0$ yields $s_n \le |\lambda| \le s_1$.
$$\textbf{Q.E.D.}$$