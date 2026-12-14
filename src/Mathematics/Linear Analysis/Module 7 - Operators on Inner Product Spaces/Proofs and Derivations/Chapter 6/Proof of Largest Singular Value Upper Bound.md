---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]] with additive identity $0_{\mathbb{F}}$, let $V$ and $W$ be finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product spaces]] over $\mathbb{F}$ with additive identities $0_V \in V$ and $0_W \in W$, inner products $\langle \cdot, \cdot \rangle_V$ and $\langle \cdot, \cdot \rangle_W$, and induced norms $\|\cdot\|_V$ and $\|\cdot\|_W$, and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. Taking $V = W = \mathbb{R}^2$ with the [[Proof of Algebraic Properties of Fn|Euclidean inner product]] and $T(x_1, x_2) := (3x_1, 2x_2)$—which has singular values $s_1 = 3$ and $s_2 = 2$, and satisfies $\|T(x_1, x_2)\|_W = \sqrt{9x_1^2 + 4x_2^2} \le 3\sqrt{x_1^2 + x_2^2} = s_1 \|(x_1, x_2)\|_V$ for all $(x_1, x_2) \in \mathbb{R}^2$—supplies an explicit non-degenerate **Non-Vacuity Witness** satisfying all hypotheses.

---
### Boundary Case ($T = 0_{\mathcal{L}(V, W)}$)
If $T = 0_{\mathcal{L}(V, W)}$ (which includes the cases $\dim V = 0$ and $\dim W = 0$), then for every $v \in V$, $\|Tv\|_W = \|0_W\|_W = 0$. When $\dim V \ge 1$, the singular values of $T$ are all $0$, so $s_1 = 0$ and $\|Tv\|_W = 0 \le 0 \cdot \|v\|_V = s_1 \|v\|_V$ for all $v \in V$. (When $\dim V = 0$, $V = \{0_V\}$, so $\|T 0_V\|_W = 0 \le c \|0_V\|_V$ for every $c \ge 0$.)

---
### Main Case ($T \neq 0_{\mathcal{L}(V, W)}$)
Assume now that $T \neq 0_{\mathcal{L}(V, W)}$, so $m := \dim \operatorname{range} T \ge 1$ and $\dim V \ge 1$. Let $s_1 \ge s_2 \ge \dots \ge s_m > 0$ denote the positive singular values of $T$; because any remaining singular values (when $m < \dim V$) equal $0 < s_m \le s_1$, $s_1$ is the largest singular value of $T$. By the [[Proof of Singular Value Decomposition for Linear Maps|singular value decomposition for linear maps]], there exist orthonormal lists $(e_1, \dots, e_m)$ in $V$ and $(f_1, \dots, f_m)$ in $W$ such that:
$$
\begin{gather}
Tv = \sum_{k=1}^m s_k \langle v, e_k \rangle_V f_k \qquad (\forall v \in V). \tag{1}
\end{gather}
$$
Fix an arbitrary vector $v \in V$. Because $(f_1, \dots, f_m)$ is an orthonormal list in $W$, applying the [[Proof of Norm Characterization of Orthonormal Lists|norm characterization of orthonormal lists]] (or the [[Proof of the Pythagorean Theorem in Inner Product Spaces|Pythagorean theorem]]) to step 1 yields:
$$
\|Tv\|_W^2 = \left\| \sum_{k=1}^m s_k \langle v, e_k \rangle_V f_k \right\|_W^2 = \sum_{k=1}^m \left| s_k \langle v, e_k \rangle_V \right|^2 = \sum_{k=1}^m s_k^2 \left| \langle v, e_k \rangle_V \right|^2.
$$
Because $0 < s_k \le s_1$ for every $k \in \{1, \dots, m\}$, it follows that $s_k^2 \le s_1^2$. Since $|\langle v, e_k \rangle_V|^2 \ge 0$ for each $k \in \{1, \dots, m\}$,
$$
\begin{gather}
\|Tv\|_W^2 \le s_1^2 \sum_{k=1}^m \left| \langle v, e_k \rangle_V \right|^2. \tag{2}
\end{gather}
$$
Because $(e_1, \dots, e_m)$ is an orthonormal list in $V$, [[Proof of Bessel's Inequality and Span Equality Criterion|Bessel's inequality]] applies to $v$ and gives:
$$
\sum_{k=1}^m \left| \langle v, e_k \rangle_V \right|^2 \le \|v\|_V^2.
$$
Multiplying by $s_1^2 > 0$ and substituting into step 2 yields $\|Tv\|_W^2 \le s_1^2 \|v\|_V^2$. Since $\|Tv\|_W \ge 0$, $s_1 > 0$, and $\|v\|_V \ge 0$, taking nonnegative square roots of both sides establishes $\|Tv\|_W \le s_1 \|v\|_V$ for all $v \in V$.
$$\textbf{Q.E.D.}$$