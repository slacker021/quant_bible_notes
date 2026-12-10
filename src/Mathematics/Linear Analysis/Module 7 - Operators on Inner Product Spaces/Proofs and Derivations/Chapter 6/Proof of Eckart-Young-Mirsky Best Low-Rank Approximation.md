---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]] with additive identity $0_{\mathbb{F}}$, and let $V$ and $W$ be finite-dimensional inner product spaces over $\mathbb{F}$ with additive identities $0_V \in V$ and $0_W \in W$, inner products $\langle \cdot, \cdot \rangle_V$ and $\langle \cdot, \cdot \rangle_W$, and [[Chapter 1 - Inner Products and Norms|induced norms]] $\|\cdot\|_V$ and $\|\cdot\|_W$. Suppose $T \in \mathcal{L}(V, W)$ has positive singular values $s_1 \ge s_2 \ge \dots \ge s_m > 0$ (where $m := \dim \operatorname{range} T$), and let $k \in \mathbb{Z}$ satisfy $1 \le k < m$ (so $m \ge 2$, and hence $\dim V \ge 2$ and $\dim W \ge 2$). Let
$$
\begin{gather}
Tv = \sum_{j=1}^m s_j \langle v, e_j \rangle_V f_j \qquad (\forall v \in V) \tag{1}
\end{gather}
$$
be a [[Proof of Singular Value Decomposition for Linear Maps|singular value decomposition]] of $T$ with orthonormal lists $(e_1, \dots, e_m)$ in $V$ and $(f_1, \dots, f_m)$ in $W$, and define $T_k \in \mathcal{L}(V, W)$ by:
$$
T_k v := \sum_{j=1}^k s_j \langle v, e_j \rangle_V f_j \qquad (\forall v \in V).
$$
Taking $V = W = \mathbb{R}^3$ with the [[Proof of Algebraic Properties of Fn|Euclidean inner product]], $T(x_1, x_2, x_3) := (5x_1, 3x_2, x_3)$ ($m = 3$, singular values $s_1 = 5, s_2 = 3, s_3 = 1$), and $k = 1$—for which $T_1(x_1, x_2, x_3) = (5x_1, 0, 0)$ satisfies $\dim \operatorname{range} T_1 = 1$ and $\|T - T_1\|_{\mathrm{op}} = 3 = s_2$, attaining the minimum of $\|T - S\|_{\mathrm{op}}$ over all $S \in \mathcal{L}(\mathbb{R}^3)$ with $\dim \operatorname{range} S \le 1$—supplies an explicit non-degenerate **Non-Vacuity Witness** satisfying all hypotheses.

---
### Part 1: Rank and Approximation Error of $T_k$
First, for every $v \in V$, $T_k v = \sum_{j=1}^k s_j \langle v, e_j \rangle_V f_j \in \operatorname{span}(f_1, \dots, f_k)$. Conversely, for each $i \in \{1, \dots, k\}$, orthonormality of $(e_1, \dots, e_m)$ gives $\langle e_i, e_j \rangle_V = \delta_{ij}$, so $T_k e_i = s_i f_i$, whence $f_i = s_i^{-1} T_k e_i \in \operatorname{range} T_k$ (since $s_i > 0$). Thus $\operatorname{range} T_k = \operatorname{span}(f_1, \dots, f_k)$. Because $(f_1, \dots, f_k)$ is orthonormal, it is [[Proof of Linear Independence of Orthonormal Lists|linearly independent]] and therefore forms a basis of $\operatorname{range} T_k$, yielding $\dim \operatorname{range} T_k = k$.

Second, subtracting $T_k v$ from step 1 gives, for every $v \in V$:
$$
(T - T_k)v = \sum_{j=k+1}^m s_j \langle v, e_j \rangle_V f_j.
$$
Because $(f_{k+1}, \dots, f_m)$ is orthonormal in $W$ and $s_{k+1} \ge \dots \ge s_m > 0$, the [[Proof of Norm Characterization of Orthonormal Lists|norm characterization of orthonormal lists]] and [[Proof of Bessel's Inequality and Span Equality Criterion|Bessel's inequality]] applied to the orthonormal list $(e_{k+1}, \dots, e_m)$ in $V$ give, for every $v \in V$:
$$
\|(T - T_k)v\|_W^2 = \sum_{j=k+1}^m s_j^2 \left|\langle v, e_j \rangle_V\right|^2 \le s_{k+1}^2 \sum_{j=k+1}^m \left|\langle v, e_j \rangle_V\right|^2 \le s_{k+1}^2 \|v\|_V^2.
$$
Taking nonnegative square roots yields $\|(T - T_k)v\|_W \le s_{k+1} \|v\|_V$ for all $v \in V$, so $\|T - T_k\|_{\mathrm{op}} \le s_{k+1}$ by the [[Proof of Alternative Characterizations of the Operator Norm|alternative characterization of the operator norm]]. On the other hand, $\|e_{k+1}\|_V = 1 \le 1$ and $(T - T_k)e_{k+1} = s_{k+1} f_{k+1}$, so $\|(T - T_k)e_{k+1}\|_W = s_{k+1} \|f_{k+1}\|_W = s_{k+1}$. Hence:
$$
\begin{gather}
\|T - T_k\|_{\mathrm{op}} = s_{k+1}. \tag{2}
\end{gather}
$$

---
### Part 2: Lower Bound for Arbitrary Rank-At-Most-$k$ Maps
Let $S \in \mathcal{L}(V, W)$ be any linear map with $\dim \operatorname{range} S \le k$. Consider the list $(S e_1, \dots, S e_{k+1})$ of $k + 1$ vectors in $\operatorname{range} S$. Because $\dim \operatorname{range} S \le k < k + 1$, this list cannot be [[Proof of Length of Linearly Independent Lists vs Spanning Lists|linearly independent]] and is therefore linearly dependent. Consequently, there exist scalars $a_1, \dots, a_{k+1} \in \mathbb{F}$, not all equal to $0_{\mathbb{F}}$, such that:
$$
\sum_{j=1}^{k+1} a_j S e_j = 0_W.
$$
Define $v := \sum_{j=1}^{k+1} a_j e_j \in V$. Because $(e_1, \dots, e_{k+1})$ is orthonormal, it is [[Proof of Linear Independence of Orthonormal Lists|linearly independent]], and since $a_1, \dots, a_{k+1}$ are not all $0_{\mathbb{F}}$, it follows that $v \neq 0_V$ and hence $\|v\|_V > 0$. By linearity of $S$, $Sv = \sum_{j=1}^{k+1} a_j S e_j = 0_W$.

Moreover, by orthonormality of $(e_1, \dots, e_m)$, step 1 gives $T e_j = s_j f_j$ for each $j \in \{1, \dots, k+1\}$. Using the [[Proof of Norm Characterization of Orthonormal Lists|norm characterization of orthonormal lists]] on both $(e_1, \dots, e_{k+1})$ in $V$ and $(f_1, \dots, f_{k+1})$ in $W$, together with $s_1 \ge \dots \ge s_{k+1} > 0$:
$$
\begin{align*}
\|(T - S)v\|_W^2 &= \|Tv\|_W^2 = \left\| \sum_{j=1}^{k+1} s_j a_j f_j \right\|_W^2 \\
&= \sum_{j=1}^{k+1} s_j^2 |a_j|^2 \ge s_{k+1}^2 \sum_{j=1}^{k+1} |a_j|^2 = s_{k+1}^2 \|v\|_V^2.
\end{align*}
$$
Taking nonnegative square roots yields $\|(T - S)v\|_W \ge s_{k+1} \|v\|_V$. Because $\|v\|_V > 0$, the [[Proof of Alternative Characterizations of the Operator Norm|alternative characterization of the operator norm]] implies:
$$
\|T - S\|_{\mathrm{op}} \ge \frac{\|(T - S)v\|_W}{\|v\|_V} \ge s_{k+1}.
$$
Combining this lower bound with $\dim \operatorname{range} T_k = k \le k$ and step 2 establishes:
$$
\min\{\|T - S\|_{\mathrm{op}} : S \in \mathcal{L}(V, W) \text{ and } \dim \operatorname{range} S \le k\} = \|T - T_k\|_{\mathrm{op}} = s_{k+1}.
$$
$$\textbf{Q.E.D.}$$