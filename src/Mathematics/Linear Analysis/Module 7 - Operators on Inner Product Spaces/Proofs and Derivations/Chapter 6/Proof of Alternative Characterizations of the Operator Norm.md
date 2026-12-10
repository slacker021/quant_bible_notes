---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ and $W$ be finite-dimensional inner product spaces over $\mathbb{F}$ with additive identities $0_V \in V$ and $0_W \in W$, [[Chapter 1 - Inner Products and Norms|inner products]] $\langle \cdot, \cdot \rangle_V$ and $\langle \cdot, \cdot \rangle_W$, and induced norms $\|\cdot\|_V$ and $\|\cdot\|_W$, and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. Recall from the [[Proof of Norm Axioms and Metric Structure of the Operator Norm|operator norm definition]] that $\|T\|_{\mathrm{op}} := \max\{\|Tv\|_W : v \in V \text{ and } \|v\|_V \le 1\}$. Taking $V = W = \mathbb{R}^2$ with the [[Proof of Algebraic Properties of Fn|Euclidean inner product]] and $T(x_1, x_2) := (3x_1, 2x_2)$—which has largest singular value $s_1 = 3$, satisfies $\max_{\|v\|_V \le 1} \|Tv\|_W = \max_{\|v\|_V = 1} \|Tv\|_W = \|T(1, 0)\|_W = 3$, and has $c = 3$ as the smallest constant satisfying $\|Tv\|_W \le c\|v\|_V$ for all $v \in \mathbb{R}^2$—supplies an explicit non-degenerate **Non-Vacuity Witness** satisfying all characterizations simultaneously.

---
### Boundary Case ($\dim V = 0$)
If $\dim V = 0$, then $V = \{0_V\}$ and $T = 0_{\mathcal{L}(V, W)}$, so $\|T\|_{\mathrm{op}} = 0$. The unit sphere $\{v \in V : \|v\|_V = 1\}$ is empty (so Part 2 requires $\dim V \ge 1$), and $T$ has an empty list of singular values. For Part 3, $\|T 0_V\|_W = 0 \le c \|0_V\|_V = 0$ holds for every $c \in \mathbb{R}$, so there is no smallest real number $c$ unless restricted to $c \ge 0$, in which case the smallest such $c \ge 0$ is $c = 0 = \|T\|_{\mathrm{op}}$. Assume henceforth that $\dim V \ge 1$.

---
### Part 1: Equality with the Largest Singular Value
Let $s_1 \ge \dots \ge s_n \ge 0$ be the singular values of $T$, where $n := \dim V \ge 1$, so $s_1$ is the largest singular value of $T$. By the [[Proof of Largest Singular Value Upper Bound|largest singular value upper bound]], $\|Tv\|_W \le s_1 \|v\|_V$ for all $v \in V$. Consequently, for every $v \in V$ with $\|v\|_V \le 1$:
$$
\|Tv\|_W \le s_1 \|v\|_V \le s_1.
$$
If $T = 0_{\mathcal{L}(V, W)}$, then $s_1 = 0$, and $0_V \in V$ satisfies $\|0_V\|_V = 0 \le 1$ and $\|T 0_V\|_W = 0 = s_1$. If $T \neq 0_{\mathcal{L}(V, W)}$, let $m := \dim \operatorname{range} T \ge 1$ and let
$$
Tv = \sum_{k=1}^m s_k \langle v, e_k \rangle_V f_k \qquad (\forall v \in V)
$$
be a [[Proof of Singular Value Decomposition for Linear Maps|singular value decomposition]] of $T$ with orthonormal lists $(e_1, \dots, e_m)$ in $V$ and $(f_1, \dots, f_m)$ in $W$. Taking $v = e_1$ (which satisfies $\|e_1\|_V = 1 \le 1$) and using $\langle e_1, e_k \rangle_V = \delta_{1k}$ gives $Te_1 = s_1 f_1$, whence $\|Te_1\|_W = s_1 \|f_1\|_W = s_1$. In both cases, the maximum of $\{\|Tv\|_W : v \in V \text{ and } \|v\|_V \le 1\}$ exists and equals $s_1$:
$$
\begin{gather}
\|T\|_{\mathrm{op}} = \max\{\|Tv\|_W : v \in V \text{ and } \|v\|_V \le 1\} = s_1. \tag{1}
\end{gather}
$$

---
### Part 2: Unit-Sphere Characterization
Because $\{v \in V : \|v\|_V = 1\} \subseteq \{v \in V : \|v\|_V \le 1\}$ and $\dim V \ge 1$ (so the unit sphere $\{v \in V : \|v\|_V = 1\}$ is nonempty, containing any vector of an [[Proof of Existence of an Orthonormal Basis in Finite-Dimensional Spaces|orthonormal basis]] of $V$), every $u \in V$ with $\|u\|_V = 1$ satisfies $\|Tu\|_W \le \|T\|_{\mathrm{op}}$.

To show that $\|T\|_{\mathrm{op}}$ is attained on the unit sphere, let $v_0 \in V$ satisfy $\|v_0\|_V \le 1$ and $\|Tv_0\|_W = \|T\|_{\mathrm{op}}$ (by step 1). If $v_0 = 0_V$, then $\|T\|_{\mathrm{op}} = \|T 0_V\|_W = 0$, and for any unit vector $u \in V$ ($\|u\|_V = 1$), $0 \le \|Tu\|_W \le \|T\|_{\mathrm{op}} = 0$, so $\|Tu\|_W = 0 = \|T\|_{\mathrm{op}}$. If $v_0 \neq 0_V$, then $0 < \|v_0\|_V \le 1$. Setting $u := \frac{1}{\|v_0\|_V} v_0$ gives [[Proof of Elementary Properties of the Induced Norm|$\|u\|_V = 1$]] and:
$$
\|Tu\|_W = \left\| T\!\left(\frac{v_0}{\|v_0\|_V}\right) \right\|_W = \frac{\|Tv_0\|_W}{\|v_0\|_V} \ge \|Tv_0\|_W = \|T\|_{\mathrm{op}}.
$$
Since $\|Tu\|_W \le \|T\|_{\mathrm{op}}$ also holds, $\|Tu\|_W = \|T\|_{\mathrm{op}}$. Therefore:
$$
\|T\|_{\mathrm{op}} = \max\{\|Tv\|_W : v \in V \text{ and } \|v\|_V = 1\}.
$$

---
### Part 3: Optimal Lipschitz Constant Characterization
First, for every $v \in V$:
$$
\begin{gather}
\|Tv\|_W \le \|T\|_{\mathrm{op}} \|v\|_V. \tag{2}
\end{gather}
$$
Indeed, if $v = 0_V$, both sides of step 2 equal $0$; if $v \neq 0_V$, then $\|v\|_V > 0$ and $u := \frac{1}{\|v\|_V} v$ satisfies $\|u\|_V = 1 \le 1$, so $\|Tu\|_W \le \|T\|_{\mathrm{op}}$, which upon multiplying by $\|v\|_V > 0$ yields $\|Tv\|_W \le \|T\|_{\mathrm{op}} \|v\|_V$.

Second, let $c \in \mathbb{R}$ be any real number such that $\|Tv\|_W \le c \|v\|_V$ for all $v \in V$. Taking any unit vector $u \in V$ ($\|u\|_V = 1$, which exists since $\dim V \ge 1$) gives $c = c\|u\|_V \ge \|Tu\|_W \ge 0$. Hence for every $v \in V$ with $\|v\|_V \le 1$:
$$
\|Tv\|_W \le c \|v\|_V \le c.
$$
Taking the maximum over all $v \in V$ with $\|v\|_V \le 1$ yields $\|T\|_{\mathrm{op}} \le c$. Combining this with step 2 shows that $\|T\|_{\mathrm{op}}$ is the smallest real number $c$ such that $\|Tv\|_W \le c \|v\|_V$ for all $v \in V$.
$$\textbf{Q.E.D.}$$