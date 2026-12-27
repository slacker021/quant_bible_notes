---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$, let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]], and let $v_1, \dots, v_m$ be a finite list of length $m \ge 0$ in $V$ such that $T v_1, \dots, T v_m$ is linearly independent in $W$ (where $m = 0$ denotes the empty list $()$). Taking $V = \mathbb{F}^3$ and $W = \mathbb{F}^2$ [[Proof of Algebraic Properties of Fn|over the scalar field]] $\mathbb{F}$ with $T(x_1, x_2, x_3) := (x_1, x_2)$, $v_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}}, 1_{\mathbb{F}})$, and $v_2 = (0_{\mathbb{F}}, 1_{\mathbb{F}}, 1_{\mathbb{F}})$—whose images $T v_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}})$ and $T v_2 = (0_{\mathbb{F}}, 1_{\mathbb{F}})$ are linearly independent in $\mathbb{F}^2$—supplies an explicit non-degenerate witness (even with $T$ non-injective) satisfying all hypotheses simultaneously.

---
### Boundary Case ($m = 0$)
When $m = 0$, the list $v_1, \dots, v_m$ is the empty list $()$. By definition, the empty list $()$ is linearly independent in $V$, so the conclusion holds immediately.

---
### General Case ($m \ge 1$)
Assume henceforth that $m \ge 1$. Suppose that scalars $a_1, \dots, a_m \in \mathbb{F}$ satisfy:
$$
\begin{gather}
a_1 v_1 + \cdots + a_m v_m = 0_V \tag{1}
\end{gather}
$$
Applying $T$ to both sides of step 1 and invoking [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero and linear combinations]] ($T(0_V) = 0_W$) yields:
$$
\begin{gather}
a_1 (T v_1) + \cdots + a_m (T v_m) = T(a_1 v_1 + \cdots + a_m v_m) = T(0_V) = 0_W \tag{2}
\end{gather}
$$
Because $T v_1, \dots, T v_m$ is linearly independent in $W$ by hypothesis, step 2 forces:
$$
\begin{gather}
a_1 = \cdots = a_m = 0_{\mathbb{F}} \tag{3}
\end{gather}
$$
Because step 1 implies step 3 for every choice of scalars $a_1, \dots, a_m \in \mathbb{F}$, the list $v_1, \dots, v_m$ is linearly independent in $V$.
$$\textbf{Q.E.D.}$$
