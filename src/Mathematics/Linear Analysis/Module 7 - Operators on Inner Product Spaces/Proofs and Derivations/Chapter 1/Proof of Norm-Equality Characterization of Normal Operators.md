---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field, let $V$ be a nonzero finite-dimensional inner product space over $\mathbb{F}$ of dimension $n := \dim V \ge 1$ with inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$ and [[Chapter 1 - Inner Products and Norms|induced norm]] $\|v\| := \sqrt{\langle v, v \rangle}$, and let $T \in \mathcal{L}(V)$ be a linear operator with [[Chapter 1 - Self-Adjoint and Normal Operators|adjoint]] $T^* \in \mathcal{L}(V)$. Taking $V = \mathbb{R}^2$ with the Euclidean inner product and $T \in \mathcal{L}(\mathbb{R}^2)$ defined by $T(x_1, x_2) := (-x_2, x_1)$—for which $T^*(x_1, x_2) = (x_2, -x_1)$, $TT^* = I = T^*T$, and $\|T(x_1, x_2)\| = \sqrt{x_1^2 + x_2^2} = \|T^*(x_1, x_2)\|$ for all $(x_1, x_2) \in \mathbb{R}^2$—supplies an explicit **Non-Vacuity Witness** satisfying all hypotheses.

---
### Equivalence of Normality and Norm Equality ($T$ normal $\iff \|Tv\| = \|T^*v\|$ for all $v \in V$)
Define the operator $A := T^*T - TT^* \in \mathcal{L}(V)$. By [[Chapter 1 - Self-Adjoint and Normal Operators|additivity, the product rule, and the involution property]] $(T^*)^* = T$ of the adjoint,
$$
\begin{gather}
A^* = (T^*T)^* - (TT^*)^* = T^*(T^*)^* - (T^*)^*T^* = T^*T - TT^* = A, \tag{1}
\end{gather}
$$
so $A$ is self-adjoint. Because $V$ is a nonzero finite-dimensional inner product space over $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ and $A \in \mathcal{L}(V)$ is self-adjoint, the [[Proof of Real and Complex Quadratic-Form Vanishing for Self-Adjoint Operators|quadratic-form vanishing characterization for self-adjoint operators]] applies to $A$ and yields the equivalence chain:
$$
\begin{align}
T \text{ is normal} &\iff T^*T - TT^* = 0 \\
&\iff \langle (T^*T - TT^*)v, v \rangle = 0_{\mathbb{F}} \quad \forall v \in V \\
&\iff \langle T^*Tv, v \rangle = \langle TT^*v, v \rangle \quad \forall v \in V \\
&\iff \langle Tv, Tv \rangle = \langle T^*v, T^*v \rangle \quad \forall v \in V \\
&\iff \|Tv\|^2 = \|T^*v\|^2 \quad \forall v \in V \\
&\iff \|Tv\| = \|T^*v\| \quad \forall v \in V,
\end{align}
$$
where the final equivalence holds because norms are non-negative real numbers.

---
### Collapse of Norm Inequality to Norm Equality in Finite Dimensions
It remains to establish that $\|Tv\| = \|T^*v\|$ for all $v \in V$ if and only if $\|T^*v\| \le \|Tv\|$ for all $v \in V$.

1. **Forward Implication ($\|Tv\| = \|T^*v\| \implies \|T^*v\| \le \|Tv\|$):** Equality $\|T^*v\| = \|Tv\|$ directly implies $\|T^*v\| \le \|Tv\|$ for every $v \in V$.
2. **Converse Implication ($\|T^*v\| \le \|Tv\|$ for all $v \in V \implies \|Tv\| = \|T^*v\|$ for all $v \in V$):** Assume $\|T^*v\| \le \|Tv\|$ for every $v \in V$. Then for the self-adjoint operator $A = T^*T - TT^*$ from step 1, every $v \in V$ satisfies:
$$
\begin{gather}
\langle Av, v \rangle = \langle T^*Tv, v \rangle - \langle TT^*v, v \rangle = \|Tv\|^2 - \|T^*v\|^2 \ge 0. \tag{2}
\end{gather}
   Because $V$ is finite-dimensional, the [[Proof of Existence of an Orthonormal Basis in Finite-Dimensional Spaces|existence of an orthonormal basis in finite-dimensional spaces]] guarantees an orthonormal basis $e_1, \dots, e_n$ of $V$. Expanding each $Te_k$ and each $T^*e_j$ in this orthonormal basis and applying [[Chapter 2 - Orthonormal Bases|Parseval's identity]] gives:
$$
\begin{gather}
\sum_{k=1}^n \|Te_k\|^2 = \sum_{k=1}^n \sum_{j=1}^n |\langle Te_k, e_j \rangle|^2 = \sum_{j=1}^n \sum_{k=1}^n |\langle e_k, T^*e_j \rangle|^2 = \sum_{j=1}^n \sum_{k=1}^n |\langle T^*e_j, e_k \rangle|^2 = \sum_{j=1}^n \|T^*e_j\|^2. \tag{3}
\end{gather}
   Rearranging step 3 yields $\sum_{k=1}^n \langle Ae_k, e_k \rangle = \sum_{k=1}^n (\|Te_k\|^2 - \|T^*e_k\|^2) = 0$. Because $\langle Ae_k, e_k \rangle \ge 0$ for every $k \in \{1, \dots, n\}$ by step 2, every summand must vanish:
$$
\begin{gather}
\langle Ae_k, e_k \rangle = 0 \qquad \forall k \in \{1, \dots, n\}. \tag{4}
\end{gather}
   Now fix an arbitrary $k \in \{1, \dots, n\}$ and an arbitrary $w \in V$. For any $t \in \mathbb{R}$, set $c := t\langle Ae_k, w \rangle \in \mathbb{F}$ and evaluate $\langle A(e_k + cw), e_k + cw \rangle \ge 0$ (from step 2). Using $\langle Ae_k, e_k \rangle = 0$ (step 4) and self-adjointness of $A$ ($\langle Aw, e_k \rangle = \langle w, Ae_k \rangle = \overline{\langle Ae_k, w \rangle}$), expansion gives:
$$
\begin{align}
0 &\le \langle A(e_k + cw), e_k + cw \rangle \\
&= \langle Ae_k, e_k \rangle + c\langle Aw, e_k \rangle + \bar{c}\langle Ae_k, w \rangle + |c|^2 \langle Aw, w \rangle \\
&= 2t|\langle Ae_k, w \rangle|^2 + t^2|\langle Ae_k, w \rangle|^2 \langle Aw, w \rangle \qquad \forall t \in \mathbb{R}. \tag{5}
\end{align}
   If $\langle Ae_k, w \rangle \neq 0$, dividing step 5 by $|\langle Ae_k, w \rangle|^2 > 0$ yields $2t + t^2\langle Aw, w \rangle \ge 0$ for all $t \in \mathbb{R}$. Choosing $t = -1$ when $\langle Aw, w \rangle = 0$ gives $-2 \ge 0$, and choosing $t = -\frac{1}{\langle Aw, w \rangle}$ when $\langle Aw, w \rangle > 0$ (noting $\langle Aw, w \rangle \ge 0$ by step 2) gives $-\frac{1}{\langle Aw, w \rangle} \ge 0$; both are contradictions. Hence $\langle Ae_k, w \rangle = 0$ for every $w \in V$. Taking $w := Ae_k$ gives $\|Ae_k\|^2 = 0$, so $Ae_k = 0_V$ for every $k \in \{1, \dots, n\}$. Because $e_1, \dots, e_n$ spans $V$ and $A$ is linear, $A = T^*T - TT^* = 0$, so $T$ is normal. By the first equivalence, $\|Tv\| = \|T^*v\|$ for every $v \in V$.
$$\textbf{Q.E.D.}$$