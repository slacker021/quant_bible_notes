---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field, let $V$ be a nonzero finite-dimensional inner product space over $\mathbb{F}$ with [[Chapter 1 - Inner Products and Norms|inner product]] $\langle \cdot, \cdot \rangle$, let $(e_1, \dots, e_n)$ be an orthonormal basis of $V$ ($n := \dim V \ge 1$), and let $T \in \mathcal{L}(V)$. Taking $V = \mathbb{F}^2$ with the Euclidean inner product, $(e_1, e_2)$ the standard basis, and $T(x_1, x_2) := (2x_1 + x_2, x_1 + x_2)$ gives a positive operator (self-adjoint with $\langle T(x_1, x_2), (x_1, x_2) \rangle = |x_1 + x_2|^2 + |x_1|^2 \ge 0$) together with vectors $v_1 := (1, 1)$ and $v_2 := (1, 0)$ satisfying $\langle T e_k, e_j \rangle = \langle v_k, v_j \rangle$ for all $j, k \in \{1, 2\}$, providing an explicit **Non-Vacuity Witness** satisfying all hypotheses simultaneously.

---
### Forward Direction ($T$ Positive $\implies$ Existence of Gram Vectors $v_1, \dots, v_n$)
Suppose $T$ is a positive operator on $V$. By the [[Chapter 3 - Positive Operators|Characterization of Positive Operators]], there exists an operator $R \in \mathcal{L}(V)$ such that $T = R^* R$. Define $v_k := R e_k \in V$ for each $k \in \{1, \dots, n\}$. Then for all $j, k \in \{1, \dots, n\}$, the [[Chapter 1 - Self-Adjoint and Normal Operators|definition of the adjoint]] $R^*$ yields:
$$
\langle T e_k, e_j \rangle = \langle R^* R e_k, e_j \rangle = \langle R e_k, R e_j \rangle = \langle v_k, v_j \rangle.
$$

---
### Reverse Direction (Existence of Gram Vectors $v_1, \dots, v_n \implies T$ Positive)
Suppose there exist $v_1, \dots, v_n \in V$ such that:
$$
\begin{gather}
\langle T e_k, e_j \rangle = \langle v_k, v_j \rangle \qquad \forall j, k \in \{1, \dots, n\}. \tag{1}
\end{gather}
$$
Because $(e_1, \dots, e_n)$ is a basis of $V$, the Linear Map Lemma guarantees the existence of a unique operator $R \in \mathcal{L}(V)$ satisfying $R e_k = v_k$ for every $k \in \{1, \dots, n\}$. Combining this definition with step 1 and the definition of the adjoint $R^*$ gives:
$$
\begin{gather}
\langle T e_k, e_j \rangle = \langle v_k, v_j \rangle = \langle R e_k, R e_j \rangle = \langle R^* R e_k, e_j \rangle \qquad \forall j, k \in \{1, \dots, n\}. \tag{2}
\end{gather}
$$
Let $u, w \in V$ be arbitrary, and expand $u = \sum_{k=1}^n a_k e_k$ and $w = \sum_{j=1}^n b_j e_j$ with scalars $a_k, b_j \in \mathbb{F}$. By linearity of $T$ and $R^* R$, linearity of the inner product in the first slot, conjugate-linearity in the second slot, and step 2:
$$
\langle T u, w \rangle = \sum_{k=1}^n \sum_{j=1}^n a_k \overline{b_j} \langle T e_k, e_j \rangle = \sum_{k=1}^n \sum_{j=1}^n a_k \overline{b_j} \langle R^* R e_k, e_j \rangle = \langle R^* R u, w \rangle.
$$
Thus $\langle (T - R^* R) u, w \rangle = 0$ for all $u, w \in V$. By the [[Proof of Zero-Operator Equivalence for the Adjoint and Gram Products|zero-operator equivalence for the adjoint and Gram products]], $T - R^* R = 0$, so $T = R^* R$.

By the [[Proof of Algebraic Properties of the Adjoint|algebraic properties of the adjoint]], $T^* = (R^* R)^* = R^* (R^*)^* = R^* R = T$, so $T$ is self-adjoint. Furthermore, for every $v \in V$:
$$
\langle T v, v \rangle = \langle R^* R v, v \rangle = \langle R v, R v \rangle = \|R v\|^2 \ge 0.
$$
Therefore, $T$ is a positive operator on $V$.
$$\textbf{Q.E.D.}$$
