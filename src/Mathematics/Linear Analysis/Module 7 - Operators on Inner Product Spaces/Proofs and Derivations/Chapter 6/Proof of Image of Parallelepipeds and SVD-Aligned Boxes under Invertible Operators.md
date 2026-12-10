---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ be a finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product space]] over $\mathbb{F}$ with $n := \dim V \ge 0$ and additive identity $0_V \in V$, and let $T \in \mathcal{L}(V)$ be an invertible operator. For any basis $(v_1, \dots, v_n)$ of $V$ and any $u \in V$, recall the open parallelepiped
$$
\Pi(v_1, \dots, v_n) := \left\{\sum_{k=1}^n a_k v_k : a_1, \dots, a_n \in (0, 1)\right\}
$$
and its translate $u + \Pi(v_1, \dots, v_n) := \{u + w : w \in \Pi(v_1, \dots, v_n)\}$, which is a box when $v_k = r_k e_k$ for positive scalars $r_1, \dots, r_n > 0$ and an orthonormal basis $(e_1, \dots, e_n)$ of $V$. Taking $V = \mathbb{R}^2$ with the Euclidean inner product, $T(x_1, x_2) := (2x_1, 3x_2)$, $u = (1, 1)$, and the standard basis $(e_1, e_2)$ maps the unit box $(1, 1) + \Pi(e_1, e_2) = (1, 2) \times (1, 2)$ onto the box $(2, 3) + \Pi(2e_1, 3e_2) = (2, 4) \times (3, 6)$, providing an explicit **Non-Vacuity Witness**.

---
### Boundary Case ($n = 0$)
If $n = \dim V = 0$, then $V = \{0_V\}$, so by [[Proof of Uniqueness of Basis Classification|the uniqueness of basis classification]], the empty tuple $()$ is the unique basis of $V$, and $\Pi() = \{0_V\}$. For the unique element $u = 0_V \in V$, $T(0_V + \Pi()) = \{T0_V\} = T0_V + \Pi()$. Assume henceforth that $n \ge 1$.

---
### Image of an Arbitrary Parallelepiped
Let $(v_1, \dots, v_n)$ be a basis of $V$ and let $u \in V$. Because $T \in \mathcal{L}(V)$ is invertible, $T$ is a linear isomorphism, so $(Tv_1, \dots, Tv_n)$ is a basis of $V$: if $\sum_{k=1}^n c_k (Tv_k) = 0_V$ for scalars $c_1, \dots, c_n \in \mathbb{F}$, then $T\bigl(\sum_{k=1}^n c_k v_k\bigr) = 0_V$, whence injectivity of $T$ gives $\sum_{k=1}^n c_k v_k = 0_V$ and linear independence of $(v_1, \dots, v_n)$ forces $c_1 = \dots = c_n = 0$; since $(Tv_1, \dots, Tv_n)$ has length $n = \dim V$, it is a basis of $V$. Thus $Tu + \Pi(Tv_1, \dots, Tv_n)$ is a well-defined parallelepiped in $V$.

By linearity of $T$, every choice of $a_1, \dots, a_n \in (0, 1)$ satisfies
$$
\begin{gather}
T\left(u + \sum_{k=1}^n a_k v_k\right) = Tu + \sum_{k=1}^n a_k (Tv_k). \tag{1}
\end{gather}
$$
If $w \in T(u + \Pi(v_1, \dots, v_n))$, then $w = T\bigl(u + \sum_{k=1}^n a_k v_k\bigr)$ for some $a_1, \dots, a_n \in (0, 1)$, and step 1 shows that $w = Tu + \sum_{k=1}^n a_k (Tv_k) \in Tu + \Pi(Tv_1, \dots, Tv_n)$. Conversely, if $y \in Tu + \Pi(Tv_1, \dots, Tv_n)$, then $y = Tu + \sum_{k=1}^n a_k (Tv_k)$ for some $a_1, \dots, a_n \in (0, 1)$, and step 1 shows that $y = T\bigl(u + \sum_{k=1}^n a_k v_k\bigr) \in T(u + \Pi(v_1, \dots, v_n))$. Therefore,
$$
\begin{gather}
T(u + \Pi(v_1, \dots, v_n)) = Tu + \Pi(Tv_1, \dots, Tv_n). \tag{2}
\end{gather}
$$

---
### Image of SVD-Aligned Boxes
Because $T \in \mathcal{L}(V)$ is invertible on the $n$-dimensional space $V$, [[Proof of Rank, Injectivity, and Surjectivity via Positive Singular Values|the characterization of invertibility via positive singular values]] implies that all $n$ singular values $s_1 \ge \dots \ge s_n$ of $T$ are strictly positive. By [[Proof of Singular Value Decomposition for Linear Maps|the singular value decomposition]], there exist orthonormal bases $(e_1, \dots, e_n)$ and $(f_1, \dots, f_n)$ of $V$ such that
$$
\begin{gather}
Tv = \sum_{k=1}^n s_k \langle v, e_k \rangle_V f_k \qquad \forall v \in V. \tag{3}
\end{gather}
$$
Let $r_1, \dots, r_n > 0$ and $u \in V$. Because $(e_1, \dots, e_n)$ is an orthonormal basis of $V$ and each $r_k \neq 0$, the list $(r_1 e_1, \dots, r_n e_n)$ is a basis of $V$, so $u + \Pi(r_1 e_1, \dots, r_n e_n)$ is a box in $V$. Evaluating step 3 at $r_k e_k$ and using orthonormality of $(e_1, \dots, e_n)$ gives
$$
T(r_k e_k) = r_k T e_k = r_k s_k f_k \qquad \forall k \in \{1, \dots, n\}.
$$
Applying step 2 to the basis $(v_1, \dots, v_n) = (r_1 e_1, \dots, r_n e_n)$ therefore yields
$$
T(u + \Pi(r_1 e_1, \dots, r_n e_n)) = Tu + \Pi(T(r_1 e_1), \dots, T(r_n e_n)) = Tu + \Pi(r_1 s_1 f_1, \dots, r_n s_n f_n).
$$
Because $(f_1, \dots, f_n)$ is an orthonormal basis of $V$ and $r_k s_k > 0$ for every $k \in \{1, \dots, n\}$, the image $Tu + \Pi(r_1 s_1 f_1, \dots, r_n s_n f_n)$ is a box in $V$.
$$\textbf{Q.E.D.}$$
