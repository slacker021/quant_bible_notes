---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ and $W$ be finite-dimensional inner product spaces over $\mathbb{F}$ with additive identities $0_V \in V$ and $0_W \in W$ ([[Chapter 1 - Inner Products and Norms]]), let $T \in \mathcal{L}(V, W)$ be a linear map with adjoint $T^* \in \mathcal{L}(W, V)$ ([[Proof of Linearity of the Adjoint Map]]), and let $s \in \mathbb{R}$ satisfy $s > 0$. Taking $V = W = \mathbb{R}^2$ with the Euclidean inner product, $T(x_1, x_2) := (3x_1, 0)$, and $s = 3 > 0$ yields $T^*(y_1, y_2) = (3y_1, 0)$ and $(T^*T)(x_1, x_2) = (9x_1, 0)$, so $s = 3 = \sqrt{9}$ is a singular value of $T$, and the nonzero vectors $v = (1, 0) \in \mathbb{R}^2$ and $w = (1, 0) \in \mathbb{R}^2$ satisfy $Tv = (3, 0) = 3w$ and $T^*w = (3, 0) = 3v$, providing an explicit **Non-Vacuity Witness**.

---
### Boundary Case ($\dim V = 0$ or $\dim W = 0$)
If $\dim V = 0$, then $V = \{0_V\}$ contains no nonzero vectors and $T^*T = 0_{\mathcal{L}(\{0_V\})}$ has no eigenvalues, so $s > 0$ is not a singular value of $T$. If $\dim W = 0$ and $\dim V \ge 1$, then $W = \{0_W\}$ contains no nonzero vectors and $T = 0_{\mathcal{L}(V, W)}$ yields $T^*T = 0_{\mathcal{L}(V)}$, whose sole eigenvalue is $0$; since $s > 0$, $s$ is not a singular value of $T$. In either subcase, both sides of the biconditional are false, so the equivalence holds. Assume henceforth that $\dim V \ge 1$ and $\dim W \ge 1$.

---
### ($\implies$) Singular Value Implies Existence of a Schmidt Pair
Suppose $s > 0$ is a singular value of $T$. By definition ([[Chapter 5 - Singular Value Decomposition]]), $s^2 > 0$ is an eigenvalue of $T^*T \in \mathcal{L}(V)$. Therefore, there exists a nonzero vector $v \in V$ such that
$$
\begin{gather}
(T^*T)v = s^2 v. \tag{1}
\end{gather}
$$
Because $s > 0$, the vector $w \in W$ defined by
$$
\begin{gather}
w := s^{-1} Tv \tag{2}
\end{gather}
$$
is well-defined and immediately satisfies $Tv = sw$. Applying $T^*$ to step 2, using linearity of $T^*$, and substituting step 1 gives
$$
\begin{gather}
T^*w = T^*(s^{-1} Tv) = s^{-1}(T^*T)v = s^{-1}(s^2 v) = sv. \tag{3}
\end{gather}
$$
To verify that $w \neq 0_W$, suppose for contradiction that $w = 0_W$. By step 3 and linearity of $T^*$, $sv = T^*w = T^*(0_W) = 0_V$. Since $s \neq 0$, multiplying by $s^{-1}$ yields $v = 0_V$, contradicting $v \neq 0_V$. Thus $v \in V$ and $w \in W$ are nonzero vectors satisfying $Tv = sw$ and $T^*w = sv$.

---
### ($\Longleftarrow$) Existence of a Schmidt Pair Implies Singular Value
Suppose there exist nonzero vectors $v \in V$ and $w \in W$ such that $Tv = sw$ and $T^*w = sv$. Applying $T^*$ to the first equation and using linearity of $T^*$ together with the second equation yields
$$
(T^*T)v = T^*(Tv) = T^*(sw) = s(T^*w) = s(sv) = s^2 v.
$$
Because $v \neq 0_V$, $s^2$ is an eigenvalue of $T^*T$. Since $s > 0$, the nonnegative square root of $s^2$ is $\sqrt{s^2} = s$, and therefore $s$ is a singular value of $T$ ([[Chapter 5 - Singular Value Decomposition]]).
$$\textbf{Q.E.D.}$$