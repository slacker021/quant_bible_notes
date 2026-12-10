---
dg-publish: true
---
Let $V$ be an arbitrary (not necessarily finite-dimensional) real vector space over $\mathbb{R}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|real-linear operator]]. By the [[Proof of Complex Vector Space Structure of Complexification|complex vector space structure of complexification]], the complexification $V_{\mathbb{C}} := V \times V$ (with elements written $u + iv$ for $u, v \in V$) is a complex vector space over $\mathbb{C}$ with additive identity $0_{V_{\mathbb{C}}} = 0_V + i0_V$, and $u_1 + iv_1 = u_2 + iv_2$ if and only if $u_1 = u_2$ and $v_1 = v_2$; moreover, by [[Chapter 2 - Null Spaces and Ranges|the properties of null spaces and ranges]] and [[Proof of Preservation of Linearity Injectivity and Surjectivity under Complexification|preservation of linearity under complexification]], $T_{\mathbb{C}} \in \mathcal{L}(V_{\mathbb{C}})$ is defined by $T_{\mathbb{C}}(u + iv) := Tu + iTv$ for all $u, v \in V$. Taking $V = \mathbb{R}^3$ [[Proof of Algebraic Properties of Fn|over $\mathbb{R}$]] with $T(x_1, x_2, x_3) := (2x_1, -x_3, x_2)$—where $2 \in \mathbb{R}$ is an eigenvalue of both $T$ and $T_{\mathbb{C}}$, while $\pm i \in \mathbb{C}$ are conjugate eigenvalues of $T_{\mathbb{C}}$ with conjugate eigenvectors $(0, 1, \mp i) = (0, 1, 0) \mp i(0, 0, 1)$—supplies an explicit non-degenerate witness satisfying the hypotheses of both parts simultaneously.

---
### Part 1 (Correspondence of Real Eigenvalues $\lambda \in \mathbb{R}$)
Let $\lambda \in \mathbb{R}$ be arbitrary.

1. **Forward Direction ($\lambda \in \sigma(T) \implies \lambda \in \sigma(T_{\mathbb{C}})$):** Assume $\lambda$ is an eigenvalue of $T$, so there exists $u \in V \setminus \{0_V\}$ such that $Tu = \lambda u$. Consider the vector $z := u + i0_V \in V_{\mathbb{C}}$. Because $u \neq 0_V$, ordered pair equality in $V_{\mathbb{C}}$ guarantees $z \neq 0_V + i0_V = 0_{V_{\mathbb{C}}}$. Using [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] ($T(0_V) = 0_V$), the definition of $T_{\mathbb{C}}$, and scalar multiplication in $V_{\mathbb{C}}$ ($\lambda + 0i$ acting on $u + i0_V$):
$$
\begin{gather}
T_{\mathbb{C}}(u + i0_V) = Tu + iT(0_V) = \lambda u + i0_V = \lambda(u + i0_V). \tag{1}
\end{gather}
   Step 1 shows that $z = u + i0_V$ is an eigenvector of $T_{\mathbb{C}}$ corresponding to $\lambda$, so $\lambda \in \sigma(T_{\mathbb{C}})$.
2. **Converse Direction ($\lambda \in \sigma(T_{\mathbb{C}}) \implies \lambda \in \sigma(T)$):** Assume $\lambda \in \mathbb{R}$ is an eigenvalue of $T_{\mathbb{C}}$, so there exists $u + iv \in V_{\mathbb{C}} \setminus \{0_{V_{\mathbb{C}}}\}$ ($u, v \in V$) such that $T_{\mathbb{C}}(u + iv) = \lambda(u + iv)$. Expanding both sides via the definition of $T_{\mathbb{C}}$ and complex scalar multiplication in $V_{\mathbb{C}}$ (with $\lambda = \lambda + 0i$) gives:
$$
\begin{gather}
Tu + iTv = \lambda u + i(\lambda v). \tag{2}
\end{gather}
   By ordered pair equality in $V_{\mathbb{C}}$, step 2 holds if and only if $Tu = \lambda u$ and $Tv = \lambda v$. Because $u + iv \neq 0_V + i0_V$, at least one of $u \neq 0_V$ or $v \neq 0_V$ holds. Selecting whichever of $u$ or $v$ is nonzero produces a vector $w \in V \setminus \{0_V\}$ satisfying $Tw = \lambda w$, proving $\lambda \in \sigma(T)$.

---
### Part 2 (Conjugate Symmetry of Complex Eigenvalues and Eigenvectors)
Let $\lambda = a + bi \in \mathbb{C}$ ($a, b \in \mathbb{R}$) and $u + iv \in V_{\mathbb{C}}$ ($u, v \in V$) be arbitrary, so its [[Chapter 5 - Complex Numbers and Elementary Functions|complex conjugate]] is $\overline{\lambda} = a - bi$.

First, observe the nonzero equivalence: by ordered pair equality in $V_{\mathbb{C}}$ and [[Proof of Uniqueness of Additive Identity and Inverses|$-0_V = 0_V$]],
$$
\begin{gather}
u + iv \neq 0_V + i0_V \iff (u \neq 0_V \text{ or } v \neq 0_V) \iff (u \neq 0_V \text{ or } -v \neq 0_V) \iff u - iv \neq 0_V + i0_V. \tag{3}
\end{gather}
$$
Next, compute $T_{\mathbb{C}}(u + iv)$ and $\lambda(u + iv)$ using the definition of $T_{\mathbb{C}}$ and complex scalar multiplication in $V_{\mathbb{C}}$:
$$
\begin{gather}
T_{\mathbb{C}}(u + iv) = Tu + iTv, \qquad \lambda(u + iv) = (au - bv) + i(av + bu). \tag{4}
\end{gather}
By ordered pair equality in $V_{\mathbb{C}}$, step 4 gives:
$$
\begin{gather}
T_{\mathbb{C}}(u + iv) = \lambda(u + iv) \iff \big(Tu = au - bv \text{ and } Tv = av + bu\big). \tag{5}
\end{gather}
Similarly, writing $u - iv = u + i(-v)$ and using [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of additive inverses by linear maps]] ($T(-v) = -Tv$) alongside [[Proof of Elementary Arithmetic Properties of Vector Spaces|double negation in vector spaces]] ($-(-v) = v$):
$$
\begin{align}
T_{\mathbb{C}}(u - iv) &= Tu + iT(-v) = Tu + i(-Tv), \nonumber \\[2mm]
\overline{\lambda}(u - iv) &= (a - bi)\big(u + i(-v)\big) = \big(au - (-b)(-v)\big) + i\big(a(-v) + (-b)u\big) = (au - bv) + i\big(-(av + bu)\big). \tag{6}
\end{align}
$$
By ordered pair equality in $V_{\mathbb{C}}$ and [[Proof of Uniqueness of Additive Identity and Inverses|uniqueness of additive inverses]] in $V$, $-Tv = -(av + bu)$ holds if and only if $Tv = av + bu$. Hence step 6 yields:
$$
\begin{gather}
T_{\mathbb{C}}(u - iv) = \overline{\lambda}(u - iv) \iff \big(Tu = au - bv \text{ and } Tv = av + bu\big). \tag{7}
\end{gather}
Combining step 3, step 5, and step 7 shows that $u + iv$ is an eigenvector of $T_{\mathbb{C}}$ corresponding to $\lambda$ if and only if $u - iv$ is an eigenvector of $T_{\mathbb{C}}$ corresponding to $\overline{\lambda}$. Consequently, $\lambda \in \sigma(T_{\mathbb{C}})$ if and only if $\overline{\lambda} \in \sigma(T_{\mathbb{C}})$.
$$\textbf{Q.E.D.}$$