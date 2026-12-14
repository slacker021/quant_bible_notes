---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]] with additive identity $0_{\mathbb{F}}$, let $V$ be a finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product space]] over $\mathbb{F}$ with additive identity $0_V \in V$, inner product $\langle \cdot, \cdot \rangle$, induced norm $\|\cdot\|$, and dimension $n := \dim V \ge 0$, and let $T_1, T_2 \in \mathcal{L}(V)$ be [[Chapter 1 - Vector Space of Linear Maps|linear operators]]. Taking $V = \mathbb{R}^2$ with the [[Proof of Algebraic Properties of Fn|Euclidean inner product]], $T_1(x_1, x_2) := (3 x_1, 0)$, and $T_2(x_1, x_2) := (0, 3 x_2)$—both of which have singular values $3, 0$ and satisfy $T_1 = S_1 T_2 S_2$ with the unitary operators $S_1(x_1, x_2) = S_2(x_1, x_2) := (x_2, x_1)$—supplies an explicit non-degenerate **Non-Vacuity Witness** satisfying both directions simultaneously.

---
### Boundary Case ($n = \dim V = 0$)
If $n = 0$, then $V = \{0_V\}$ and $T_1 = T_2 = 0_{\mathcal{L}(V)}$. Both operators have the empty list of singular values, and $T_1 = I_V T_2 I_V$ with the unitary operator $S_1 = S_2 := I_V$. Assume henceforth that $n \ge 1$.

---
### ($\implies$) Equal Singular Values Imply $T_1 = S_1 T_2 S_2$ for Unitary $S_1, S_2$
Suppose $T_1$ and $T_2$ have the same list of singular values $s_1 \ge \dots \ge s_n \ge 0$, and let $m \in \{0, 1, \dots, n\}$ be the number of positive singular values.

If $m = 0$, then all singular values of $T_1$ and $T_2$ are $0$. Because $T_1^* T_1$ and $T_2^* T_2$ are positive operators (hence self-adjoint) whose sole eigenvalue is $0$, the Spectral Theorem (for [[Proof of The Real Spectral Theorem|$\mathbb{F} = \mathbb{R}$]] and [[Proof of The Complex Spectral Theorem|$\mathbb{F} = \mathbb{C}$]]) implies $T_1^* T_1 = 0_{\mathcal{L}(V)}$ and $T_2^* T_2 = 0_{\mathcal{L}(V)}$. By [[Proof of Zero-Operator Equivalence for the Adjoint and Gram Products|the zero-operator equivalence for the adjoint and Gram products]], $T_1 = 0_{\mathcal{L}(V)} = T_2$, so $T_1 = I_V T_2 I_V$ with $S_1 = S_2 := I_V$ unitary.

Assume now that $m \ge 1$, so $s_1 \ge \dots \ge s_m > 0$. Applying the singular value decomposition to $T_1$ and $T_2$ yields orthonormal lists $(e_1, \dots, e_m)$, $(f_1, \dots, f_m)$ in $V$ for $T_1$ and orthonormal lists $(u_1, \dots, u_m)$, $(w_1, \dots, w_m)$ in $V$ for $T_2$ such that:
$$
\begin{gather}
T_1 v = \sum_{j=1}^m s_j \langle v, e_j \rangle f_j \quad \text{and} \quad T_2 v = \sum_{j=1}^m s_j \langle v, u_j \rangle w_j \qquad (\forall v \in V). \tag{1}
\end{gather}
$$
By [[Proof of Extension of an Orthonormal List to an Orthonormal Basis|the extension of an orthonormal list to an orthonormal basis]], extend each of these four orthonormal lists to orthonormal bases $(e_1, \dots, e_n)$, $(f_1, \dots, f_n)$, $(u_1, \dots, u_n)$, and $(w_1, \dots, w_n)$ of $V$. Define $S_1, S_2 \in \mathcal{L}(V)$ by specifying their action on the bases $(w_1, \dots, w_n)$ and $(e_1, \dots, e_n)$, respectively:
$$
S_1 w_k := f_k \quad \text{and} \quad S_2 e_k := u_k \qquad (\forall k \in \{1, \dots, n\}),
$$
extended by linearity to all of $V$. Because $S_1$ maps an orthonormal basis of $V$ to an orthonormal basis of $V$, and $S_2$ maps an orthonormal basis of $V$ to an orthonormal basis of $V$, [[Proof of Equivalent Characterizations of Unitary Operators|the equivalent characterizations of unitary operators]] imply that $S_1$ and $S_2$ are unitary operators on $V$.

For each $k \in \{1, \dots, m\}$, orthonormality and step 1 give $T_1 e_k = s_k f_k$ and $T_2 u_k = s_k w_k$, so:
$$
(S_1 T_2 S_2) e_k = S_1(T_2 u_k) = S_1(s_k w_k) = s_k S_1 w_k = s_k f_k = T_1 e_k.
$$
For each $k \in \{m + 1, \dots, n\}$, $\langle e_k, e_j \rangle = 0_{\mathbb{F}}$ and $\langle u_k, u_j \rangle = 0_{\mathbb{F}}$ for all $j \in \{1, \dots, m\}$, so step 1 gives $T_1 e_k = 0_V$ and $T_2 u_k = 0_V$, whence:
$$
(S_1 T_2 S_2) e_k = S_1(T_2 u_k) = S_1(0_V) = 0_V = T_1 e_k.
$$
Because $T_1$ and $S_1 T_2 S_2$ agree on every vector of the basis $(e_1, \dots, e_n)$ of $V$, it follows that $T_1 = S_1 T_2 S_2$.

---
### ($\Longleftarrow$) $T_1 = S_1 T_2 S_2$ with Unitary $S_1, S_2$ Implies Equal Singular Values
Suppose there exist unitary operators $S_1, S_2 \in \mathcal{L}(V)$ such that $T_1 = S_1 T_2 S_2$. By [[Proof of Equivalent Characterizations of Unitary Operators|the equivalent characterizations of unitary operators]], $S_1^* S_1 = I_V$, and $S_2$ is invertible with $S_2^* = S_2^{-1}$. Using [[Proof of Algebraic Properties of the Adjoint|the algebraic properties of the adjoint]]:
$$
\begin{gather}
T_1^* T_1 = (S_1 T_2 S_2)^* (S_1 T_2 S_2) = S_2^* T_2^* S_1^* S_1 T_2 S_2 = S_2^{-1} T_2^* I_V T_2 S_2 = S_2^{-1} (T_2^* T_2) S_2. \tag{2}
\end{gather}
$$
Let $\mu \in \mathbb{R}$ be any real number. For any $v \in V$, $v \in E(\mu, T_2^* T_2)$ holds if and only if $T_2^* T_2 v = \mu v$, which (multiplying on the left by $S_2^{-1}$ and substituting $v = S_2(S_2^{-1} v)$) holds if and only if
$$
(S_2^{-1} T_2^* T_2 S_2)(S_2^{-1} v) = \mu (S_2^{-1} v),
$$
which by step 2 is equivalent to $S_2^{-1} v \in E(\mu, T_1^* T_1)$. Because $S_2^{-1} \in \mathcal{L}(V)$ is a linear isomorphism of $V$ onto $V$, it restricts to a linear isomorphism from $E(\mu, T_2^* T_2)$ onto $E(\mu, T_1^* T_1)$. Consequently,
$$
\dim E(\mu, T_1^* T_1) = \dim E(\mu, T_2^* T_2) \qquad (\forall \mu \in \mathbb{R}).
$$
In particular, $T_1^* T_1$ and $T_2^* T_2$ have the exact same eigenvalues with the exact same eigenspace dimensions. Taking nonnegative square roots of these eigenvalues with their multiplicities therefore shows that $T_1$ and $T_2$ have the exact same list of singular values.
$$\textbf{Q.E.D.}$$