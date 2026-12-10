---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field, let $V$ be a nonzero finite-dimensional inner product space over $\mathbb{F}$ with [[Chapter 1 - Inner Products and Norms|inner product]] $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$, and let $P \in \mathcal{L}(V)$ be an idempotent operator, so $P^2 = P$. For any subspace $U \subseteq V$, the [[Chapter 3 - Orthogonal Complements and Minimization Problems|orthogonal projection]] $P_U \in \mathcal{L}(V)$ onto $U$ is defined via the [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement|orthogonal direct-sum decomposition]] $V = U \oplus U^\perp$ by [[Proof of Algebraic and Metric Properties of Orthogonal Projections|$P_U(u + w) := u$]] for all $u \in U$ and $w \in U^\perp$. Taking $V = \mathbb{R}^2$ with the Euclidean inner product and $P \in \mathcal{L}(\mathbb{R}^2)$ defined by $P(x_1, x_2) := (x_1, 0)$—which satisfies $P^2 = P$, $P^* = P$, $PP^* = P^*P$, and $P = P_U$ for $U = \operatorname{span}((1, 0))$—supplies an explicit **Non-Vacuity Witness** satisfying all hypotheses.

---
### Self-Adjointness Implies Normality
Suppose $P$ is [[Chapter 1 - Self-Adjoint and Normal Operators|self-adjoint]], so $P^* = P$. Then $PP^* = P^2 = P^*P$, so $P$ commutes with $P^*$ and is therefore normal.

---
### Normality Implies Orthogonal Projection onto a Subspace
Suppose $P$ is normal ($PP^* = P^*P$), and define $U := \operatorname{range} P$, which is a subspace of $V$. Because $P$ is normal on the nonzero finite-dimensional inner product space $V$, the [[Proof of Null Space, Range, Shift, and Eigenvector Properties of Normal Operators|null space and range properties of normal operators]] (parts (c) and (a)) together with the [[Chapter 1 - Self-Adjoint and Normal Operators|orthogonal complement relation]] $\operatorname{null} P^* = (\operatorname{range} P)^\perp$ yield:
$$
\begin{gather}
V = \operatorname{null} P \oplus \operatorname{range} P = \operatorname{null} P \oplus U, \qquad \operatorname{null} P = \operatorname{null} P^* = (\operatorname{range} P)^\perp = U^\perp. \tag{1}
\end{gather}
$$
Let $v \in V$ be arbitrary. Because $U$ is a finite-dimensional subspace of $V$, the [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement|direct-sum decomposition]] provides a unique decomposition $v = u + w$ with $u \in U$ and $w \in U^\perp$, and by definition $P_U v = u$.
- Since $u \in U = \operatorname{range} P$, there exists $x \in V$ such that $u = Px$; using $P^2 = P$ gives $Pu = P(Px) = P^2x = Px = u$.
- Since $w \in U^\perp = \operatorname{null} P$ by step 1, $Pw = 0_V$.

By linearity of $P$,
$$
Pv = P(u + w) = Pu + Pw = u + 0_V = u = P_U v.
$$
Because $v \in V$ was arbitrary, $P = P_U$.

---
### Orthogonal Projection Implies Self-Adjointness
Suppose there exists a subspace $U \subseteq V$ such that $P = P_U$. Let $v_1, v_2 \in V$ be arbitrary. Because $U$ is a finite-dimensional subspace of $V$, the [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement|direct-sum decomposition]] yields decompositions $v_1 = u_1 + w_1$ and $v_2 = u_2 + w_2$ with $u_1, u_2 \in U$ and $w_1, w_2 \in U^\perp$. By definition of $P_U$, $P_U v_1 = u_1$ and $P_U v_2 = u_2$. Moreover, because $u_1, u_2 \in U$ and $w_1, w_2 \in U^\perp$, orthogonality gives $\langle u_1, w_2 \rangle = 0_{\mathbb{F}}$ and $\langle w_1, u_2 \rangle = 0_{\mathbb{F}}$. Expanding both inner products yields:
$$
\begin{gather}
\langle P_U v_1, v_2 \rangle = \langle u_1, u_2 + w_2 \rangle = \langle u_1, u_2 \rangle + \langle u_1, w_2 \rangle = \langle u_1, u_2 \rangle, \tag{2}
\end{gather}
$$
and
$$
\begin{gather}
\langle v_1, P_U v_2 \rangle = \langle u_1 + w_1, u_2 \rangle = \langle u_1, u_2 \rangle + \langle w_1, u_2 \rangle = \langle u_1, u_2 \rangle. \tag{3}
\end{gather}
$$
Comparing step 2 and step 3 gives $\langle P v_1, v_2 \rangle = \langle v_1, P v_2 \rangle$ for all $v_1, v_2 \in V$. By [[Chapter 1 - Self-Adjoint and Normal Operators|uniqueness of the adjoint]], $P^* v_2 = P v_2$ for all $v_2 \in V$, so $P^* = P$, meaning $P$ is self-adjoint.
$$\textbf{Q.E.D.}$$