---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ be a finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product space]] over $\mathbb{F}$ with additive identity $0_V \in V$, inner product $\langle \cdot, \cdot \rangle$, and induced norm $\|\cdot\|$, and let $S \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]]. Taking $V = \mathbb{R}^2$ with the Euclidean inner product and $S(x_1, x_2) := (x_1, -x_2)$—which satisfies $S^* = S$ and $S^* S = S^2 = I_{\mathbb{R}^2}$, equals $2P - I_{\mathbb{R}^2}$ for the orthogonal projection $P(x_1, x_2) := (x_1, 0)$ onto $U := \operatorname{span}((1, 0))$, and acts as $Su = u$ on $U$ and $Sw = -w$ on $U^\perp = \operatorname{span}((0, 1))$—supplies an explicit **Non-Vacuity Witness** satisfying all three conditions (a)–(c) simultaneously.

---
### (a) $\implies$ (b): Self-Adjoint Unitary Implies $S = 2P - I_V$ for an Orthogonal Projection $P$
Suppose $S$ is a self-adjoint unitary operator. Then $S^* = S$, and by the [[Proof of Equivalent Characterizations of Unitary Operators|equivalent characterizations of unitary operators]], $S^* S = I_V$, whence:
$$
\begin{gather}
S^2 = I_V. \tag{1}
\end{gather}
$$
Define $P := \frac{1}{2}(I_V + S) \in \mathcal{L}(V)$ (well-defined because $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ has characteristic $0$), so that $S = 2P - I_V$. By the [[Proof of Linearity of the Adjoint Map|linearity of the adjoint map]] and [[Proof of Algebraic Properties of the Adjoint|algebraic properties of the adjoint]],
$$
P^* = \frac{1}{2}(I_V^* + S^*) = \frac{1}{2}(I_V + S) = P.
$$
Moreover, using step 1,
$$
P^2 = \frac{1}{4}(I_V + S)(I_V + S) = \frac{1}{4}(I_V + 2S + S^2) = \frac{1}{4}(2I_V + 2S) = \frac{1}{2}(I_V + S) = P.
$$
Because $P$ is self-adjoint ($P^* = P$) and idempotent ($P^2 = P$) on the finite-dimensional inner product space $V$, the [[Proof of Characterization of Orthogonal Projections via Self-Adjoint and Normal Idempotents|characterization of orthogonal projections via self-adjoint and normal idempotents]] implies that $P$ is an orthogonal projection on $V$.

---
### (b) $\implies$ (c): $S = 2P - I_V$ Implies Reflection Decomposition $V = U \oplus U^\perp$
Suppose there exists an orthogonal projection $P \in \mathcal{L}(V)$ onto a subspace $U \subseteq V$ ($P = P_U$) such that $S = 2P - I_V$. By the [[Proof of Algebraic and Metric Properties of Orthogonal Projections|algebraic and metric properties of orthogonal projections]], $Pu = u$ for every $u \in U$ and $Pw = 0_V$ for every $w \in U^\perp$. Therefore:
$$
\begin{align}
Su &= 2Pu - u = 2u - u = u \qquad \forall u \in U, \\[2mm]
Sw &= 2Pw - w = 0_V - w = -w \qquad \forall w \in U^\perp.
\end{align}
$$

---
### (c) $\implies$ (a): Reflection Decomposition Implies Self-Adjoint Unitary
Suppose there exists a subspace $U \subseteq V$ such that $Su = u$ for every $u \in U$ and $Sw = -w$ for every $w \in U^\perp$. Because $V$ is finite-dimensional, the [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement|direct-sum decomposition of a subspace and its orthogonal complement]] guarantees $V = U \oplus U^\perp$. Thus every $v \in V$ decomposes as $v = u + w$ with $u \in U$ and $w \in U^\perp$, whence $\langle u, w \rangle = 0$ and $Sv = Su + Sw = u - w$.

First, to verify that $S$ is an isometry, apply the [[Proof of the Pythagorean Theorem in Inner Product Spaces|Pythagorean theorem in inner product spaces]] to the orthogonal pairs $(u, w)$ and $(u, -w)$:
$$
\|Sv\|^2 = \|u - w\|^2 = \|u\|^2 + \|-w\|^2 = \|u\|^2 + \|w\|^2 = \|u + w\|^2 = \|v\|^2.
$$
Taking nonnegative square roots gives $\|Sv\| = \|v\|$ for every $v \in V$. Because $S$ is an isometry on a finite-dimensional space, $S$ is injective ($Sv = 0_V \implies \|v\| = \|Sv\| = 0 \implies v = 0_V$) and hence [[Proof of Injectivity, Surjectivity, and Rank-Nullity Duality of the Adjoint|invertible]], so $S$ is a unitary operator.

Second, to verify that $S$ is self-adjoint, let $v_1, v_2 \in V$ be arbitrary and decompose them as $v_1 = u_1 + w_1$ and $v_2 = u_2 + w_2$ with $u_1, u_2 \in U$ and $w_1, w_2 \in U^\perp$. Using $\langle u_j, w_k \rangle = 0$ and $\langle w_j, u_k \rangle = 0$ for all $j, k \in \{1, 2\}$, sesquilinearity of the inner product gives:
$$
\langle Sv_1, v_2 \rangle = \langle u_1 - w_1, u_2 + w_2 \rangle = \langle u_1, u_2 \rangle - \langle w_1, w_2 \rangle = \langle u_1 + w_1, u_2 - w_2 \rangle = \langle v_1, Sv_2 \rangle.
$$
By [[Chapter 1 - Self-Adjoint and Normal Operators|uniqueness of the adjoint]], $S^* = S$, so $S$ is a self-adjoint unitary operator.
$$\textbf{Q.E.D.}$$