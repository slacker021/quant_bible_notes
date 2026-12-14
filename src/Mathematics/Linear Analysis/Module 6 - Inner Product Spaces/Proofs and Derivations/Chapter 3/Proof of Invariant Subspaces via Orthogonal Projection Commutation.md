---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be an inner product space over $\mathbb{F}$ (arbitrary in Part 1, finite-dimensional in Part 2) with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, [[Chapter 1 - Inner Products and Norms|inner product $\langle \cdot, \cdot \rangle$ and induced norm $\|\cdot\|$]], let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$, and let $U \subseteq V$ be a finite-dimensional subspace so that the [[Chapter 3 - Orthogonal Complements and Minimization Problems|orthogonal projection]] $P_U \in \mathcal{L}(V)$ is well-defined. Taking $V = \mathbb{F}^2$ with the [[Proof of Algebraic Properties of Fn|Euclidean]] [[Chapter 1 - Inner Products and Norms|inner product]], $T(x_1, x_2) := (2x_1, 3x_2)$, and $U := \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}))$—for which $U^\perp = \operatorname{span}((0_{\mathbb{F}}, 1_{\mathbb{F}}))$, both $U$ and $U^\perp$ are invariant under $T$, and $P_U T(x_1, x_2) = (2x_1, 0_{\mathbb{F}}) = T P_U(x_1, x_2) = P_U T P_U(x_1, x_2)$—supplies an explicit non-degenerate **Non-Vacuity Witness** satisfying both parts simultaneously.

---
### Part 1 (Invariance of $U$ and Idempotent Commutation $P_U T P_U = T P_U$)
Assume $V$ is an arbitrary inner product space over $\mathbb{F}$ and $U \subseteq V$ is a finite-dimensional subspace.

- **Boundary Case ($U = \{0_V\}$, Including $V = \{0_V\}$):** If $U = \{0_V\}$, then [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] gives $T(0_V) = 0_V \in U$, so $U$ is always [[Chapter 1 - Invariant Subspaces|invariant under $T$]]. Simultaneously, the [[Proof of Algebraic and Metric Properties of Orthogonal Projections|algebraic and metric properties of orthogonal projections]] give $\operatorname{range} P_U = U = \{0_V\}$, so $P_U = 0_{\mathcal{L}(V)}$ and hence $P_U T P_U = 0_{\mathcal{L}(V)} = T P_U$. Both sides of the equivalence hold.

Assume henceforth that $U \neq \{0_V\}$.

##### Forward Direction ($U$ Invariant Under $T \implies P_U T P_U = T P_U$)
Suppose $U$ is [[Chapter 1 - Invariant Subspaces|invariant under $T$]]. Let $v \in V$ be arbitrary. By the [[Proof of Algebraic and Metric Properties of Orthogonal Projections|range property of orthogonal projections]], $\operatorname{range} P_U = U$, so $P_U v \in U$. By $T$-invariance of $U$, it follows that $T(P_U v) \in U$. Applying the [[Proof of Algebraic and Metric Properties of Orthogonal Projections|properties of orthogonal projections]] again, $P_U u = u$ for every $u \in U$, so
$$
(P_U T P_U)(v) = P_U(T(P_U v)) = T(P_U v) = (T P_U)(v). \tag{1}
$$
Since $v \in V$ is arbitrary, $P_U T P_U = T P_U$.

##### Converse Direction ($P_U T P_U = T P_U \implies U$ Invariant Under $T$)
Suppose $P_U T P_U = T P_U$, and let $u \in U$ be arbitrary. By the [[Proof of Algebraic and Metric Properties of Orthogonal Projections|properties of orthogonal projections]], $P_U u = u$ and $\operatorname{range} P_U = U$. Therefore,
$$
Tu = T(P_U u) = (T P_U)(u) = (P_U T P_U)(u) = P_U(T(P_U u)) = P_U(Tu) \in \operatorname{range} P_U = U. \tag{2}
$$
Because $Tu \in U$ for every $u \in U$, $U$ is invariant under $T$.

---
### Part 2 (Joint Invariance of $U$ and $U^\perp$ and Commutation $P_U T = T P_U$)
Assume now that $V$ is finite-dimensional. Since [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|every subspace of a finite-dimensional vector space is finite-dimensional]], $U$ is finite-dimensional, so $P_U \in \mathcal{L}(V)$ is well-defined.

- **Boundary Case ($\dim V = 0$):** If $\dim V = 0$, then $V = \{0_V\}$ by [[Proof of Uniqueness of Basis Classification|basis classification]], forcing $U = U^\perp = \{0_V\}$, both of which are invariant under $T = 0_{\mathcal{L}(V)}$, while $P_U T = 0_{\mathcal{L}(V)} = T P_U$.

Assume henceforth that $\dim V \ge 1$.

##### Forward Direction ($U$ and $U^\perp$ Invariant Under $T \implies P_U T = T P_U$)
Suppose both $U$ and $U^\perp$ are invariant under $T$. By the [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement|direct-sum decomposition of a subspace and its orthogonal complement]], $V = U \oplus U^\perp$. Let $v \in V$ be arbitrary, and write $v = u + w$ with $u \in U$ and $w \in U^\perp$. Because $U$ and $U^\perp$ are $T$-invariant, $Tu \in U$ and $Tw \in U^\perp$. Using [[Chapter 1 - Vector Space of Linear Maps|linearity of $T$ and $P_U$]] and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of linear combinations]] together with the [[Proof of Algebraic and Metric Properties of Orthogonal Projections|action of $P_U$ on $U$ and $U^\perp$]] yields
$$
\begin{align}
(P_U T)(v) &= P_U(T(u + w)) = P_U(Tu + Tw) = P_U(Tu) + P_U(Tw) = Tu + 0_V = Tu, \tag{3} \\
(T P_U)(v) &= T(P_U(u + w)) = T(P_U u + P_U w) = T(u + 0_V) = Tu. \tag{4}
\end{align}
$$
Comparing equation 3 and equation 4 gives $(P_U T)(v) = (T P_U)(v)$ for every $v \in V$, establishing $P_U T = T P_U$.

##### Converse Direction ($P_U T = T P_U \implies U$ and $U^\perp$ Invariant Under $T$)
Suppose $P_U T = T P_U$.
1. Let $u \in U$ be arbitrary. By the [[Proof of Algebraic and Metric Properties of Orthogonal Projections|properties of orthogonal projections]], $P_U u = u$ and $\operatorname{range} P_U = U$. Applying $P_U T = T P_U$ gives
   $$
   Tu = T(P_U u) = (T P_U)(u) = (P_U T)(u) = P_U(Tu) \in \operatorname{range} P_U = U, \tag{5}
   $$
   so $U$ is invariant under $T$.
2. Let $w \in U^\perp$ be arbitrary. By the [[Proof of Algebraic and Metric Properties of Orthogonal Projections|null space property of orthogonal projections]], $\operatorname{null} P_U = U^\perp$, so $P_U w = 0_V$. Applying $P_U T = T P_U$ and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] yields
   $$
   P_U(Tw) = (P_U T)(w) = (T P_U)(w) = T(P_U w) = T(0_V) = 0_V, \tag{6}
   $$
   so $Tw \in \operatorname{null} P_U = U^\perp$, proving that $U^\perp$ is invariant under $T$.
$$\textbf{Q.E.D.}$$