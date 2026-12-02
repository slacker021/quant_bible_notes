---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be an inner product space over $\mathbb{F}$ (arbitrary in Part 1, finite-dimensional in Part 2) with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), inner product $\langle \cdot, \cdot \rangle$, and induced norm $\|\cdot\|$ ([[Chapter 1 - Inner Products and Norms]]), let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), and let $U \subseteq V$ be a finite-dimensional subspace so that the orthogonal projection $P_U \in \mathcal{L}(V)$ is well-defined ([[Chapter 3 - Orthogonal Complements and Minimization Problems]]). Taking $V = \mathbb{F}^2$ with the Euclidean inner product ([[Proof of Algebraic Properties of Fn]], [[Chapter 1 - Inner Products and Norms]]), $T(x_1, x_2) := (2x_1, 3x_2)$, and $U := \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}))$—for which $U^\perp = \operatorname{span}((0_{\mathbb{F}}, 1_{\mathbb{F}}))$, both $U$ and $U^\perp$ are invariant under $T$, and $P_U T(x_1, x_2) = (2x_1, 0_{\mathbb{F}}) = T P_U(x_1, x_2) = P_U T P_U(x_1, x_2)$—supplies an explicit non-degenerate **Non-Vacuity Witness** satisfying both parts simultaneously.

---
### Part 1 (Invariance of $U$ and Idempotent Commutation $P_U T P_U = T P_U$)
Assume $V$ is an arbitrary inner product space over $\mathbb{F}$ and $U \subseteq V$ is a finite-dimensional subspace.

- **Boundary Case ($U = \{0_V\}$, Including $V = \{0_V\}$):** If $U = \{0_V\}$, then Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] gives $T(0_V) = 0_V \in U$, so $U$ is always invariant under $T$ ([[Chapter 1 - Invariant Subspaces]]). Simultaneously, [[Proof of Algebraic and Metric Properties of Orthogonal Projections]] gives $\operatorname{range} P_U = U = \{0_V\}$, so $P_U = 0_{\mathcal{L}(V)}$ and hence $P_U T P_U = 0_{\mathcal{L}(V)} = T P_U$. Both sides of the equivalence hold.

Assume henceforth that $U \neq \{0_V\}$.

##### Forward Direction ($U$ Invariant Under $T \implies P_U T P_U = T P_U$)
Suppose $U$ is invariant under $T$ ([[Chapter 1 - Invariant Subspaces]]). Let $v \in V$ be arbitrary. By [[Proof of Algebraic and Metric Properties of Orthogonal Projections]], $\operatorname{range} P_U = U$, so $P_U v \in U$. By $T$-invariance of $U$, it follows that $T(P_U v) \in U$. Applying [[Proof of Algebraic and Metric Properties of Orthogonal Projections]] again, $P_U u = u$ for every $u \in U$, so
$$
(P_U T P_U)(v) = P_U(T(P_U v)) = T(P_U v) = (T P_U)(v). \tag{1}
$$
Since $v \in V$ is arbitrary, $P_U T P_U = T P_U$.

##### Converse Direction ($P_U T P_U = T P_U \implies U$ Invariant Under $T$)
Suppose $P_U T P_U = T P_U$, and let $u \in U$ be arbitrary. By [[Proof of Algebraic and Metric Properties of Orthogonal Projections]], $P_U u = u$ and $\operatorname{range} P_U = U$. Therefore,
$$
Tu = T(P_U u) = (T P_U)(u) = (P_U T P_U)(u) = P_U(T(P_U u)) = P_U(Tu) \in \operatorname{range} P_U = U. \tag{2}
$$
Because $Tu \in U$ for every $u \in U$, $U$ is invariant under $T$.

---
### Part 2 (Joint Invariance of $U$ and $U^\perp$ and Commutation $P_U T = T P_U$)
Assume now that $V$ is finite-dimensional. By [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]], $U$ is finite-dimensional, so $P_U \in \mathcal{L}(V)$ is well-defined.

- **Boundary Case ($\dim V = 0$):** If $\dim V = 0$, then $V = \{0_V\}$ ([[Proof of Uniqueness of Basis Classification]]), forcing $U = U^\perp = \{0_V\}$, both of which are invariant under $T = 0_{\mathcal{L}(V)}$, while $P_U T = 0_{\mathcal{L}(V)} = T P_U$.

Assume henceforth that $\dim V \ge 1$.

##### Forward Direction ($U$ and $U^\perp$ Invariant Under $T \implies P_U T = T P_U$)
Suppose both $U$ and $U^\perp$ are invariant under $T$. By [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement]], $V = U \oplus U^\perp$. Let $v \in V$ be arbitrary, and write $v = u + w$ with $u \in U$ and $w \in U^\perp$. Because $U$ and $U^\perp$ are $T$-invariant, $Tu \in U$ and $Tw \in U^\perp$. Using linearity of $T$ and $P_U$ ([[Chapter 1 - Vector Space of Linear Maps]], Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]]) together with the action of $P_U$ on $U$ and $U^\perp$ from [[Proof of Algebraic and Metric Properties of Orthogonal Projections]] yields
$$
\begin{align}
(P_U T)(v) &= P_U(T(u + w)) = P_U(Tu + Tw) = P_U(Tu) + P_U(Tw) = Tu + 0_V = Tu, \tag{3} \\
(T P_U)(v) &= T(P_U(u + w)) = T(P_U u + P_U w) = T(u + 0_V) = Tu. \tag{4}
\end{align}
$$
Comparing equation 3 and equation 4 gives $(P_U T)(v) = (T P_U)(v)$ for every $v \in V$, establishing $P_U T = T P_U$.

##### Converse Direction ($P_U T = T P_U \implies U$ and $U^\perp$ Invariant Under $T$)
Suppose $P_U T = T P_U$.
1. Let $u \in U$ be arbitrary. By [[Proof of Algebraic and Metric Properties of Orthogonal Projections]], $P_U u = u$ and $\operatorname{range} P_U = U$. Applying $P_U T = T P_U$ gives
   $$
   Tu = T(P_U u) = (T P_U)(u) = (P_U T)(u) = P_U(Tu) \in \operatorname{range} P_U = U, \tag{5}
   $$
   so $U$ is invariant under $T$.
2. Let $w \in U^\perp$ be arbitrary. By [[Proof of Algebraic and Metric Properties of Orthogonal Projections]], $\operatorname{null} P_U = U^\perp$, so $P_U w = 0_V$. Applying $P_U T = T P_U$ and Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] yields
   $$
   P_U(Tw) = (P_U T)(w) = (T P_U)(w) = T(P_U w) = T(0_V) = 0_V, \tag{6}
   $$
   so $Tw \in \operatorname{null} P_U = U^\perp$, proving that $U^\perp$ is invariant under $T$.
$$\textbf{Q.E.D.}$$