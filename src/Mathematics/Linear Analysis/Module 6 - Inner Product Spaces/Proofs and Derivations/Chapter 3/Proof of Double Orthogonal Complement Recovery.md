---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be an arbitrary (not necessarily finite-dimensional) inner product space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$ ([[Chapter 1 - Inner Products and Norms]]), and let $U$ be a finite-dimensional subspace of $V$ ([[Chapter 3 - Subspaces, Sums, and Direct Sums]], [[Chapter 3 - Orthogonal Complements and Minimization Problems]]). Notice that $V$ itself is not assumed to be finite-dimensional. Taking the infinite-dimensional real polynomial space $V = \mathcal{P}(\mathbb{R})$ ([[Proof of Structure and Dimensionality of Polynomial Spaces]]) equipped with the inner product $\langle p, q \rangle := \int_{-1}^1 p(x)q(x)\,dx$ ([[Chapter 1 - Inner Products and Norms]]) and the one-dimensional subspace $U := \operatorname{span}(1)$—where $U^\perp = \{q \in \mathcal{P}(\mathbb{R}) : \int_{-1}^1 q(x)\,dx = 0\}$ is infinite-dimensional and any $p \in (U^\perp)^\perp$ satisfies $p - \frac{1}{2}\left(\int_{-1}^1 p(x)\,dx\right) 1 \in U^\perp \cap (U^\perp)^\perp = \{0_V\}$, forcing $p \in U$—supplies an explicit **Non-Vacuity Witness** inside an infinite-dimensional ambient space.

---
### Boundary Case ($\dim U = 0$, $U = \{0_V\}$)
Suppose $\dim U = 0$. By [[Proof of Uniqueness of Basis Classification]], $U = \{0_V\}$. Applying parts (b) and (c) of [[Proof of Elementary Properties of Orthogonal Complements]] in succession yields:
$$
\begin{gather}
(U^\perp)^\perp = (\{0_V\}^\perp)^\perp = V^\perp = \{0_V\} = U. \tag{1}
\end{gather}
$$
Step 1 also covers the zero-dimensional ambient space $V = \{0_V\}$. Assume henceforth that $U$ is any finite-dimensional subspace of $V$.

---
### Forward Inclusion ($U \subseteq (U^\perp)^\perp$)
Let $u \in U$ be arbitrary. For every $w \in U^\perp$, the definition of $U^\perp$ ([[Chapter 3 - Orthogonal Complements and Minimization Problems]]) gives $\langle u, w \rangle = 0_{\mathbb{F}}$. By conjugate symmetry of the inner product ([[Chapter 1 - Inner Products and Norms]]):
$$
\begin{gather}
\langle w, u \rangle = \overline{\langle u, w \rangle} = \overline{0_{\mathbb{F}}} = 0_{\mathbb{F}} \qquad \text{for every } w \in U^\perp. \tag{2}
\end{gather}
$$
Step 2 shows that $u$ is orthogonal to every vector in $U^\perp$, which by definition means $u \in (U^\perp)^\perp$. Because $u \in U$ was arbitrary,
$$
\begin{gather}
U \subseteq (U^\perp)^\perp. \tag{3}
\end{gather}
$$
(Note that step 3 does not require $U$ to be finite-dimensional.)

---
### Reverse Inclusion ($(U^\perp)^\perp \subseteq U$)
Let $v \in (U^\perp)^\perp$ be arbitrary. Because $U$ is a finite-dimensional subspace of $V$ (without requiring $V$ to be finite-dimensional), [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement]] gives $V = U \oplus U^\perp$. Hence there exist vectors $u \in U$ and $w \in U^\perp$ such that $v = u + w$, which rearranges to:
$$
\begin{gather}
v - u = w \in U^\perp. \tag{4}
\end{gather}
$$
On the other hand, $v \in (U^\perp)^\perp$ by hypothesis, and $u \in U \subseteq (U^\perp)^\perp$ by step 3. By part (a) of [[Proof of Elementary Properties of Orthogonal Complements]], $(U^\perp)^\perp$ is a subspace of $V$ and is therefore closed under addition and additive inverses ([[Chapter 3 - Subspaces, Sums, and Direct Sums]]), whence $v - u \in (U^\perp)^\perp$. Combining this membership with step 4 yields:
$$
\begin{gather}
v - u \in U^\perp \cap (U^\perp)^\perp. \tag{5}
\end{gather}
$$
Applying part (d) of [[Proof of Elementary Properties of Orthogonal Complements]] to the subset $U^\perp \subseteq V$ gives $U^\perp \cap (U^\perp)^\perp \subseteq \{0_V\}$. Step 5 therefore forces $v - u = 0_V$, so $v = u \in U$ ([[Proof of Uniqueness of Additive Identity and Inverses]]). Because $v \in (U^\perp)^\perp$ was arbitrary, $(U^\perp)^\perp \subseteq U$.

Combining this reverse inclusion with step 3 establishes $U = (U^\perp)^\perp$.
$$\textbf{Q.E.D.}$$