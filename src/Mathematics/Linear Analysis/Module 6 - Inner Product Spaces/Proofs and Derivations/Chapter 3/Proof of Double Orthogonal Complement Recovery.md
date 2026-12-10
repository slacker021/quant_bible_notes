---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be an arbitrary (not necessarily finite-dimensional) inner product space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$ and [[Chapter 1 - Inner Products and Norms|inner product]] $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$, and let $U$ be a finite-dimensional [[Chapter 3 - Subspaces, Sums, and Direct Sums|subspace]] of $V$, with [[Chapter 3 - Orthogonal Complements and Minimization Problems|orthogonal complement]] $U^\perp$. Notice that $V$ itself is not assumed to be finite-dimensional. Taking the infinite-dimensional [[Proof of Structure and Dimensionality of Polynomial Spaces|real polynomial space]] $V = \mathcal{P}(\mathbb{R})$ equipped with the [[Chapter 1 - Inner Products and Norms|inner product]] $\langle p, q \rangle := \int_{-1}^1 p(x)q(x)\,dx$ and the one-dimensional subspace $U := \operatorname{span}(1)$—where $U^\perp = \{q \in \mathcal{P}(\mathbb{R}) : \int_{-1}^1 q(x)\,dx = 0\}$ is infinite-dimensional and any $p \in (U^\perp)^\perp$ satisfies $p - \frac{1}{2}\left(\int_{-1}^1 p(x)\,dx\right) 1 \in U^\perp \cap (U^\perp)^\perp = \{0_V\}$, forcing $p \in U$—supplies an explicit **Non-Vacuity Witness** inside an infinite-dimensional ambient space.

---
### Boundary Case ($\dim U = 0$, $U = \{0_V\}$)
Suppose $\dim U = 0$. By [[Proof of Uniqueness of Basis Classification|uniqueness of basis classification]], $U = \{0_V\}$. Applying parts (b) and (c) of the [[Proof of Elementary Properties of Orthogonal Complements|elementary properties of orthogonal complements]] in succession yields:
$$
\begin{gather}
(U^\perp)^\perp = (\{0_V\}^\perp)^\perp = V^\perp = \{0_V\} = U. \tag{1}
\end{gather}
$$
Step 1 also covers the zero-dimensional ambient space $V = \{0_V\}$. Assume henceforth that $U$ is any finite-dimensional subspace of $V$.

---
### Forward Inclusion ($U \subseteq (U^\perp)^\perp$)
Let $u \in U$ be arbitrary. For every $w \in U^\perp$, the [[Chapter 3 - Orthogonal Complements and Minimization Problems|definition of $U^\perp$]] gives $\langle u, w \rangle = 0_{\mathbb{F}}$. By [[Chapter 1 - Inner Products and Norms|conjugate symmetry of the inner product]]:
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
Let $v \in (U^\perp)^\perp$ be arbitrary. Because $U$ is a finite-dimensional subspace of $V$ (without requiring $V$ to be finite-dimensional), the [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement|direct-sum decomposition of a subspace and its orthogonal complement]] gives $V = U \oplus U^\perp$. Hence there exist vectors $u \in U$ and $w \in U^\perp$ such that $v = u + w$, which rearranges to:
$$
\begin{gather}
v - u = w \in U^\perp. \tag{4}
\end{gather}
$$
On the other hand, $v \in (U^\perp)^\perp$ by hypothesis, and $u \in U \subseteq (U^\perp)^\perp$ by step 3. By part (a) of the [[Proof of Elementary Properties of Orthogonal Complements|elementary properties of orthogonal complements]], $(U^\perp)^\perp$ is a subspace of $V$ and is therefore [[Chapter 3 - Subspaces, Sums, and Direct Sums|closed under addition and additive inverses]], whence $v - u \in (U^\perp)^\perp$. Combining this membership with step 4 yields:
$$
\begin{gather}
v - u \in U^\perp \cap (U^\perp)^\perp. \tag{5}
\end{gather}
$$
Applying part (d) of the [[Proof of Elementary Properties of Orthogonal Complements|elementary properties of orthogonal complements]] to the subset $U^\perp \subseteq V$ gives $U^\perp \cap (U^\perp)^\perp \subseteq \{0_V\}$. Step 5 therefore forces $v - u = 0_V$, so $v = u \in U$ by [[Proof of Uniqueness of Additive Identity and Inverses|uniqueness of additive inverses]]. Because $v \in (U^\perp)^\perp$ was arbitrary, $(U^\perp)^\perp \subseteq U$.

Combining this reverse inclusion with step 3 establishes $U = (U^\perp)^\perp$.
$$\textbf{Q.E.D.}$$