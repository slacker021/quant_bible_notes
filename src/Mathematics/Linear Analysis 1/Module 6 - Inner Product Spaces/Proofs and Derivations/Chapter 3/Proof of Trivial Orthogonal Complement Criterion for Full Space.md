---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be an arbitrary (not necessarily finite-dimensional) [[Chapter 1 - Inner Products and Norms|inner product space]] over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$ and inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$, and let $U$ be a finite-dimensional [[Chapter 3 - Subspaces, Sums, and Direct Sums|subspace]] of $V$ (with [[Chapter 3 - Orthogonal Complements and Minimization Problems|orthogonal complements]] defined as usual). Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ (which forms a [[Proof of Algebraic Properties of Fn|vector space]]) with the [[Chapter 1 - Inner Products and Norms|Euclidean inner product]]—for which $U_1 := V$ satisfies $U_1^\perp = \{0_V\}$ whereas the proper subspace $U_2 := \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}})) \neq V$ has $U_2^\perp = \operatorname{span}((0_{\mathbb{F}}, 1_{\mathbb{F}})) \neq \{0_V\}$—supplies an explicit **Non-Vacuity Witness** illustrating both branches of the equivalence.

---
### Boundary Case ($\dim U = 0$, $U = \{0_V\}$)
Suppose $\dim U = 0$, so by the [[Chapter 3 - Dimension|definition of dimension]] the empty list $()$ of length $0$ is a basis of $U$, and the [[Proof that Span is the Smallest Containing Subspace|smallest containing subspace property of span]] yields $U = \operatorname{span}(()) = \{0_V\}$. By part (b) of the [[Proof of Elementary Properties of Orthogonal Complements|elementary properties of orthogonal complements]], $U^\perp = \{0_V\}^\perp = V$. Hence $U^\perp = \{0_V\}$ holds if and only if $V = \{0_V\}$, which holds if and only if $U = \{0_V\} = V$. (This includes the zero-dimensional ambient space $V = \{0_V\}$.)

---
### Forward Direction ($U^\perp = \{0_V\} \implies U = V$)
Assume that $U^\perp = \{0_V\}$. Because $U$ is a finite-dimensional subspace of $V$, [[Proof of Double Orthogonal Complement Recovery|double orthogonal complement recovery]] guarantees that $U = (U^\perp)^\perp$. Substituting $U^\perp = \{0_V\}$ and applying part (b) of the [[Proof of Elementary Properties of Orthogonal Complements|elementary properties of orthogonal complements]] yields:
$$
\begin{gather}
U = (U^\perp)^\perp = \{0_V\}^\perp = V. \tag{1}
\end{gather}
$$
Step 1 establishes that $U = V$ (in particular, $V$ is finite-dimensional whenever $U^\perp = \{0_V\}$ holds for a finite-dimensional subspace $U$).

---
### Converse Direction ($U = V \implies U^\perp = \{0_V\}$)
Conversely, assume that $U = V$. Applying part (c) of the [[Proof of Elementary Properties of Orthogonal Complements|elementary properties of orthogonal complements]] yields:
$$
\begin{gather}
U^\perp = V^\perp = \{0_V\}. \tag{2}
\end{gather}
$$
Steps 1 and 2 establish the equivalence $U^\perp = \{0_V\} \iff U = V$.
$$\textbf{Q.E.D.}$$