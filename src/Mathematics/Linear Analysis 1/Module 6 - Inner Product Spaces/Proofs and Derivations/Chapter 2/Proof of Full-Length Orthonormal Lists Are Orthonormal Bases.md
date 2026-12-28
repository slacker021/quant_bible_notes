---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional inner product space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$, and dimension $n := \dim V \ge 0$ (well-defined by [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]]), and let $L$ be an [[Chapter 2 - Orthonormal Bases|orthonormal list]] of length $n$ in $V$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ (which forms a [[Proof of Algebraic Properties of Fn|vector space]] of dimension $\dim V = 2$) with the [[Chapter 1 - Inner Products and Norms|Euclidean inner product]] and the orthonormal list $e_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}}), e_2 = (0_{\mathbb{F}}, 1_{\mathbb{F}})$ of length $2 = \dim V$ supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($\dim V = 0$)
When $n = \dim V = 0$, the list $L$ has length $0$ and is therefore the empty list $()$. By definition, $()$ is [[Chapter 2 - Orthonormal Bases|vacuously orthonormal]]. Moreover, $()$ is [[Chapter 1 - Span and Linear Independence|linearly independent by definition]]. Because $()$ is a linearly independent list in the finite-dimensional space $V$ of length $0 = \dim V$, [[Proof that a Linearly Independent List of Full Dimension is a Basis|every linearly independent list of full dimension is a basis]] implies that $()$ is a basis of $V$. Consequently, $()$ is both orthonormal and a basis of $V$, hence an [[Chapter 2 - Orthonormal Bases|orthonormal basis]] of $V$.

---
### General Case ($\dim V = n \ge 1$)
Assume henceforth that $n \ge 1$, so $L$ is an orthonormal list $e_1, \dots, e_n$ of length $n = \dim V$ in $V$.

1. **Linear Independence:** Since [[Proof of Linear Independence of Orthonormal Lists|orthonormal lists are linearly independent]], $e_1, \dots, e_n$ is linearly independent in $V$.
2. **Basis Property:** Because $e_1, \dots, e_n$ is a linearly independent list in the finite-dimensional space $V$ of length $n = \dim V$, [[Proof that a Linearly Independent List of Full Dimension is a Basis|it is a basis]] of $V$.

Because $e_1, \dots, e_n$ is both orthonormal and a basis of $V$, it is an [[Chapter 2 - Orthonormal Bases|orthonormal basis]] of $V$.
$$\textbf{Q.E.D.}$$