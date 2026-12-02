---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional inner product space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$, and dimension $n := \dim V \ge 0$ (well-defined by [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]] and [[Proof of Invariance of Basis Length]]), and let $L$ be an orthonormal list of length $n$ in $V$ ([[Chapter 2 - Orthonormal Bases]]). Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]], $\dim V = 2$) with the Euclidean inner product ([[Chapter 1 - Inner Products and Norms]]) and the orthonormal list $e_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}}), e_2 = (0_{\mathbb{F}}, 1_{\mathbb{F}})$ of length $2 = \dim V$ supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($\dim V = 0$)
When $n = \dim V = 0$, the list $L$ has length $0$ and is therefore the empty list $()$. By definition ([[Chapter 2 - Orthonormal Bases]]), $()$ is vacuously orthonormal. By [[Proof that Span is the Smallest Containing Subspace]] and [[Proof that a Linearly Independent List of Full Dimension is a Basis]], $V = \{0_V\} = \operatorname{span}(())$ and $()$ is a basis of $V$. Consequently, $()$ is both orthonormal and a basis of $V$, hence an orthonormal basis of $V$ ([[Chapter 2 - Orthonormal Bases]]).

---
### General Case ($\dim V = n \ge 1$)
Assume henceforth that $n \ge 1$, so $L$ is an orthonormal list $e_1, \dots, e_n$ of length $n = \dim V$ in $V$.

1. **Linear Independence:** Applying [[Proof of Linear Independence of Orthonormal Lists]] to $e_1, \dots, e_n$ guarantees that $e_1, \dots, e_n$ is linearly independent in $V$.
2. **Basis Property:** Because $e_1, \dots, e_n$ is a linearly independent list in the finite-dimensional space $V$ of length $n = \dim V$, [[Proof that a Linearly Independent List of Full Dimension is a Basis]] implies that $e_1, \dots, e_n$ is a basis of $V$.

Because $e_1, \dots, e_n$ is both orthonormal and a basis of $V$, it is an orthonormal basis of $V$ ([[Chapter 2 - Orthonormal Bases]]).
$$\textbf{Q.E.D.}$$