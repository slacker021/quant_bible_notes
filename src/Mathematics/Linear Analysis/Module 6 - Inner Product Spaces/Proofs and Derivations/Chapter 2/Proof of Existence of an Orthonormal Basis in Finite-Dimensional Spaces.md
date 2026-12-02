---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), and let $V$ be a finite-dimensional inner product space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$ inducing the norm $\|w\| := \sqrt{\langle w, w \rangle}$ ([[Chapter 1 - Inner Products and Norms]]), and dimension $n := \dim V \ge 0$ (well-defined by [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]] and [[Proof of Invariance of Basis Length]]). Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]], $\dim V = 2$) with the Euclidean inner product ([[Chapter 1 - Inner Products and Norms]]), which admits the orthonormal basis $(1_{\mathbb{F}}, 0_{\mathbb{F}}), (0_{\mathbb{F}}, 1_{\mathbb{F}})$, supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($\dim V = 0$)
When $n = \dim V = 0$, [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]] and [[Proof of Invariance of Basis Length]] establish that the empty list $()$ is a basis of $V = \{0_V\}$ of length $0$. Because $()$ is vacuously orthonormal ([[Chapter 2 - Orthonormal Bases]])—or directly by [[Proof of Full-Length Orthonormal Lists Are Orthonormal Bases]]—the empty list $()$ is an orthonormal basis of $V$.

---
### General Case ($\dim V = n \ge 1$)
Assume henceforth that $n \ge 1$.

1. **Existence of a Basis:** By [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]] and [[Proof of Invariance of Basis Length]], $V$ admits a basis $v_1, \dots, v_n$ of length $n = \dim V$. By definition of a basis ([[Chapter 2 - Bases]]), $v_1, \dots, v_n$ is linearly independent in $V$.
2. **Orthonormalization via Gram–Schmidt:** Applying [[Proof of the Gram-Schmidt Procedure]] to the linearly independent list $v_1, \dots, v_n$ produces an orthonormal list $e_1, \dots, e_n$ in $V$ of length $n = \dim V$.
3. **Basis Verification:** Because $e_1, \dots, e_n$ is an orthonormal list of length $n = \dim V$ in the finite-dimensional inner product space $V$, [[Proof of Full-Length Orthonormal Lists Are Orthonormal Bases]] guarantees that $e_1, \dots, e_n$ is an orthonormal basis of $V$.

Therefore every finite-dimensional inner product space has an orthonormal basis.
$$\textbf{Q.E.D.}$$