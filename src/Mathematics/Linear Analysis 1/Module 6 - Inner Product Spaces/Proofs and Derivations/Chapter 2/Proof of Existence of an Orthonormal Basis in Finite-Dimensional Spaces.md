---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ be a finite-dimensional inner product space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$ inducing the [[Chapter 1 - Inner Products and Norms|norm]] $\|w\| := \sqrt{\langle w, w \rangle}$, and dimension $n := \dim V \ge 0$, which is well-defined by [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]]. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ (a vector space by the [[Proof of Algebraic Properties of Fn|algebraic properties of coordinate spaces]], with $\dim V = 2$ by [[Chapter 3 - Dimension|dimension of coordinate spaces]]) with the [[Chapter 1 - Inner Products and Norms|Euclidean inner product]], which admits the orthonormal basis $(1_{\mathbb{F}}, 0_{\mathbb{F}}), (0_{\mathbb{F}}, 1_{\mathbb{F}})$, supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($\dim V = 0$)
When $n = \dim V = 0$, [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]] establish that the empty list $()$ is a basis of $V = \{0_V\}$ of length $0$. Because $()$ is [[Chapter 2 - Orthonormal Bases|vacuously orthonormal]]—or directly by the [[Proof of Full-Length Orthonormal Lists Are Orthonormal Bases|characterization of full-length orthonormal lists]]—the empty list $()$ is an orthonormal basis of $V$.

---
### General Case ($\dim V = n \ge 1$)
Assume henceforth that $n \ge 1$.

1. **Existence of a Basis:** By [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]], $V$ admits a basis $v_1, \dots, v_n$ of length $n = \dim V$. By [[Chapter 2 - Bases|definition of a basis]], $v_1, \dots, v_n$ is linearly independent in $V$.
2. **Orthonormalization via Gram–Schmidt:** Applying the [[Proof of the Gram-Schmidt Procedure|Gram-Schmidt procedure]] to the linearly independent list $v_1, \dots, v_n$ produces an orthonormal list $e_1, \dots, e_n$ in $V$ of length $n = \dim V$.
3. **Basis Verification:** Because $e_1, \dots, e_n$ is an orthonormal list of length $n = \dim V$ in the finite-dimensional inner product space $V$, the [[Proof of Full-Length Orthonormal Lists Are Orthonormal Bases|characterization of full-length orthonormal lists]] guarantees that $e_1, \dots, e_n$ is an orthonormal basis of $V$.

Therefore every finite-dimensional inner product space has an orthonormal basis.
$$\textbf{Q.E.D.}$$