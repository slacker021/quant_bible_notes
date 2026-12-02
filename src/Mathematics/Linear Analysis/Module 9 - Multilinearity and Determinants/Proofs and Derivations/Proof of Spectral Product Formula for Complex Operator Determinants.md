---
dg-publish: true
---
Let $\mathbb{F} = \mathbb{C}$ denote the complex scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional nonzero complex vector space with $n := \dim V \ge 1$ ([[Chapter 3 - Dimension]]), and let $T \in \mathcal{L}(V)$ ([[Chapter 1 - Vector Space of Linear Maps]]). Because $V$ is a finite-dimensional nonzero complex vector space, $T$ has at least one eigenvalue ([[Chapter 1 - Invariant Subspaces]]). Let $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ ($m \ge 1$) be the distinct eigenvalues of $T$, and let $m_a(\lambda_j, T) = \dim G(\lambda_j, T) \ge 1$ denote the algebraic multiplicity of $\lambda_j$ for each $j \in \{1, \dots, m\}$ ([[Chapter 2 - Generalized Eigenspace Decomposition]]).

Taking $V = \mathbb{C}^3$ ($n = 3$) and $T(z_1, z_2, z_3) := (2z_1 + z_2, 2z_2, 5z_3)$ supplies an explicit **Non-Vacuity Witness**: the distinct eigenvalues of $T$ are $\lambda_1 = 2$ with $m_a(2, T) = 2$ and $\lambda_2 = 5$ with $m_a(5, T) = 1$, and $\det T = 2^2 \cdot 5^1 = 20 = \prod_{j=1}^2 \lambda_j^{m_a(\lambda_j, T)}$.

---
### Upper-Triangular Representation and Diagonal Multiplicity
Because $V$ is a finite-dimensional nonzero complex vector space, *Theorem: Existence of an Upper-Triangular Matrix over $\mathbb{C}$* ([[Chapter 3 - Upper-Triangular Matrices]]) guarantees the existence of a basis $(e_1, \dots, e_n)$ of $V$ with respect to which the matrix $A := \mathcal{M}\bigl(T, (e_1, \dots, e_n)\bigr)$ is upper triangular.

By *Theorem: Determination of Eigenvalues from an Upper-Triangular Matrix* ([[Chapter 3 - Upper-Triangular Matrices]]), every diagonal entry $A_{k,k}$ ($1 \le k \le n$) is an eigenvalue of $T$, so $A_{k,k} \in \{\lambda_1, \dots, \lambda_m\}$. Moreover, by *Theorem: Diagonal Entry Count in Upper-Triangular Matrices Equals Algebraic Multiplicity* ([[Chapter 2 - Generalized Eigenspace Decomposition]]), for each $j \in \{1, \dots, m\}$, the scalar $\lambda_j$ appears on the main diagonal of $A$ exactly $m_a(\lambda_j, T)$ times. (By *Proposition: Sum of Algebraic Multiplicities Equals Ambient Dimension* in [[Chapter 2 - Generalized Eigenspace Decomposition]], $\sum_{j=1}^m m_a(\lambda_j, T) = n$, accounting for all $n$ diagonal positions.)

---
### Evaluation of the Determinant
By [[Proof of Equality of Operator Determinant and Matrix Determinant]], $\det T = \det A$. Because $A$ is upper triangular, its determinant equals the product of its main diagonal entries ([[Chapter 3 - Determinants]]):
$$
\det T = \det A = \prod_{k=1}^n A_{k,k}. \tag{1}
$$
Grouping the $n$ factors in step 1 according to the distinct eigenvalues $\lambda_1, \dots, \lambda_m$ (using commutativity and associativity of multiplication in $\mathbb{C}$) and noting that each $\lambda_j$ occurs $m_a(\lambda_j, T)$ times among $A_{1,1}, \dots, A_{n,n}$ yields
$$
\det T = \prod_{j=1}^m \lambda_j^{m_a(\lambda_j, T)}.
$$

$$
\textbf{Q.E.D.}
$$
