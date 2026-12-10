---
dg-publish: true
---
Let $\mathbb{F} = \mathbb{C}$ denote the [[Chapter 1 - Formal Vector Fields|complex scalar field]], let $V$ be a finite-dimensional nonzero complex vector space with [[Chapter 3 - Dimension|$n := \dim V \ge 1$]], and let [[Chapter 1 - Vector Space of Linear Maps|$T \in \mathcal{L}(V)$]]. Because $V$ is a finite-dimensional nonzero complex vector space, $T$ has [[Chapter 1 - Invariant Subspaces|at least one eigenvalue]]. Let $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ ($m \ge 1$) be the distinct eigenvalues of $T$, and let $m_a(\lambda_j, T) = \dim G(\lambda_j, T) \ge 1$ denote the [[Chapter 2 - Generalized Eigenspace Decomposition|algebraic multiplicity]] of $\lambda_j$ for each $j \in \{1, \dots, m\}$.

Taking $V = \mathbb{C}^3$ ($n = 3$) and $T(z_1, z_2, z_3) := (2z_1 + z_2, 2z_2, 5z_3)$ supplies an explicit **Non-Vacuity Witness**: the distinct eigenvalues of $T$ are $\lambda_1 = 2$ with $m_a(2, T) = 2$ and $\lambda_2 = 5$ with $m_a(5, T) = 1$, and $\det T = 2^2 \cdot 5^1 = 20 = \prod_{j=1}^2 \lambda_j^{m_a(\lambda_j, T)}$.

---
### Upper-Triangular Representation and Diagonal Multiplicity
Because $V$ is a finite-dimensional nonzero complex vector space, the [[Chapter 3 - Upper-Triangular Matrices|Existence of an Upper-Triangular Matrix over $\mathbb{C}$]] guarantees the existence of a basis $(e_1, \dots, e_n)$ of $V$ with respect to which the matrix $A := \mathcal{M}\bigl(T, (e_1, \dots, e_n)\bigr)$ is upper triangular.

By [[Chapter 3 - Upper-Triangular Matrices|Determination of Eigenvalues from an Upper-Triangular Matrix]], every diagonal entry $A_{k,k}$ ($1 \le k \le n$) is an eigenvalue of $T$, so $A_{k,k} \in \{\lambda_1, \dots, \lambda_m\}$. Moreover, by [[Chapter 2 - Generalized Eigenspace Decomposition|Diagonal Entry Count in Upper-Triangular Matrices Equals Algebraic Multiplicity]], for each $j \in \{1, \dots, m\}$, the scalar $\lambda_j$ appears on the main diagonal of $A$ exactly $m_a(\lambda_j, T)$ times. (By [[Chapter 2 - Generalized Eigenspace Decomposition|Sum of Algebraic Multiplicities Equals Ambient Dimension]], $\sum_{j=1}^m m_a(\lambda_j, T) = n$, accounting for all $n$ diagonal positions.)

---
### Evaluation of the Determinant
By the [[Proof of Equality of Operator Determinant and Matrix Determinant|equality of operator and matrix determinants]], $\det T = \det A$. Because $A$ is upper triangular, its determinant equals the [[Chapter 3 - Determinants|product of its main diagonal entries]]:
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
