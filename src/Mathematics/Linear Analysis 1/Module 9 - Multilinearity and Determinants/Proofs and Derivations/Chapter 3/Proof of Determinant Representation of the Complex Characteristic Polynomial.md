---
dg-publish: true
---
Let $V$ be a finite-dimensional vector space over $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ and [[Chapter 3 - Dimension|dimension]] $n := \dim V \ge 0$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|complex-linear operator]] on $V$.

Taking $V = \mathbb{C}^2$ ($n = 2$) with $T_0(z_1, z_2) := (2z_1 + z_2, 2z_2)$ supplies an explicit **Non-Vacuity Witness**: $T_0$ has a unique eigenvalue $\lambda_1 = 2$ with algebraic multiplicity $d_1 = 2$, and
$$
\det(z I_{\mathbb{C}^2} - T_0) = \det \begin{pmatrix} z - 2 & -1 \\ 0 & z - 2 \end{pmatrix} = (z - 2)^2 = \prod_{j=1}^1 (z - \lambda_j)^{d_j}.
$$

---
### Boundary Case $n = 0$
If $n = 0$, then $V = \{0_V\}$ and $T = 0_{\mathcal{L}(V)}$ has no eigenvalues ($m = 0$), so the empty product $\prod_{j=1}^0 (z - \lambda_j)^{d_j}$ equals $1$; this case lies outside the standing hypothesis $n \ge 1$ for operator determinants in [[Chapter 3 - Determinants]], though under the standard empty-product extension $\det(0_{\mathcal{L}(\{0_V\})}) := 1$ the identity $\det(z I_V - T) = 1 = \prod_{j=1}^0 (z - \lambda_j)^{d_j}$ holds vacuously. Assume henceforth that $n \ge 1$.

---
### Upper-Triangular Matrix Representation over $\mathbb{C}$
Because $n \ge 1$ and the scalar field is $\mathbb{C}$, [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces|the existence of eigenvalues on finite-dimensional complex vector spaces]] and [[Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues|the finite-dimensional upper bound on distinct eigenvalues]] guarantee that $T$ has finitely many distinct eigenvalues $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ with $m \ge 1$. Let $d_j := \dim G(\lambda_j, T) \ge 1$ denote their respective [[Chapter 2 - Generalized Eigenspace Decomposition|algebraic multiplicities]]. Since [[Proof of Sum of Algebraic Multiplicities Equals Ambient Dimension|the sum of algebraic multiplicities equals the ambient dimension]], $\sum_{j=1}^m d_j = n$.

By [[Proof of Block Upper-Triangular Diagonalization via Generalized Eigenspaces|block upper-triangular diagonalization via generalized eigenspaces]] and [[Proof of Diagonal Entry Count in Upper-Triangular Matrices Equals Algebraic Multiplicity|the diagonal entry count in upper-triangular matrices equaling algebraic multiplicity]], there exists a basis $(e_1, \dots, e_n)$ of $V$ with respect to which the matrix $A := \mathcal{M}\bigl(T, (e_1, \dots, e_n)\bigr) \in \mathbb{C}^{n,n}$ is upper-triangular and has each eigenvalue $\lambda_j$ appearing on its main diagonal exactly $d_j$ times for $j \in \{1, \dots, m\}$.

---
### Determinant Evaluation for $z I_V - T$
Let $z \in \mathbb{C}$ be arbitrary. By [[Proof of Linearity of Matrix Representation|linearity]] of the [[Chapter 3 - Matrices|matrix representation]] $\mathcal{M}\bigl(\cdot, (e_1, \dots, e_n)\bigr)$ and $\mathcal{M}\bigl(I_V, (e_1, \dots, e_n)\bigr) = I_n$,
$$
\mathcal{M}\bigl(z I_V - T, (e_1, \dots, e_n)\bigr) = z I_n - A. \tag{1}
$$
Because $A$ is upper-triangular with each $\lambda_j$ appearing $d_j$ times on the diagonal, $z I_n - A$ is also upper-triangular, with the pairwise distinct scalars $z - \lambda_j$ appearing on the main diagonal exactly $d_j$ times for each $j \in \{1, \dots, m\}$. Applying the [[Proof of Equality of Operator Determinant and Matrix Determinant|operator-to-matrix determinant equality]] $\det(z I_V - T) = \det \mathcal{M}\bigl(z I_V - T, (e_1, \dots, e_n)\bigr)$ together with the [[Proof of Determinant of Upper-Triangular and Block Upper-Triangular Matrices|determinant formula for upper-triangular matrices]] to step 1 yields
$$
\det(z I_V - T) = \det(z I_n - A) = \prod_{j=1}^m (z - \lambda_j)^{d_j}
$$
for all $z \in \mathbb{C}$.

$$
\textbf{Q.E.D.}
$$