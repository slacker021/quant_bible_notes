---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with additive identity $0_V \in V$ and [[Chapter 3 - Dimension|dimension]] $n := \dim V \ge 0$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]]. Define the [[Chapter 3 - Determinants|characteristic polynomial]] $q \in \mathcal{P}(\mathbb{F})$ of $T$ by
$$
q(z) := \det(z I_V - T) \qquad (z \in \mathbb{F}).
$$

Taking $V = \mathbb{R}^2$ ($n = 2$) with $T_0(x_1, x_2) := (-x_2, x_1)$ supplies an explicit **Non-Vacuity Witness** over $\mathbb{R}$: $T_0$ has no real eigenvalues, yet $q(z) = \det \begin{pmatrix} z & 1 \\ -1 & z \end{pmatrix} = z^2 + 1$ satisfies $q(T_0) = T_0^2 + I_{\mathbb{R}^2} = -I_{\mathbb{R}^2} + I_{\mathbb{R}^2} = 0_{\mathcal{L}(\mathbb{R}^2)}$.

---
### Boundary Case $n = 0$
If $n = 0$, then $V = \{0_V\}$, so $\mathcal{L}(V) = \{0_{\mathcal{L}(V)}\}$ and $q(T) = 0_{\mathcal{L}(V)}$ holds identically. Assume henceforth that $n \ge 1$.

---
### Case 1: $\mathbb{F} = \mathbb{C}$
Suppose $\mathbb{F} = \mathbb{C}$. Because $n \ge 1$, the [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces|existence]] and [[Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues|finiteness]] of eigenvalues over $\mathbb{C}$ ensure that $T$ has finitely many distinct eigenvalues $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ ($m \ge 1$) with [[Chapter 2 - Generalized Eigenspace Decomposition|algebraic multiplicities]] $d_1, \dots, d_m \ge 1$. By the [[Proof of Determinant Representation of the Complex Characteristic Polynomial|determinant representation of the complex characteristic polynomial]],
$$
q(z) = \det(z I_V - T) = \prod_{j=1}^m (z - \lambda_j)^{d_j} = \chi_T(z) \qquad \text{for all } z \in \mathbb{C}. \tag{1}
$$
Thus $q = \chi_T$ in $\mathcal{P}(\mathbb{C})$, and invoking the [[Proof of The Cayley-Hamilton Theorem|Cayley-Hamilton theorem]] directly on step 1 gives $q(T) = \chi_T(T) = 0_{\mathcal{L}(V)}$.

---
### Case 2: $\mathbb{F} = \mathbb{R}$
Suppose now that $\mathbb{F} = \mathbb{R}$. Fix a [[Chapter 2 - Bases|basis]] $(e_1, \dots, e_n)$ of $V$, and let $A := \mathcal{M}\bigl(T, (e_1, \dots, e_n)\bigr) \in \mathbb{R}^{n,n}$ be the [[Chapter 3 - Matrices|matrix]] of $T$ with respect to $(e_1, \dots, e_n)$. Because $\mathbb{R} \subseteq \mathbb{C}$, $A$ may be viewed as a matrix in $\mathbb{C}^{n,n}$; let $S \in \mathcal{L}(\mathbb{C}^n)$ be the unique complex-linear operator whose [[Chapter 3 - Matrices|matrix]] with respect to the standard basis of $\mathbb{C}^n$ equals $A$.

For every $z \in \mathbb{R}$, the matrix of $z I_V - T$ with respect to $(e_1, \dots, e_n)$ is $z I_n - A$, which is identical to the matrix of $z I_{\mathbb{C}^n} - S$ with respect to the standard basis of $\mathbb{C}^n$. Because the [[Proof of Leibniz Permutation Expansion Formula for the Matrix Determinant|Leibniz permutation expansion formula]] expresses both the real and complex determinants of $z I_n - A \in \mathbb{R}^{n,n} \subseteq \mathbb{C}^{n,n}$ as the identical finite sum of signed products of its entries in $\mathbb{R} \subseteq \mathbb{C}$, the two matrix determinants coincide. Applying the [[Proof of Equality of Operator Determinant and Matrix Determinant|operator-to-matrix determinant equality]] over both $\mathbb{R}$ and $\mathbb{C}$ gives
$$
q(z) = \det(z I_V - T) = \det(z I_n - A) = \det(z I_{\mathbb{C}^n} - S) \qquad \text{for all } z \in \mathbb{R}. \tag{2}
$$
Let $q_{\mathbb{C}} \in \mathcal{P}(\mathbb{C})$ denote the characteristic polynomial of $S$, defined by $q_{\mathbb{C}}(z) := \det(z I_{\mathbb{C}^n} - S)$ for $z \in \mathbb{C}$. By the [[Proof of Leibniz Permutation Expansion Formula for the Matrix Determinant|Leibniz permutation expansion formula]], $q$ is a polynomial of degree $n$ in $\mathcal{P}(\mathbb{R})$—say $q(z) = \sum_{k=0}^n c_k z^k$ for all $z \in \mathbb{R}$, with $c_0, \dots, c_n \in \mathbb{R}$—and $q_{\mathbb{C}}$ is a polynomial of degree $n$ in $\mathcal{P}(\mathbb{C})$. Define $\tilde{q} \in \mathcal{P}_n(\mathbb{C})$ by $\tilde{q}(z) := \sum_{k=0}^n c_k z^k$ for all $z \in \mathbb{C}$. Step 2 shows that $\tilde{q}(z) = q(z) = q_{\mathbb{C}}(z)$ for all $z \in \mathbb{R}$—in particular, on $n + 1$ distinct real scalars—so the [[Proof of Finite-Point Polynomial Identity Principle|finite-point polynomial identity principle]] for [[Chapter 1 - Polynomials and Factorization|polynomials]] yields $\tilde{q} = q_{\mathbb{C}}$ identically in $\mathcal{P}_n(\mathbb{C})$. Hence
$$
q(z) = \sum_{k=0}^n c_k z^k \quad (z \in \mathbb{R}) \qquad \text{and} \qquad q_{\mathbb{C}}(z) = \sum_{k=0}^n c_k z^k \quad (z \in \mathbb{C})
$$
with the same real coefficients $c_0, \dots, c_n \in \mathbb{R}$.

By Case 1 applied to $S \in \mathcal{L}(\mathbb{C}^n)$, $q_{\mathbb{C}}(S) = 0_{\mathcal{L}(\mathbb{C}^n)}$. Because the [[Chapter 3 - Matrices|matrix representation]] maps $\mathcal{M}\bigl(\cdot, (e_1, \dots, e_n)\bigr) : \mathcal{L}(V) \to \mathbb{R}^{n,n}$ and $\mathcal{M}(\cdot) : \mathcal{L}(\mathbb{C}^n) \to \mathbb{C}^{n,n}$ are [[Chapter 4 - Invertibility and Isomorphisms|algebra isomorphisms]] preserving sums, scalar multiples, identity, and composition as matrix multiplication,
$$
\mathcal{M}\bigl(q(T), (e_1, \dots, e_n)\bigr) = \sum_{k=0}^n c_k A^k = \mathcal{M}\bigl(q_{\mathbb{C}}(S)\bigr) = 0_{n,n}. \tag{3}
$$
Because $\mathcal{M}\bigl(\cdot, (e_1, \dots, e_n)\bigr)$ is [[Chapter 4 - Invertibility and Isomorphisms|injective]], step 3 implies $q(T) = 0_{\mathcal{L}(V)}$.

$$
\textbf{Q.E.D.}
$$