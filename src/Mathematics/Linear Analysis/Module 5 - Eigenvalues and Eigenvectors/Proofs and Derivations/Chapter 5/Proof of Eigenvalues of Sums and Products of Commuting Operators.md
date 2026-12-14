---
dg-publish: true
---
Let $V$ be a [[Chapter 1 - Scalar Fields and Coordinate Spaces|finite-dimensional complex vector space]] with $n := \dim V \ge 0$ and [[Proof of Uniqueness of Additive Identity and Inverses|additive identity]] $0_V \in V$, and let $S, T \in \mathcal{L}(V)$ be [[Chapter 1 - Vector Space of Linear Maps|commuting operators]] ($ST = TS$). Taking $V = \mathbb{C}^2$ as a [[Proof of Algebraic Properties of Fn|vector space over $\mathbb{C}$]] with $S(z_1, z_2) := (2z_1 + z_2, 2z_2)$ and $T(z_1, z_2) := (3z_1 + 4z_2, 3z_2)$—where $ST = TS$, $\sigma(S) = \{2\}$, $\sigma(T) = \{3\}$, $\sigma(S + T) = \{5\} = \{2 + 3\}$, and $\sigma(ST) = \{6\} = \{2 \cdot 3\}$—supplies an explicit non-degenerate witness satisfying both parts simultaneously.

---
### Boundary Case ($\dim V = 0$)
If $n = \dim V = 0$, then $V = \{0_V\}$ contains no nonzero vectors, so [[Chapter 1 - Invariant Subspaces|the spectra]] $\sigma(S + T) = \emptyset$ and $\sigma(ST) = \emptyset$. Every assertion about elements of $\sigma(S + T)$ and $\sigma(ST)$ therefore holds vacuously.

Assume henceforth that $n \ge 1$.

---
### Simultaneous Upper-Triangular Representation and Spectrum Extraction
Because $V$ is a finite-dimensional complex vector space and $S, T \in \mathcal{L}(V)$ commute, Part 1 of [[Proof of Simultaneous Upper-Triangularizability over C|simultaneous upper-triangularizability over $\mathbb{C}$]] furnishes a basis $(v_1, \dots, v_n)$ of $V$ with respect to which both matrices
$$
\begin{gather}
A := \mathcal{M}\big(S, (v_1, \dots, v_n)\big) \in \mathbb{C}^{n, n} \qquad \text{and} \qquad B := \mathcal{M}\big(T, (v_1, \dots, v_n)\big) \in \mathbb{C}^{n, n} \tag{1}
\end{gather}
$$
are upper triangular. Let $\alpha_1, \dots, \alpha_n \in \mathbb{C}$ denote the main diagonal entries of $A$, and let $\beta_1, \dots, \beta_n \in \mathbb{C}$ denote the main diagonal entries of $B$. By [[Proof of Determination of Eigenvalues from an Upper-Triangular Matrix|determining eigenvalues from an upper-triangular matrix]] applied to $S$ and $T$ with step 1:
$$
\begin{gather}
\sigma(S) = \{\alpha_1, \dots, \alpha_n\} \qquad \text{and} \qquad \sigma(T) = \{\beta_1, \dots, \beta_n\}. \tag{2}
\end{gather}
By [[Proof of Linearity of Matrix Representation|linearity of matrix representation]] and [[Proof of Matrix of a Product of Linear Maps|the matrix of a product of linear maps]] applied in the basis $(v_1, \dots, v_n)$:
$$
\begin{gather}
\mathcal{M}\big(S + T, (v_1, \dots, v_n)\big) = A + B \qquad \text{and} \qquad \mathcal{M}\big(ST, (v_1, \dots, v_n)\big) = AB. \tag{3}
\end{gather}

---
### Part 1 (Eigenvalues of $S + T$)
Because $A$ and $B$ are upper triangular with main diagonal entries $\alpha_1, \dots, \alpha_n$ and $\beta_1, \dots, \beta_n$, Part 1 of [[Proof of Subalgebra and Inverse Closure of Upper-Triangular Matrices|subalgebra and inverse closure of upper-triangular matrices]] certifies that $A + B$ is upper triangular with main diagonal entries $\alpha_1 + \beta_1, \dots, \alpha_n + \beta_n$. By step 3 and [[Proof of Determination of Eigenvalues from an Upper-Triangular Matrix|determining eigenvalues from an upper-triangular matrix]] applied to $S + T$:
$$
\begin{gather}
\sigma(S + T) = \{\alpha_1 + \beta_1,\; \alpha_2 + \beta_2,\; \dots,\; \alpha_n + \beta_n\}. \tag{4}
\end{gather}
Hence for every eigenvalue $\gamma \in \sigma(S + T)$, step 4 provides an index $k \in \{1, \dots, n\}$ such that $\gamma = \alpha_k + \beta_k$, where $\alpha_k \in \sigma(S)$ and $\beta_k \in \sigma(T)$ by step 2.

---
### Part 2 (Eigenvalues of $ST$)
Because $A$ and $B$ are upper triangular with main diagonal entries $\alpha_1, \dots, \alpha_n$ and $\beta_1, \dots, \beta_n$, Part 1 of [[Proof of Subalgebra and Inverse Closure of Upper-Triangular Matrices|subalgebra and inverse closure of upper-triangular matrices]] certifies that $AB$ is upper triangular with main diagonal entries $\alpha_1 \beta_1, \dots, \alpha_n \beta_n$. By step 3 and [[Proof of Determination of Eigenvalues from an Upper-Triangular Matrix|determining eigenvalues from an upper-triangular matrix]] applied to $ST$:
$$
\begin{gather}
\sigma(ST) = \{\alpha_1 \beta_1,\; \alpha_2 \beta_2,\; \dots,\; \alpha_n \beta_n\}. \tag{5}
\end{gather}
Hence for every eigenvalue $\mu \in \sigma(ST)$, step 5 provides an index $k \in \{1, \dots, n\}$ such that $\mu = \alpha_k \beta_k$, where $\alpha_k \in \sigma(S)$ and $\beta_k \in \sigma(T)$ by step 2.
$$\textbf{Q.E.D.}$$
