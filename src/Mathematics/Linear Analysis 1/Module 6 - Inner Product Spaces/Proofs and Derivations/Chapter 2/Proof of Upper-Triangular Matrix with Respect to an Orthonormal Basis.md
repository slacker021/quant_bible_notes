---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional inner product space over $\mathbb{F}$ with dimension $n := \dim V \ge 0$, unique [[Proof of Uniqueness of Additive Identity and Inverses|additive identity]] $0_V \in V$, inner product $\langle \cdot, \cdot \rangle$, and [[Chapter 1 - Inner Products and Norms|induced norm]] $\|\cdot\|$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$ with [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial|minimal polynomial]] $p_T \in \mathcal{P}(\mathbb{F})$. Taking the [[Proof of Algebraic Properties of Fn|coordinate space]] $V = \mathbb{F}^2$ over $\mathbb{F}$ with the Euclidean inner product, standard orthonormal basis $(e_1, e_2)$, and $T(x_1, x_2) := (3x_1 + x_2, 3x_2)$—where $\mathcal{M}\big(T, (e_1, e_2)\big) = \begin{pmatrix} 3 & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 3 \end{pmatrix}$ is upper triangular and $p_T(z) = (z - 3)^2$—supplies an explicit non-degenerate **Non-Vacuity Witness** satisfying both directions simultaneously.

---
### Boundary Case ($\dim V = 0$)
Suppose $\dim V = 0$. Then the empty list $()$ is a basis of $V$, so [[Proof that Span is the Smallest Containing Subspace|its span]] gives $V = \operatorname{span}(()) = \{0_V\}$ and hence $T = 0_{\mathcal{L}(\{0_V\})}$. The empty list $()$ is an [[Chapter 2 - Orthonormal Bases|orthonormal basis]] of $\{0_V\}$, with respect to which $T$ is represented by the empty $0$-by-$0$ matrix, which is vacuously [[Chapter 3 - Upper-Triangular Matrices|upper triangular]]. Simultaneously, $p_T = 1_{\mathbb{F}}$ (since $1_{\mathbb{F}}(T) = I_{\{0_V\}} = 0_{\mathcal{L}(\{0_V\})}$) splits vacuously as an empty product of linear factors ($m = 0$). Hence both sides of the equivalence hold. Assume henceforth that $n := \dim V \ge 1$.

---
### Forward Implication (Upper-Triangular Matrix wrt Orthonormal Basis $\implies$ $p_T$ Splits Over $\mathbb{F}$)
Suppose $T$ has an [[Chapter 3 - Upper-Triangular Matrices|upper-triangular]] [[Chapter 3 - Matrices|matrix]] $\mathcal{M}\big(T, (e_1, \dots, e_n)\big)$ with respect to some orthonormal basis $e_1, \dots, e_n$ of $V$. By definition, an orthonormal basis is in particular a [[Chapter 2 - Orthonormal Bases|basis]] of $V$, so $T$ has an upper-triangular matrix with respect to some basis of $V$. Applying the [[Proof of Minimal-Polynomial Splitting Criterion for Upper-Triangularizability|minimal-polynomial splitting criterion for upper-triangularizability]] yields an integer $m := \deg p_T \ge 1$ and scalars $\lambda_1, \dots, \lambda_m \in \mathbb{F}$ such that
$$
\begin{gather}
p_T(z) = (z - \lambda_1)(z - \lambda_2)\cdots(z - \lambda_m) \qquad (z \in \mathbb{F}). \tag{1}
\end{gather}
$$

---
### Converse Implication ($p_T$ Splits Over $\mathbb{F}$ $\implies$ Upper-Triangular Matrix wrt Orthonormal Basis)
Conversely, suppose $p_T(z) = (z - \lambda_1)\cdots(z - \lambda_m)$ for some $\lambda_1, \dots, \lambda_m \in \mathbb{F}$.
1. By the [[Proof of Minimal-Polynomial Splitting Criterion for Upper-Triangularizability|minimal-polynomial splitting criterion for upper-triangularizability]], there exists a basis $v_1, \dots, v_n$ of $V$ with respect to which $\mathcal{M}\big(T, (v_1, \dots, v_n)\big)$ is upper triangular.
2. Applying the [[Proof of Equivalent Flag Conditions for Upper-Triangular Matrices|equivalent flag conditions for upper-triangular matrices]] to $T$ and the basis $v_1, \dots, v_n$ guarantees that $\operatorname{span}(v_1, \dots, v_k)$ is invariant under $T$ for every $k \in \{1, \dots, n\}$.
3. Because $v_1, \dots, v_n$ is a [[Chapter 2 - Bases|basis]] of $V$, it is linearly independent in $V$. Applying the [[Proof of the Gram-Schmidt Procedure|Gram-Schmidt procedure]] to $v_1, \dots, v_n$ produces an orthonormal list $e_1, \dots, e_n$ in $V$ satisfying
$$
\begin{gather}
\operatorname{span}(e_1, \dots, e_k) = \operatorname{span}(v_1, \dots, v_k) \qquad \text{for every } k \in \{1, \dots, n\}. \tag{2}
\end{gather}
$$
4. Because $e_1, \dots, e_n$ is an orthonormal list of length $n = \dim V$, the [[Proof of Full-Length Orthonormal Lists Are Orthonormal Bases|full-length orthonormal list criterion]] ensures that $e_1, \dots, e_n$ is an orthonormal basis of $V$.
5. Combining item 2 with the span equality of step 2 shows that $\operatorname{span}(e_1, \dots, e_k)$ is invariant under $T$ for every $k \in \{1, \dots, n\}$. Applying the [[Proof of Equivalent Flag Conditions for Upper-Triangular Matrices|equivalent flag conditions]] to the basis $e_1, \dots, e_n$ establishes that $\mathcal{M}\big(T, (e_1, \dots, e_n)\big)$ is upper triangular.

Both implications hold, completing the proof.
$$\textbf{Q.E.D.}$$
