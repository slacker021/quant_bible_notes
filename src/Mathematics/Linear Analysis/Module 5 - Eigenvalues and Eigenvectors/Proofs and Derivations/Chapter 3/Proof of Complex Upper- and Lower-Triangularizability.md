---
dg-publish: true
---
Let $V$ be a finite-dimensional vector space over [[Chapter 1 - Scalar Fields and Coordinate Spaces|$\mathbb{C}$]] with $n := \dim V \ge 0$ and [[Proof of Uniqueness of Additive Identity and Inverses|additive identity]] $0_V \in V$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$. Taking $V = \mathbb{C}^2$ [[Proof of Algebraic Properties of Fn|over $\mathbb{C}$]] with $T(z_1, z_2) := (-z_2, z_1)$—where $\mathcal{M}\big(T, ((1, -i), (1, i))\big) = \begin{pmatrix} i & 0 \\ 0 & -i \end{pmatrix}$ is upper triangular and $\mathcal{M}\big(T, ((1, i), (1, -i))\big) = \begin{pmatrix} -i & 0 \\ 0 & i \end{pmatrix}$ is lower triangular—supplies an explicit non-degenerate witness satisfying both parts simultaneously.

---
### Boundary Case ($\dim V = 0$)
If $n = \dim V = 0$, then the unique empty $0$-by-$0$ matrix representing $T$ with respect to the empty basis of $V = \{0_V\}$ is vacuously both [[Chapter 3 - Upper-Triangular Matrices|upper triangular]] and lower triangular. Assume henceforth that $n \ge 1$.

---
### Part 1 (Existence of an Upper-Triangular Matrix)
By the [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial|existence, uniqueness, and degree bound of the minimal polynomial]], $T$ possesses a minimal polynomial $p_T \in \mathcal{P}(\mathbb{C})$ with $\deg p_T \ge 1$ (since $n \ge 1$ implies $I_V \neq 0_{\mathcal{L}(V)}$). By part (b) of the [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial|identification of eigenvalues with zeros of the minimal polynomial]] (which invokes the [[Proof of Unique Linear Factorization of Complex Polynomials|unique linear factorization of complex polynomials]]), there exist scalars $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ ($m := \deg p_T \ge 1$) such that:
$$
\begin{gather}
p_T(z) = (z - \lambda_1)(z - \lambda_2)\cdots(z - \lambda_m) \qquad \text{for all } z \in \mathbb{C}. \tag{1}
\end{gather}
By step 1 and the [[Proof of Minimal-Polynomial Splitting Criterion for Upper-Triangularizability|minimal-polynomial splitting criterion for upper-triangularizability]], there exists a basis $v_1, \dots, v_n$ of $V$ with respect to which $\mathcal{M}\big(T, (v_1, \dots, v_n)\big)$ is upper triangular.

---
### Part 2 (Existence of a Lower-Triangular Matrix)
Let $v_1, \dots, v_n$ be the basis of $V$ produced in Part 1, and define the reversed ordered list $w_1, \dots, w_n$ by:
$$
\begin{gather}
w_k := v_{n + 1 - k} \qquad \text{for each } k \in \{1, \dots, n\}. \tag{2}
\end{gather}
Because reordering a basis preserves [[Chapter 1 - Span and Linear Independence|spanning and linear independence]] as a [[Chapter 2 - Bases|basis]], $w_1, \dots, w_n$ is a basis of $V$. Fix an arbitrary index $k \in \{1, \dots, n\}$ and set $j := n + 1 - k \in \{1, \dots, n\}$. Because $\mathcal{M}\big(T, (v_1, \dots, v_n)\big)$ is upper triangular, the [[Proof of Equivalent Flag Conditions for Upper-Triangular Matrices|equivalent flag conditions for upper-triangular matrices]] and step 2 yield:
$$
\begin{gather}
T w_k = T v_j \in \operatorname{span}(v_1, \dots, v_j) = \operatorname{span}(w_n, w_{n-1}, \dots, w_k) = \operatorname{span}(w_k, \dots, w_n). \tag{3}
\end{gather}
Because step 3 holds for every $k \in \{1, \dots, n\}$, the [[Proof of Equivalent Flag Conditions for Lower-Triangular Matrices|equivalent flag conditions for lower-triangular matrices]] imply that $\mathcal{M}\big(T, (w_1, \dots, w_n)\big)$ is lower triangular.
$$\textbf{Q.E.D.}$$