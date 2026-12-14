---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $n \ge 1$ be a positive integer, let $p(z) = a_0 + a_1 z + \cdots + a_{n-1} z^{n-1} + z^n \in \mathcal{P}(\mathbb{F})$ be a [[Chapter 1 - Polynomials and Factorization|monic polynomial]] of degree $n$, and let $T \in \mathcal{L}(\mathbb{F}^n)$ be the linear operator whose [[Chapter 3 - Matrices|matrix]] $\mathcal{M}(T)$ with respect to the [[Chapter 2 - Bases|standard basis]] $e_1, \dots, e_n$ of $\mathbb{F}^n$ is the companion matrix $C(p) \in \mathbb{F}^{n, n}$. Taking $n = 2$ over [[Proof of Algebraic Properties of Fn|$\mathbb{F}$]] with $p(z) := -3 + 2z + z^2$ and $C(p) = \begin{pmatrix} 0_{\mathbb{F}} & 3 \\ 1_{\mathbb{F}} & -2 \end{pmatrix}$—for which $Te_1 = e_2$ and $T^2 e_1 = Te_2 = 3e_1 - 2e_2$, yielding $p_T = p$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Case $n = 1$
If $n = 1$, the standard basis of $\mathbb{F}^1$ consists of $e_1 = (1_{\mathbb{F}})$, and the companion matrix is $C(p) = (-a_0) \in \mathbb{F}^{1, 1}$. By the [[Proof of Columns of Matrix of a Linear Map as Basis Image Coordinates|column-image characterization of the matrix of a linear map]], $T e_1 = -a_0 e_1$, so:
$$
\begin{gather}
a_0 e_1 = -T e_1. \tag{1}
\end{gather}
Because the single-element basis $e_1$ of $\mathbb{F}^1$ is linearly independent, the equation $c_0 e_1 = -T e_1$ has the unique solution $c_0 = a_0 \in \mathbb{F}^1$. By Part 3 of the [[Proof of Krylov Subspace Stabilization and Minimal Polynomial Computation|Krylov subspace stabilization and minimal polynomial computation theorem]] applied with $v = e_1$ and $n = 1$, the minimal polynomial of $T$ is $p_T(z) = a_0 + z = p(z)$.

---
### Case $n \ge 2$
Assume $n \ge 2$. By the [[Proof of Columns of Matrix of a Linear Map as Basis Image Coordinates|column-image characterization of the matrix of a linear map]] and the definition of the companion matrix $C(p)$, the columns of $C(p)$ specify the action of $T$ on the standard basis $e_1, \dots, e_n$ of $\mathbb{F}^n$:
$$
\begin{gather}
T e_k = e_{k+1} \quad \text{for } 1 \le k \le n - 1, \qquad \text{and} \qquad T e_n = -\sum_{j=0}^{n-1} a_j e_{j+1}. \tag{2}
\end{gather}
First verify by induction on $k \in \{0, 1, \dots, n - 1\}$ that $T^k e_1 = e_{k+1}$:
- *Base Case ($k = 0$):* $T^0 e_1 = I_{\mathbb{F}^n} e_1 = e_1 = e_{0+1}$.
- *Inductive Step:* Assume $T^k e_1 = e_{k+1}$ for some $k \in \{0, 1, \dots, n - 2\}$. Since $1 \le k + 1 \le n - 1$, step 2 gives:
$$
\begin{gather}
T^{k+1} e_1 = T(T^k e_1) = T e_{k+1} = e_{k+2}. \tag{3}
\end{gather}
By step 3, $T^k e_1 = e_{k+1}$ for all $k \in \{0, 1, \dots, n - 1\}$. Applying $T$ once more to $T^{n-1} e_1 = e_n$ and substituting step 2 yields:
$$
\begin{gather}
T^n e_1 = T(T^{n-1} e_1) = T e_n = -\sum_{j=0}^{n-1} a_j e_{j+1} = -\sum_{j=0}^{n-1} a_j T^j e_1. \tag{4}
\end{gather}
Rearranging step 4 gives:
$$
\begin{gather}
a_0 e_1 + a_1 T e_1 + \cdots + a_{n-1} T^{n-1} e_1 = -T^n e_1. \tag{5}
\end{gather}
Because the list $e_1, T e_1, \dots, T^{n-1} e_1$ equals the [[Chapter 2 - Bases|standard basis]] $e_1, e_2, \dots, e_n$ of $\mathbb{F}^n$, it is linearly independent. By the [[Proof of the Unique Representation Criterion for a Basis|unique representation criterion for a basis]], $(c_0, c_1, \dots, c_{n-1}) = (a_0, a_1, \dots, a_{n-1})$ is the unique solution in $\mathbb{F}^n$ to $c_0 e_1 + c_1 T e_1 + \cdots + c_{n-1} T^{n-1} e_1 = -T^n e_1$ satisfying step 5. Applying Part 3 of the [[Proof of Krylov Subspace Stabilization and Minimal Polynomial Computation|Krylov subspace stabilization and minimal polynomial computation theorem]] with $v = e_1$ concludes that the minimal polynomial of $T$ is:
$$
\begin{gather}
p_T(z) = a_0 + a_1 z + \cdots + a_{n-1} z^{n-1} + z^n = p(z). \tag{6}
\end{gather}
$$\textbf{Q.E.D.}$$
