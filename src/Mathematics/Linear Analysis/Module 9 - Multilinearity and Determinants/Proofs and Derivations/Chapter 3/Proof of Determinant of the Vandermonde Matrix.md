---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $n \ge 2$ be an integer, and let $\beta_1, \dots, \beta_n \in \mathbb{F}$. Let $A \in \mathbb{F}^{n,n}$ be the Vandermonde matrix defined by $A_{j,k} := \beta_j^{k-1}$ for all $j, k \in \{1, \dots, n\}$ (with $\beta_j^0 := 1$):
$$
A = \begin{pmatrix}
1 & \beta_1 & \beta_1^2 & \cdots & \beta_1^{n-1} \\
1 & \beta_2 & \beta_2^2 & \cdots & \beta_2^{n-1} \\
\vdots & \vdots & \vdots & \ddots & \vdots \\
1 & \beta_n & \beta_n^2 & \cdots & \beta_n^{n-1}
\end{pmatrix}.
$$

Taking $n = 2$, $\beta_1 = 1$, and $\beta_2 = 3$ supplies an explicit **Non-Vacuity Witness**: $A = \begin{pmatrix} 1 & 1 \\ 1 & 3 \end{pmatrix}$ has $\det A = 3 - 1 = 2 = \prod_{1 \le j < k \le 2} (\beta_k - \beta_j) \neq 0$.

---
### Operator-Matrix Formulation on $\mathcal{P}_{n-1}(\mathbb{F})$
Let $(1, z, \dots, z^{n-1})$ be the [[Chapter 2 - Bases|standard basis]] of the [[Chapter 1 - Polynomials and Factorization|polynomial space]] $\mathcal{P}_{n-1}(\mathbb{F})$, and let $(e_1, \dots, e_n)$ be the standard basis of $\mathbb{F}^n$. Define $S : \mathcal{P}_{n-1}(\mathbb{F}) \to \mathbb{F}^n$ by
$$
S(p) := \bigl(p(\beta_1), \dots, p(\beta_n)\bigr) \quad \text{for all } p \in \mathcal{P}_{n-1}(\mathbb{F}).
$$
For any $p, q \in \mathcal{P}_{n-1}(\mathbb{F})$ and $\lambda \in \mathbb{F}$, $(p + \lambda q)(\beta_j) = p(\beta_j) + \lambda q(\beta_j)$ for each $j \in \{1, \dots, n\}$, so $S(p + \lambda q) = S(p) + \lambda S(q)$; hence $S \in \mathcal{L}(\mathcal{P}_{n-1}(\mathbb{F}), \mathbb{F}^n)$ is a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. Evaluating $S$ on each basis polynomial $z^{k-1}$ ($k \in \{1, \dots, n\}$) gives $S(z^{k-1}) = (\beta_1^{k-1}, \dots, \beta_n^{k-1}) = \sum_{j=1}^n \beta_j^{k-1} e_j$, so by the [[Chapter 3 - Matrices|matrix of a linear map]],
$$
A = \mathcal{M}\bigl(S, (1, z, \dots, z^{n-1}), (e_1, \dots, e_n)\bigr). \tag{1}
$$

Next, define a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] $T \in \mathcal{L}(\mathcal{P}_{n-1}(\mathbb{F}))$ by specifying its values on the basis $(1, z, \dots, z^{n-1})$: set $T(1) := 1$, and for each $k \in \{1, \dots, n - 1\}$, set
$$
T(z^k) := \prod_{r=1}^k (z - \beta_r) = (z - \beta_1)(z - \beta_2)\cdots(z - \beta_k). \tag{2}
$$
For every $k \in \{1, \dots, n - 1\}$, the polynomial $T(z^k)$ is monic of degree $k \le n - 1$, so $T(z^k) \in \mathcal{P}_{n-1}(\mathbb{F})$ and $T(z^k) = z^k + \sum_{m=0}^{k-1} b_{m,k} z^m$ for some scalars $b_{0,k}, \dots, b_{k-1,k} \in \mathbb{F}$. Consequently, the matrix
$$
B := \mathcal{M}\bigl(T, (1, z, \dots, z^{n-1})\bigr) \in \mathbb{F}^{n,n}
$$
is upper-triangular with every diagonal entry equal to $1$. By the [[Chapter 3 - Determinants|determinant of an upper-triangular matrix]], $\det B = 1^n = 1$.

---
### Lower-Triangular Reduction and Determinant Evaluation
Let $C := \mathcal{M}\bigl(ST, (1, z, \dots, z^{n-1}), (e_1, \dots, e_n)\bigr) \in \mathbb{F}^{n,n}$. By the [[Chapter 3 - Matrices|matrix of a composition of linear maps]] and step 1, $C = AB$. [[Chapter 3 - Determinants|Multiplicativity of the determinant]] therefore gives
$$
\det A = (\det A)(\det B) = \det(AB) = \det C. \tag{3}
$$

Compute the entries of $C$ directly from the definitions of $S$ and $T$:
- For $k = 1$, the first column of $C$ is $(ST)(1) = S(1) = (1, \dots, 1)^t$, so $C_{j,1} = 1$ for every $j \in \{1, \dots, n\}$.
- For $k \in \{2, \dots, n\}$, the $k$-th column of $C$ is $(ST)(z^{k-1}) = S\bigl(T(z^{k-1})\bigr)$, whose $j$-th entry ($j \in \{1, \dots, n\}$) is given by step 2 as
  $$
  C_{j,k} = \bigl(T(z^{k-1})\bigr)(\beta_j) = \prod_{r=1}^{k-1} (\beta_j - \beta_r). \tag{4}
  $$
  Whenever $1 \le j < k \le n$, the index $r = j$ lies in $\{1, \dots, k - 1\}$, so the factor $(\beta_j - \beta_j) = 0$ appears in step 4 and hence $C_{j,k} = 0$.

Thus $C$ is the lower-triangular matrix
$$
C = \begin{pmatrix}
1 & 0 & 0 & \cdots & 0 \\
1 & \beta_2 - \beta_1 & 0 & \cdots & 0 \\
1 & \beta_3 - \beta_1 & (\beta_3 - \beta_1)(\beta_3 - \beta_2) & \cdots & 0 \\
\vdots & \vdots & \vdots & \ddots & \vdots \\
1 & \beta_n - \beta_1 & (\beta_n - \beta_1)(\beta_n - \beta_2) & \cdots & \prod_{r=1}^{n-1} (\beta_n - \beta_r)
\end{pmatrix}.
$$
Since $C$ is lower-triangular, its transpose $C^t$ is upper-triangular with diagonal entries $C_{1,1} = 1$ and $C_{k,k} = \prod_{j=1}^{k-1} (\beta_k - \beta_j)$ for $k \in \{2, \dots, n\}$. Applying the [[Chapter 3 - Determinants|determinant of a transpose and of an upper-triangular matrix]] together with step 3 yields
$$
\det A = \det C = \det(C^t) = \prod_{k=1}^n C_{k,k} = 1 \cdot \prod_{k=2}^n \prod_{j=1}^{k-1} (\beta_k - \beta_j) = \prod_{1 \le j < k \le n} (\beta_k - \beta_j).
$$

$$
\textbf{Q.E.D.}
$$
