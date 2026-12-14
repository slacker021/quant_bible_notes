---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]], let $V$ be a finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product space]] over $\mathbb{F}$ with additive identity $0_V \in V$, let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Self-Adjoint and Normal Operators|self-adjoint operator]] ($T^* = T$), and let $p \in \mathcal{P}(\mathbb{F})$ denote the [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial|minimal polynomial]] of $T$. Taking $V = \mathbb{R}^2$ with the Euclidean inner product and $T(x_1, x_2) := (x_1, -x_2)$—which satisfies $T^* = T$ and has minimal polynomial $p(z) = (z - 1)(z + 1)$ with $\lambda_1 = 1, \lambda_2 = -1 \in \mathbb{R}$—supplies an explicit **Non-Vacuity Witness** satisfying all hypotheses simultaneously.

---
### Boundary Case ($\dim V = 0$)
If $\dim V = 0$, then [[Proof of Uniqueness of Basis Classification|$V = \{0_V\}$]] and $I_V = 0_{\mathcal{L}(V)}$, so the minimal polynomial of $T$ is the constant monic polynomial $p(z) = 1$, which is the empty product ($m = 0$) of linear factors over $\mathbb{R}$. Assume henceforth that $V \neq \{0_V\}$, so $I_V \neq 0_{\mathcal{L}(V)}$ and $\deg p \ge 1$.

---
### Case 1: Complex Scalar Field ($\mathbb{F} = \mathbb{C}$)
Suppose $\mathbb{F} = \mathbb{C}$. Because $p \in \mathcal{P}(\mathbb{C})$ is monic with $m := \deg p \ge 1$, [[Proof of Unique Linear Factorization of Complex Polynomials|the unique linear factorization of complex polynomials]] guarantees the existence of scalars $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ such that:
$$
\begin{gather}
p(z) = (z - \lambda_1)\cdots(z - \lambda_m) \qquad \forall z \in \mathbb{C}. \tag{1}
\end{gather}
$$
For each $k \in \{1, \dots, m\}$, $\lambda_k$ is a zero of $p$. Because $V$ is a finite-dimensional vector space and $p$ is the minimal polynomial of $T$, [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial|the identification of eigenvalues with zeros of the minimal polynomial]] implies that $\lambda_k$ is an eigenvalue of $T$. Because $T$ is self-adjoint on the nonzero finite-dimensional inner product space $V$, [[Proof of Reality of Eigenvalues of Self-Adjoint Operators|the reality of eigenvalues of self-adjoint operators]] shows that every eigenvalue of $T$ belongs to $\mathbb{R}$. Hence $\lambda_1, \dots, \lambda_m \in \mathbb{R}$ in step 1.

---
### Case 2: Real Scalar Field ($\mathbb{F} = \mathbb{R}$)
Suppose $\mathbb{F} = \mathbb{R}$. Because $p \in \mathcal{P}(\mathbb{R})$ is monic with $\deg p \ge 1$, [[Proof of Unique Irreducible Factorization of Polynomials over R|the unique irreducible factorization of polynomials over $\mathbb{R}$]] guarantees the existence of nonnegative integers $m, N \ge 0$, real scalars $\lambda_1, \dots, \lambda_m \in \mathbb{R}$, and real coefficients $b_1, \dots, b_N, c_1, \dots, c_N \in \mathbb{R}$ satisfying $b_k^2 < 4c_k$ for every $k \in \{1, \dots, N\}$ such that:
$$
\begin{gather}
p(z) = (z - \lambda_1)\cdots(z - \lambda_m)(z^2 + b_1 z + c_1)\cdots(z^2 + b_N z + c_N) \qquad \forall z \in \mathbb{R}, \tag{2}
\end{gather}
$$
where $m = 0$ or $N = 0$ denotes the absence of the corresponding factors. [[Proof of Algebraic Properties of Operator Polynomial Evaluation|Evaluating $p$ at $T$]] yields:
$$
\begin{gather}
(T - \lambda_1 I_V)\cdots(T - \lambda_m I_V)(T^2 + b_1 T + c_1 I_V)\cdots(T^2 + b_N T + c_N I_V) = p(T) = 0_{\mathcal{L}(V)}. \tag{3}
\end{gather}
$$
Suppose for contradiction that $N > 0$. Because $T \in \mathcal{L}(V)$ is self-adjoint on the finite-dimensional inner product space $V$ and $b_N, c_N \in \mathbb{R}$ satisfy $b_N^2 < 4c_N$, [[Proof of Invertibility of Irreducible Real Quadratic Expressions in Self-Adjoint Operators|the invertibility of irreducible real quadratic expressions in self-adjoint operators]] implies that $T^2 + b_N T + c_N I_V$ is invertible. Composing both sides of step 3 on the right with $(T^2 + b_N T + c_N I_V)^{-1}$ gives $q(T) = 0_{\mathcal{L}(V)}$, where
$$
q(z) := (z - \lambda_1)\cdots(z - \lambda_m)(z^2 + b_1 z + c_1)\cdots(z^2 + b_{N-1} z + c_{N-1}) \in \mathcal{P}(\mathbb{R})
$$
is a monic polynomial of degree $\deg p - 2 < \deg p$. This contradicts the [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial|minimality of $\deg p$]] among nonzero monic polynomials annihilating $T$. Therefore $N = 0$, and step 2 reduces to $p(z) = (z - \lambda_1)\cdots(z - \lambda_m)$ with $\lambda_1, \dots, \lambda_m \in \mathbb{R}$ (and $m = \deg p \ge 1$).
$$\textbf{Q.E.D.}$$
