---
dg-publish: true
---
Let $p \in \mathcal{P}(\mathbb{R})$ be a [[Chapter 1 - Span and Linear Independence|polynomial]] with real coefficients whose [[Proof of Structure and Dimensionality of Polynomial Spaces|degree]] $n := \deg p$ is an odd positive integer ($n = 2k + 1$ for some integer $k \ge 0$). Taking $p(x) := x^3 + x - 2 \in \mathcal{P}(\mathbb{R})$ ($\deg p = 3$, with real zero $x = 1$) supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Parity Argument on the Real Irreducible Factorization
Because $n = \deg p$ is odd and positive, $n \ge 1$, so $p$ is nonconstant. By the [[Proof of Unique Irreducible Factorization of Polynomials over R|unique irreducible factorization of polynomials over $\mathbb{R}$]], $p$ admits a factorization:
$$
\begin{gather}
p(x) = c(x - \lambda_1)\cdots(x - \lambda_m)(x^2 + b_1 x + c_1)\cdots(x^2 + b_M x + c_M) \qquad \forall x \in \mathbb{R}, \tag{1}
\end{gather}
$$
where $m, M \ge 0$ are nonnegative integers, $c \in \mathbb{R} \setminus \{0\}$, $\lambda_1, \dots, \lambda_m \in \mathbb{R}$, $b_1, \dots, b_M, c_1, \dots, c_M \in \mathbb{R}$ with $b_j^2 < 4c_j$, and:
$$
\begin{gather}
m + 2M = n. \tag{2}
\end{gather}
$$
Suppose for contradiction that $m = 0$. Substituting $m = 0$ into step 2 yields $n = 2M$, contradicting the hypothesis that $n$ is odd. Therefore $m \ge 1$, so at least one real linear factor $(x - \lambda_1)$ with $\lambda_1 \in \mathbb{R}$ occurs in step 1. Evaluating step 1 at $x = \lambda_1$ gives $p(\lambda_1) = 0$, proving that $p$ has at least one zero in $\mathbb{R}$.
$$\textbf{Q.E.D.}$$