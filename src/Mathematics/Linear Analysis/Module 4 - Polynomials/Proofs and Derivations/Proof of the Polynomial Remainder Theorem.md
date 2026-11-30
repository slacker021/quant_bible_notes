---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $p \in \mathcal{P}(\mathbb{F})$ ([[Chapter 1 - Span and Linear Independence]], [[Proof of Structure and Dimensionality of Polynomial Spaces]]), and let $\lambda \in \mathbb{F}$. Define the linear divisor $s \in \mathcal{P}(\mathbb{F})$ by $s(z) := z - \lambda$ for all $z \in \mathbb{F}$. Taking $p(z) := z^2 + 3$ and $\lambda := 2$ over $\mathbb{R}$—where $z^2 + 3 = (z - 2)(z + 2) + 7$ and $p(2) = 7$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Application of the Division Algorithm and Constant-Remainder Identification
Because the coefficient of $z^1$ in $s(z) = z - \lambda$ is $1_{\mathbb{F}} \neq 0_{\mathbb{F}}$, Proposition 2 of [[Proof of Structure and Dimensionality of Polynomial Spaces]] ensures $s \neq 0_{\mathcal{P}(\mathbb{F})}$ and $\deg s = 1$.

Applying [[Proof of the Division Algorithm for Polynomials]] to $p$ and $s$ yields unique polynomials $q, r \in \mathcal{P}(\mathbb{F})$ such that:
$$
\begin{gather}
p(z) = (z - \lambda)q(z) + r(z) \qquad \forall z \in \mathbb{F}, \qquad \text{and} \qquad \deg r < \deg s = 1. \tag{1}
\end{gather}
$$
Because $\deg r < 1$, either $r = 0_{\mathcal{P}(\mathbb{F})}$ (having $\deg r = -\infty$) or $\deg r = 0$. In either case, Proposition 2 of [[Proof of Structure and Dimensionality of Polynomial Spaces]] guarantees that $r$ is a constant polynomial: there exists a scalar $c \in \mathbb{F}$ such that $r(z) = c$ for every $z \in \mathbb{F}$.

Evaluating step 1 at $z = \lambda \in \mathbb{F}$ yields:
$$
\begin{gather}
p(\lambda) = (\lambda - \lambda)q(\lambda) + c = 0_{\mathbb{F}} \cdot q(\lambda) + c = c. \tag{2}
\end{gather}
$$
Substituting $r(z) = c = p(\lambda)$ from step 2 back into step 1 gives $p(z) = (z - \lambda)q(z) + p(\lambda)$ for all $z \in \mathbb{F}$, where $q$ is unique by the uniqueness clause of [[Proof of the Division Algorithm for Polynomials]].
$$\textbf{Q.E.D.}$$