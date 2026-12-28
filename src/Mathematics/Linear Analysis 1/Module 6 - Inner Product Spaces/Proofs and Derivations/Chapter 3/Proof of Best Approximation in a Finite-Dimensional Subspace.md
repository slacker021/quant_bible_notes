---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be an arbitrary (not necessarily finite-dimensional) inner product space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, inner product $\langle \cdot, \cdot \rangle$, and [[Chapter 1 - Inner Products and Norms|induced norm]] $\|\cdot\|$, let $U \subseteq V$ be a finite-dimensional subspace so that the orthogonal projection $P_U \in \mathcal{L}(V)$ is [[Chapter 3 - Orthogonal Complements and Minimization Problems|well-defined]], and let $v \in V$ and $u \in U$ be arbitrary vectors. Taking $V = \mathbb{F}^2$ with the [[Proof of Algebraic Properties of Fn|Euclidean]] [[Chapter 1 - Inner Products and Norms|inner product]], $U := \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}))$, $v := (2, 3)$, and $u := (5, 0_{\mathbb{F}})$—where $P_U v = (2, 0_{\mathbb{F}})$ and $\|v - P_U v\| = \|(0_{\mathbb{F}}, 3)\| = 3 < 3\sqrt{2} = \|(-3, 3)\| = \|v - u\|$—supplies an explicit non-degenerate **Non-Vacuity Witness** satisfying all hypotheses.

---
### Boundary Case ($U = \{0_V\}$, Including $V = \{0_V\}$)
Suppose $U = \{0_V\}$. Then the sole vector in $U$ is $u = 0_V$, while the [[Proof of Algebraic and Metric Properties of Orthogonal Projections|algebraic and metric properties of orthogonal projections]] give $P_U v \in \operatorname{range} P_U = \{0_V\}$, forcing $P_U v = 0_V = u$. Thus $\|v - P_U v\| = \|v\| = \|v - u\|$ holds with equality precisely because $u = P_U v$. Assume henceforth that $U \neq \{0_V\}$.

---
### Best-Approximation Inequality and Uniqueness of the Minimizer
By the [[Proof of Algebraic and Metric Properties of Orthogonal Projections|algebraic and metric properties of orthogonal projections]], $P_U v \in \operatorname{range} P_U = U$ and $v - P_U v \in U^\perp$. Because $U$ is a subspace of $V$ containing both $P_U v$ and $u$, the [[Proof of the Subspace Criterion|subspace criterion]] ensures $-u = (-1_{\mathbb{F}})u \in U$ and hence $P_U v - u = P_U v + (-u) \in U$. By definition of the [[Chapter 3 - Orthogonal Complements and Minimization Problems|orthogonal complement]] $U^\perp$, $v - P_U v$ is orthogonal to $P_U v - u$:
$$
\langle v - P_U v, P_U v - u \rangle = 0_{\mathbb{F}}. \tag{1}
$$
Note that $v - u = (v - P_U v) + (P_U v - u)$ by [[Proof of Uniqueness of Additive Identity and Inverses|cancellation]] of $-P_U v + P_U v = 0_V$. Applying the [[Proof of the Pythagorean Theorem in Inner Product Spaces|Pythagorean Theorem]] to the orthogonal pair $(v - P_U v, P_U v - u)$ from equation 1 yields
$$
\|v - u\|^2 = \|(v - P_U v) + (P_U v - u)\|^2 = \|v - P_U v\|^2 + \|P_U v - u\|^2. \tag{2}
$$
By [[Proof of Elementary Properties of the Induced Norm|nonnegativity of the induced norm]], $\|P_U v - u\|^2 \ge 0$, so equation 2 implies
$$
\|v - P_U v\|^2 \le \|v - P_U v\|^2 + \|P_U v - u\|^2 = \|v - u\|^2. \tag{3}
$$
Because $\|v - P_U v\| \ge 0$ and $\|v - u\| \ge 0$ by [[Proof of Elementary Properties of the Induced Norm|nonnegativity of the induced norm]], taking nonnegative square roots preserves the inequality in step 3 and yields
$$
\|v - P_U v\| \le \|v - u\|. \tag{4}
$$

To characterize equality, observe that $\|v - P_U v\| = \|v - u\|$ holds if and only if $\|v - P_U v\|^2 = \|v - u\|^2$, since both norms are nonnegative. By equation 2, $\|v - P_U v\|^2 = \|v - u\|^2$ holds if and only if $\|P_U v - u\|^2 = 0$, which holds if and only if $\|P_U v - u\| = 0$. By [[Proof of Elementary Properties of the Induced Norm|definiteness of the induced norm]], $\|P_U v - u\| = 0$ holds if and only if $P_U v - u = 0_V$, which is [[Proof of Uniqueness of Additive Identity and Inverses|equivalent]] to $u = P_U v$.
$$\textbf{Q.E.D.}$$