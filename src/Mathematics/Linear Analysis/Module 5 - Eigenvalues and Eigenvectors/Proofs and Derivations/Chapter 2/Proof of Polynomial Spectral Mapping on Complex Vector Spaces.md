---
dg-publish: true
---
Let $V$ be a vector space over $\mathbb{C}$ with [[Proof of Uniqueness of Additive Identity and Inverses|additive identity]] $0_V \in V$, let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|complex-linear operator]] on $V$, and let $p \in \mathcal{P}(\mathbb{C})$ be a [[Chapter 1 - Polynomials and Factorization|complex polynomial]]. Assume that either $V$ is finite-dimensional or $p$ is nonconstant ($\deg p \ge 1$). Taking the [[Proof of Algebraic Properties of Fn|coordinate space]] $V = \mathbb{C}^2$ over $\mathbb{C}$ with $T(z_1, z_2) := (z_1, 2z_2)$ and $p(z) := z^2$—where $\sigma(T) = \{1_{\mathbb{C}}, 2\}$ and $\sigma\big(p(T)\big) = \{1_{\mathbb{C}}, 4\} = p\big(\sigma(T)\big)$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Reverse Inclusion ($p(\sigma(T)) \subseteq \sigma(p(T))$)
Let $\alpha \in p(\sigma(T))$ be arbitrary, so there exists $\lambda \in \sigma(T)$ such that $\alpha = p(\lambda)$. By item 3 of the [[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials|invariance of null spaces, ranges, and subspaces under operator polynomials]], $p(\lambda) \in \sigma\big(p(T)\big)$; hence $\alpha \in \sigma\big(p(T)\big)$, proving $p\big(\sigma(T)\big) \subseteq \sigma\big(p(T)\big)$.

---
### Forward Inclusion ($\sigma(p(T)) \subseteq p(\sigma(T))$)
Let $\alpha \in \sigma\big(p(T)\big)$ be arbitrary. By the [[Chapter 1 - Invariant Subspaces|definition of an eigenvalue and eigenvector of a linear operator]], there exists a nonzero vector $v \in V \setminus \{0_V\}$ such that:
$$
\begin{gather}
p(T)v = \alpha v, \qquad \text{equivalently} \qquad \big(p(T) - \alpha I_V\big)v = 0_V. \tag{1}
\end{gather}
Note that the existence of $v \neq 0_V$ forces $V \neq \{0_V\}$. Define $q \in \mathcal{P}(\mathbb{C})$ by $q(z) := p(z) - \alpha$ for all $z \in \mathbb{C}$. By part 1 of the [[Proof of Algebraic Properties of Operator Polynomial Evaluation|algebraic properties of operator polynomial evaluation]], step 1 reads:
$$
\begin{gather}
q(T)v = 0_V. \tag{2}
\end{gather}
Consider two exhaustive cases for the degree of $p$:

1. **Case 1 ($p$ is constant, so $V$ is finite-dimensional):**
   If $p$ is constant, write $p(z) := c$ for all $z \in \mathbb{C}$ ($c \in \mathbb{C}$). By the standing hypothesis, $V$ must be finite-dimensional, and because $v \in V \setminus \{0_V\}$, $\dim V \ge 1$. Moreover, $q(z) = c - \alpha$, so step 2 reads $(c - \alpha)v = 0_V$. Because $v \neq 0_V$, the [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]] force $c - \alpha = 0_{\mathbb{C}}$, i.e., $\alpha = c$. By the [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces|existence of eigenvalues on finite-dimensional complex vector spaces]], $T$ possesses at least one eigenvalue $\lambda \in \sigma(T)$. Then $p(\lambda) = c = \alpha$, placing $\alpha \in p\big(\sigma(T)\big)$.

2. **Case 2 ($p$ is nonconstant, so $\deg p = \deg q = m \ge 1$):**
   Because $\deg q = m \ge 1$, the [[Proof of Unique Linear Factorization of Complex Polynomials|Fundamental Theorem of Algebra]] yields a nonzero scalar $c \in \mathbb{C} \setminus \{0_{\mathbb{C}}\}$ and complex scalars $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ such that:
$$
\begin{gather}
q(z) = c(z - \lambda_1)(z - \lambda_2)\cdots(z - \lambda_m) \qquad \text{for all } z \in \mathbb{C}. \tag{3}
\end{gather}
   Evaluating step 3 at $T$ via part 2 of the [[Proof of Algebraic Properties of Operator Polynomial Evaluation|algebraic properties of operator polynomial evaluation]] and applying the result to $v$ via step 2 gives:
$$
\begin{gather}
0_V = q(T)v = c(T - \lambda_1 I_V)(T - \lambda_2 I_V)\cdots(T - \lambda_m I_V)v. \tag{4}
\end{gather}
   Multiplying step 4 by $c^{-1} \in \mathbb{C} \setminus \{0_{\mathbb{C}}\}$ yields:
$$
\begin{gather}
(T - \lambda_1 I_V)(T - \lambda_2 I_V)\cdots(T - \lambda_m I_V)v = 0_V. \tag{5}
\end{gather}
   If every operator $T - \lambda_k I_V$ ($1 \le k \le m$) were injective, then repeated application of the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]] to step 5 (successively peeling off $T - \lambda_1 I_V$, then $T - \lambda_2 I_V$, down to $T - \lambda_m I_V$) would force $v = 0_V$, contradicting $v \neq 0_V$. Therefore, at least one operator $T - \lambda_k I_V$ ($1 \le k \le m$) fails to be injective. By the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]], there exists $w \in V \setminus \{0_V\}$ with $(T - \lambda_k I_V)w = 0_V$, meaning $\lambda_k \in \sigma(T)$. Finally, evaluating step 3 at $z = \lambda_k$ gives $p(\lambda_k) - \alpha = q(\lambda_k) = 0_{\mathbb{C}}$, so $\alpha = p(\lambda_k) \in p\big(\sigma(T)\big)$.

Combining both cases proves $\sigma\big(p(T)\big) \subseteq p\big(\sigma(T)\big)$, establishing $\sigma\big(p(T)\big) = p\big(\sigma(T)\big)$.
$$\textbf{Q.E.D.}$$
