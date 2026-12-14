---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $m \ge 0$ be a nonnegative integer, let $z_1, \dots, z_{m+1} \in \mathbb{F}$ be $m + 1$ pairwise distinct scalars, and let $w_1, \dots, w_{m+1} \in \mathbb{F}$ be arbitrary target scalars. Let $\mathcal{P}_m(\mathbb{F})$ be the [[Proof of Structure and Dimensionality of Polynomial Spaces|$(m+1)$-dimensional polynomial space]] (cf. [[Chapter 1 - Span and Linear Independence|span and linear independence]]) and $\mathbb{F}^{m+1}$ the [[Proof of Algebraic Properties of Fn|$(m+1)$-dimensional coordinate space]] (cf. [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar fields and coordinate spaces]]). Taking $m = 1$, $(z_1, z_2) = (0_{\mathbb{F}}, 1_{\mathbb{F}})$, and $(w_1, w_2) = (2, 5)$ gives the unique interpolant $p(z) = 2 + 3z \in \mathcal{P}_1(\mathbb{F})$, supplying an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($m = 0$)
When $m = 0$, $\mathcal{P}_0(\mathbb{F})$ consists solely of constant polynomials $p(z) = c \in \mathbb{F}$. The condition $p(z_1) = w_1$ holds if and only if $c = w_1$, so $p(z) := w_1$ is the unique polynomial in $\mathcal{P}_0(\mathbb{F})$ satisfying $p(z_1) = w_1$.

---
### Existence and Uniqueness via Equidimensional Linear Algebra ($m \ge 1$)
Assume henceforth that $m \ge 1$. Define the evaluation map $E : \mathcal{P}_m(\mathbb{F}) \to \mathbb{F}^{m+1}$ by:
$$
\begin{gather}
E(p) := \big(p(z_1), p(z_2), \dots, p(z_{m+1})\big) \qquad \forall p \in \mathcal{P}_m(\mathbb{F}). \tag{1}
\end{gather}
$$
1. **Linearity of $E$:** For any $p, q \in \mathcal{P}_m(\mathbb{F})$ and $\lambda \in \mathbb{F}$, pointwise operations in $\mathcal{P}_m(\mathbb{F})$ and coordinatewise operations in $\mathbb{F}^{m+1}$ give:
$$
\begin{align}
E(p + q) &= \big(p(z_1) + q(z_1), \dots, p(z_{m+1}) + q(z_{m+1})\big) = E(p) + E(q), \tag{2} \\[2mm]
E(\lambda p) &= \big(\lambda p(z_1), \dots, \lambda p(z_{m+1})\big) = \lambda E(p), \tag{3}
\end{align}
$$
   establishing that $E \in \mathcal{L}(\mathcal{P}_m(\mathbb{F}), \mathbb{F}^{m+1})$ is a [[Chapter 1 - Vector Space of Linear Maps|linear map]].
2. **Injectivity of $E$:** Suppose $p \in \operatorname{null} E$, so $E(p) = (0_{\mathbb{F}}, \dots, 0_{\mathbb{F}})$, meaning $p(z_k) = 0_{\mathbb{F}}$ for all $k \in \{1, \dots, m + 1\}$. Because $z_1, \dots, z_{m+1}$ are $m + 1$ distinct zeros of $p$ and $\deg p \le m$, the [[Proof of Finite-Point Polynomial Identity Principle|finite-point polynomial identity principle]] (applied to $p$ and $0_{\mathcal{P}_m(\mathbb{F})}$, or directly via the [[Proof of Degree Upper Bound on Polynomial Zeros|degree upper bound on polynomial zeros]]) forces $p = 0_{\mathcal{P}_m(\mathbb{F})}$. Thus $\operatorname{null} E = \{0_{\mathcal{P}_m(\mathbb{F})}\}$, so $E$ is injective by the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]].
3. **Invertibility via Equidimensionality:** Because $1, z, \dots, z^m$ is a [[Proof of Structure and Dimensionality of Polynomial Spaces|basis of $\mathcal{P}_m(\mathbb{F})$]] of length $m + 1$ and the [[Chapter 2 - Bases|standard basis]] of $\mathbb{F}^{m+1}$ also has length $m + 1$, both spaces have [[Chapter 3 - Dimension|dimension]] $\dim \mathcal{P}_m(\mathbb{F}) = m + 1 = \dim \mathbb{F}^{m+1}$. By the [[Proof of Equivalence of Invertibility Injectivity and Surjectivity on Equidimensional Spaces|equivalence of invertibility, injectivity, and surjectivity on equidimensional spaces]], injectivity of $E$ forces $E$ to be invertible (bijective). Consequently, for the target tuple $w := (w_1, \dots, w_{m+1}) \in \mathbb{F}^{m+1}$, there exists a unique polynomial $p \in \mathcal{P}_m(\mathbb{F})$ satisfying $E(p) = w$, that is, $p(z_k) = w_k$ for all $k \in \{1, \dots, m + 1\}$.

---
### Explicit Lagrange Interpolation Formula ($m \ge 1$)
For each $k \in \{1, \dots, m + 1\}$, the denominator $\prod_{j \neq k} (z_k - z_j)$ is a finite product of nonzero scalars in $\mathbb{F}$ because $z_1, \dots, z_{m+1}$ are pairwise distinct, making:
$$
\begin{gather}
L_k(z) := \prod_{\substack{j=1 \\ j \neq k}}^{m+1} \frac{z - z_j}{z_k - z_j} \tag{4}
\end{gather}
$$
a well-defined polynomial in $\mathcal{P}(\mathbb{F})$. By the [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|degree arithmetic of polynomials]], each $L_k$ is a product of $m$ degree-$1$ polynomials and therefore satisfies $\deg L_k = m$, so $L_k \in \mathcal{P}_m(\mathbb{F})$. Evaluating step 4 at each node $z_i$ ($1 \le i \le m + 1$) gives:
- If $i = k$, every factor in the product equals $\frac{z_k - z_j}{z_k - z_j} = 1_{\mathbb{F}}$, yielding $L_k(z_k) = 1_{\mathbb{F}}$.
- If $i \neq k$, the factor indexed by $j = i$ in step 4 equals $\frac{z_i - z_i}{z_k - z_i} = 0_{\mathbb{F}}$, yielding $L_k(z_i) = 0_{\mathbb{F}}$.

Define $p := \sum_{k=1}^{m+1} w_k L_k$. Because $\mathcal{P}_m(\mathbb{F})$ is a [[Proof of Structure and Dimensionality of Polynomial Spaces|subspace]] of $\mathcal{P}(\mathbb{F})$, $p \in \mathcal{P}_m(\mathbb{F})$. Moreover, for every $i \in \{1, \dots, m + 1\}$:
$$
\begin{gather}
p(z_i) = \sum_{k=1}^{m+1} w_k L_k(z_i) = w_i \cdot 1_{\mathbb{F}} + \sum_{k \neq i} w_k \cdot 0_{\mathbb{F}} = w_i. \tag{5}
\end{gather}
$$
By uniqueness of the solution to $E(p) = (w_1, \dots, w_{m+1})$ established above, step 5 confirms that $\sum_{k=1}^{m+1} w_k L_k$ is the unique polynomial in $\mathcal{P}_m(\mathbb{F})$ interpolating $(z_k, w_k)$ for $k = 1, \dots, m + 1$.
$$\textbf{Q.E.D.}$$