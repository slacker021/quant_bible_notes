---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be an arbitrary vector space over $\mathbb{F}$, let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$, and let $S \in \mathcal{L}(V)$ be an [[Chapter 4 - Invertibility and Isomorphisms|invertible operator]] with inverse $S^{-1} \in \mathcal{L}(V)$. By the [[Proof of Structure and Dimensionality of Polynomial Spaces|structure and dimensionality of polynomial spaces]], every $p \in \mathcal{P}(\mathbb{F})$ possesses unique coefficients $a_0, \dots, a_m \in \mathbb{F}$ (and padding with trailing zero coefficients $0_{\mathbb{F}}$ leaves $\sum_{k=0}^M a_k T^k$ unchanged since $0_{\mathbb{F}} T^k = 0_{\mathcal{L}(V)}$ by the [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]]), so $\Phi_T(p) := p(T) \in \mathcal{L}(V)$ is a well-defined function $\Phi_T : \mathcal{P}(\mathbb{F}) \to \mathcal{L}(V)$. Taking [[Proof of Algebraic Properties of Fn|$V = \mathbb{F}^2$]] over $\mathbb{F}$ with $T(x_1, x_2) := (x_1, 2x_2)$, $S(x_1, x_2) := (x_1 + x_2, x_2)$, $p(z) := z - 1_{\mathbb{F}}$, and $q(z) := z - 2$—where $(pq)(T) = p(T)q(T) = 0_{\mathcal{L}(\mathbb{F}^2)}$ and $p(STS^{-1}) = S p(T) S^{-1}$—supplies an explicit non-degenerate witness satisfying the hypotheses of all three parts simultaneously.

---
### Part 1 (Linearity of $\Phi_T$)
Let $p, q \in \mathcal{P}(\mathbb{F})$ and $\lambda \in \mathbb{F}$ be arbitrary. Choosing a common upper index $M := \max\{\deg p, \deg q, 0\}$ (with $\deg 0_{\mathcal{P}(\mathbb{F})} := -\infty$ as in the [[Chapter 1 - Span and Linear Independence|linear independence]] and [[Chapter 1 - Polynomials and Factorization|polynomial]] conventions), write:
$$
\begin{gather}
p(z) = \sum_{k=0}^M a_k z^k, \qquad q(z) = \sum_{k=0}^M b_k z^k \qquad \text{for all } z \in \mathbb{F}, \tag{1}
\end{gather}
$$
where $a_k, b_k \in \mathbb{F}$ for $0 \le k \le M$. Under the [[Proof of Structure and Dimensionality of Polynomial Spaces|pointwise vector space operations]] in $\mathcal{P}(\mathbb{F})$, $(p + q)(z) = \sum_{k=0}^M (a_k + b_k) z^k$ and $(\lambda p)(z) = \sum_{k=0}^M (\lambda a_k) z^k$ for all $z \in \mathbb{F}$. Using the [[Proof of Vector Space Structure of the Space of Linear Maps|vector space axioms]] in $\mathcal{L}(V)$:
$$
\begin{align}
\Phi_T(p + q) &= (p + q)(T) = \sum_{k=0}^M (a_k + b_k) T^k = \sum_{k=0}^M a_k T^k + \sum_{k=0}^M b_k T^k = p(T) + q(T) = \Phi_T(p) + \Phi_T(q), \tag{2} \\[2mm]
\Phi_T(\lambda p) &= (\lambda p)(T) = \sum_{k=0}^M (\lambda a_k) T^k = \lambda \sum_{k=0}^M a_k T^k = \lambda p(T) = \lambda \Phi_T(p). \tag{3}
\end{align}
$$
Step 2 and step 3 verify additivity and homogeneity, proving $\Phi_T \in \mathcal{L}\big(\mathcal{P}(\mathbb{F}), \mathcal{L}(V)\big)$.

---
### Part 2 (Multiplicativity and Commutativity)
Let $p, q \in \mathcal{P}(\mathbb{F})$ be arbitrary, represented as $p(z) = \sum_{j=0}^m a_j z^j$ and $q(z) = \sum_{k=0}^n b_k z^k$ for nonnegative integers $m, n \ge 0$ and coefficients $a_j, b_k \in \mathbb{F}$. By the [[Chapter 1 - Polynomials and Factorization|definition of polynomial multiplication]], the pointwise product $pq \in \mathcal{P}(\mathbb{F})$ satisfies:
$$
\begin{gather}
(pq)(z) = p(z)q(z) = \left(\sum_{j=0}^m a_j z^j\right)\left(\sum_{k=0}^n b_k z^k\right) = \sum_{j=0}^m \sum_{k=0}^n a_j b_k z^{j+k} = \sum_{r=0}^{m+n} \left(\sum_{\substack{j+k=r \\ 0 \le j \le m,\, 0 \le k \le n}} a_j b_k\right) z^r \qquad \forall z \in \mathbb{F}. \tag{4}
\end{gather}
$$
Evaluating step 4 at $T$, applying [[Proof of Exponent Laws for Linear Operators|the exponent law]] $T^{j+k} = T^j T^k$, and invoking [[Proof of Algebraic Properties of Products of Linear Maps|left/right distributivity and scalar bilinearity]] of operator composition in $\mathcal{L}(V)$ gives:
$$
\begin{align}
(pq)(T) &= \sum_{r=0}^{m+n} \left(\sum_{\substack{j+k=r \\ 0 \le j \le m,\, 0 \le k \le n}} a_j b_k\right) T^r = \sum_{j=0}^m \sum_{k=0}^n a_j b_k T^{j+k} \nonumber \\[2mm]
&= \sum_{j=0}^m \sum_{k=0}^n (a_j T^j)(b_k T^k) = \left(\sum_{j=0}^m a_j T^j\right)\left(\sum_{k=0}^n b_k T^k\right) = p(T)q(T). \tag{5}
\end{align}
$$
Because [[Chapter 1 - Scalar Fields and Coordinate Spaces|multiplication in the scalar field]] $\mathbb{F}$ is commutative, $(pq)(z) = p(z)q(z) = q(z)p(z) = (qp)(z)$ for all $z \in \mathbb{F}$, so $pq = qp$ in $\mathcal{P}(\mathbb{F})$. Applying step 5 twice yields:
$$
\begin{gather}
p(T)q(T) = (pq)(T) = (qp)(T) = q(T)p(T). \tag{6}
\end{gather}
$$
Step 5 and step 6 establish $(pq)(T) = p(T)q(T) = q(T)p(T)$.

---
### Part 3 (Similarity Equivariance)
Let $S \in \mathcal{L}(V)$ be invertible with inverse $S^{-1} \in \mathcal{L}(V)$ satisfying [[Proof of Uniqueness and Algebraic Laws of Operator Inverses|$S^{-1}S = SS^{-1} = I_V$]]. First prove by induction on $k \ge 0$ that $(STS^{-1})^k = S T^k S^{-1}$:
- *Base Case ($k = 0$):* $(STS^{-1})^0 = I_V = S S^{-1} = S I_V S^{-1} = S T^0 S^{-1}$.
- *Inductive Step:* Assume $(STS^{-1})^k = S T^k S^{-1}$ for a fixed $k \ge 0$. Using [[Proof of Algebraic Properties of Products of Linear Maps|associativity of composition]] and $S^{-1} S = I_V$:
$$
\begin{gather}
(STS^{-1})^{k+1} = (STS^{-1})(STS^{-1})^k = (STS^{-1})(S T^k S^{-1}) = S T (S^{-1} S) T^k S^{-1} = S (T T^k) S^{-1} = S T^{k+1} S^{-1}. \tag{7}
\end{gather}
$$
Now let $p \in \mathcal{P}(\mathbb{F})$ be arbitrary, written $p(z) = \sum_{k=0}^m a_k z^k$ ($m \ge 0$). Substituting step 7 and applying [[Proof of Algebraic Properties of Products of Linear Maps|repeated distributivity and scalar compatibility]] of composition yields:
$$
\begin{align}
p(STS^{-1}) &= \sum_{k=0}^m a_k (STS^{-1})^k = \sum_{k=0}^m a_k (S T^k S^{-1}) \nonumber \\[2mm]
&= S \left(\sum_{k=0}^m a_k T^k\right) S^{-1} = S p(T) S^{-1}. \tag{8}
\end{align}
$$
Step 8 establishes similarity equivariance.
$$\textbf{Q.E.D.}$$