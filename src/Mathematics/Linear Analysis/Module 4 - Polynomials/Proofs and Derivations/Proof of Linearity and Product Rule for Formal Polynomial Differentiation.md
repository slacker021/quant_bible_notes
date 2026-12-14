---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $\mathcal{P}(\mathbb{F})$ denote the [[Proof of Structure and Dimensionality of Polynomial Spaces|polynomial vector space]] over $\mathbb{F}$ (a [[Chapter 1 - Span and Linear Independence|vector space]] spanned by monomials), and let $D : \mathcal{P}(\mathbb{F}) \to \mathcal{P}(\mathbb{F})$ be the formal differentiation operator assigning to each $p(z) = \sum_{k=0}^m a_k z^k \in \mathcal{P}(\mathbb{F})$ its formal derivative $D(p) = p'(z) := \sum_{k=1}^m k a_k z^{k-1}$ (with $p' := 0_{\mathcal{P}(\mathbb{F})}$ when $m = 0$ or $p = 0_{\mathcal{P}(\mathbb{F})}$). Taking $p(z) := z^2 + 1_{\mathbb{F}}$, $q(z) := z^3$, and $\lambda := 3 \in \mathbb{F}$—where $(p + q)'(z) = 2z + 3z^2 = p'(z) + q'(z)$, $(\lambda p)'(z) = 6z = \lambda p'(z)$, and $(pq)'(z) = (z^5 + z^3)' = 5z^4 + 3z^2 = (2z)(z^3) + (z^2 + 1)(3z^2) = p'(z)q(z) + p(z)q'(z)$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

Notice first that $D$ is well-defined: by [[Proof of Structure and Dimensionality of Polynomial Spaces|unique coefficient representation of polynomials]], the coefficients of $p \in \mathcal{P}(\mathbb{F})$ are uniquely determined, and padding $p(z) = \sum_{k=0}^N a_k z^k$ with zero coefficients $a_k = 0_{\mathbb{F}}$ for $k > \deg p$ leaves $\sum_{k=1}^N k a_k z^{k-1}$ unchanged because $k \cdot 0_{\mathbb{F}} = 0_{\mathbb{F}}$.

---
### Linearity of Formal Differentiation (Item 1)
Let $p, q \in \mathcal{P}(\mathbb{F})$ and $\lambda \in \mathbb{F}$ be arbitrary. Choose a common integer bound $N \ge \max(0, \deg p, \deg q)$ (taking $\max$ over finite integers by replacing $-\infty$ with $0$), and write $p(z) = \sum_{k=0}^N a_k z^k$ and $q(z) = \sum_{k=0}^N b_k z^k$ for unique coefficients $a_k, b_k \in \mathbb{F}$. Then $(p + q)(z) = \sum_{k=0}^N (a_k + b_k) z^k$ and $(\lambda p)(z) = \sum_{k=0}^N (\lambda a_k) z^k$ for all $z \in \mathbb{F}$. Applying the definition of $D$ and distributivity in $\mathbb{F}$ yields for all $z \in \mathbb{F}$:
$$
\begin{align}
(p + q)'(z) &= \sum_{k=1}^N k(a_k + b_k) z^{k-1} = \sum_{k=1}^N k a_k z^{k-1} + \sum_{k=1}^N k b_k z^{k-1} = p'(z) + q'(z), \tag{1} \\[2mm]
(\lambda p)'(z) &= \sum_{k=1}^N k(\lambda a_k) z^{k-1} = \lambda \sum_{k=1}^N k a_k z^{k-1} = \lambda p'(z). \tag{2}
\end{align}
$$
Step 1 and step 2 (with empty sums equal to $0_{\mathbb{F}}$ when $N = 0$) establish $(p + q)' = p' + q'$ and $(\lambda p)' = \lambda p'$, proving $D \in \mathcal{L}(\mathcal{P}(\mathbb{F}))$ in the [[Chapter 1 - Vector Space of Linear Maps|vector space of linear maps]].

---
### Product Rule for Formal Differentiation (Item 2)
First verify the product rule on monomials $e_j(z) := z^j$ and $e_k(z) := z^k$ for arbitrary integers $j, k \ge 0$, where $e_0(z) = 1_{\mathbb{F}}$ has $e_0' = 0_{\mathcal{P}(\mathbb{F})}$ and $e_r'(z) = r z^{r-1}$ for $r \ge 1$.
- **Boundary Cases ($j = 0$ or $k = 0$):** If $j = 0$, then $(e_0 e_k)' = e_k' = 0_{\mathcal{P}(\mathbb{F})} \cdot e_k + e_0 e_k' = e_0' e_k + e_0 e_k'$. The case $k = 0$ is symmetric.
- **Positive-Exponent Case ($j \ge 1$ and $k \ge 1$):** Using the [[Proof of Positive Integer Exponent Laws in F|exponent law]] $e_j e_k = e_{j+k}$, direct evaluation gives for all $z \in \mathbb{F}$:
$$
\begin{gather}
(e_j e_k)'(z) = (j + k) z^{j + k - 1} = (j z^{j-1}) z^k + z^j (k z^{k-1}) = e_j'(z) e_k(z) + e_j(z) e_k'(z). \tag{3}
\end{gather}
$$
Now let $p, q \in \mathcal{P}(\mathbb{F})$ be arbitrary, written as $p = \sum_{j=0}^m a_j e_j$ and $q = \sum_{k=0}^n b_k e_k$ for integers $m, n \ge 0$ and $a_j, b_k \in \mathbb{F}$. Expanding $pq = \sum_{j=0}^m \sum_{k=0}^n (a_j b_k) (e_j e_k)$ and applying linearity of $D$ from item 1 together with step 3 gives:
$$
\begin{align}
(pq)' &= \sum_{j=0}^m \sum_{k=0}^n (a_j b_k) (e_j e_k)' = \sum_{j=0}^m \sum_{k=0}^n (a_j b_k) (e_j' e_k + e_j e_k') \nonumber \\[2mm]
&= \left(\sum_{j=0}^m a_j e_j'\right)\left(\sum_{k=0}^n b_k e_k\right) + \left(\sum_{j=0}^m a_j e_j\right)\left(\sum_{k=0}^n b_k e_k'\right) = p' q + p q', \tag{4}
\end{align}
$$
where the final equality applies linearity of $D$ to $p = \sum_{j=0}^m a_j e_j$ and $q = \sum_{k=0}^n b_k e_k$. Step 4 completes the proof.
$$\textbf{Q.E.D.}$$