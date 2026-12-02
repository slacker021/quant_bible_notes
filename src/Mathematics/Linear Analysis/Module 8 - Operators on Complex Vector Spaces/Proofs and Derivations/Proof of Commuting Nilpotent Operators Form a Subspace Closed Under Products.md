---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be an arbitrary (not necessarily finite-dimensional) vector space over $\mathbb{F}$ with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $\mathcal{C} \subseteq \mathcal{L}(V)$ be a nonempty collection of pairwise commuting nilpotent operators on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), meaning that $ST = TS$ for all $S, T \in \mathcal{C}$ and for every $S \in \mathcal{C}$ there exists an integer $p \ge 1$ such that $S^p = 0_{\mathcal{L}(V)}$. Taking $V = \mathbb{F}^3$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $S(x_1, x_2, x_3) := (x_2, x_3, 0_{\mathbb{F}})$ and $\mathcal{C} := \{S, S^2\}$—where $S \cdot S^2 = S^2 \cdot S = S^3 = 0_{\mathcal{L}(V)}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Step 1 (Closure of Two Commuting Nilpotent Operators under Scaling, Products, and Sums)
Let $S, T \in \mathcal{L}(V)$ be commuting nilpotent operators ($ST = TS$) with integers $p, q \ge 1$ such that $S^p = 0_{\mathcal{L}(V)}$ and $T^q = 0_{\mathcal{L}(V)}$, and let $c \in \mathbb{F}$.
1. **Scalar multiplication:** Using [[Proof of Exponent Laws for Linear Operators]], $(cS)^p = c^p S^p = c^p 0_{\mathcal{L}(V)} = 0_{\mathcal{L}(V)}$, so $cS$ is nilpotent.
2. **Product:** Set $r := \min\{p, q\} \ge 1$. Because $S$ and $T$ commute, $(ST)^r = S^r T^r$ by [[Proof of Exponent Laws for Linear Operators]]. If $r = p$, then $S^r = S^p = 0_{\mathcal{L}(V)}$; if $r = q$, then $T^r = T^q = 0_{\mathcal{L}(V)}$. In either case, $(ST)^r = 0_{\mathcal{L}(V)}$, so $ST$ is nilpotent.
3. **Sum:** Set $m := p + q - 1 \ge 1$. Because $S$ and $T$ commute, induction on $m$ yields the binomial expansion in $\mathcal{L}(V)$:
   $$
   \begin{gather}
   (S + T)^m = \sum_{k=0}^{m} \binom{m}{k} S^k T^{m - k}. \tag{1}
   \end{gather}
   $$
   For every index $k \in \{0, 1, \dots, m\}$, either $k \ge p$ or $k \le p - 1$:
   - If $k \ge p$, then $S^k = S^{k - p} S^p = S^{k - p} 0_{\mathcal{L}(V)} = 0_{\mathcal{L}(V)}$.
   - If $k \le p - 1$, then $m - k = (p + q - 1) - k \ge q$, so $T^{m - k} = T^{m - k - q} T^q = T^{m - k - q} 0_{\mathcal{L}(V)} = 0_{\mathcal{L}(V)}$.
   
   Thus $S^k T^{m - k} = 0_{\mathcal{L}(V)}$ for every $k \in \{0, 1, \dots, m\}$, whence step 1 gives $(S + T)^{p + q - 1} = 0_{\mathcal{L}(V)}$. Hence $S + T$ is nilpotent.

---
### Step 2 (Subspace and Product Closure)
Let $\mathcal{B} \subseteq \mathcal{L}(V)$ denote the set of all finite $\mathbb{F}$-linear combinations of finite products $S_1 \cdots S_r$ ($r \ge 1$, $S_i \in \mathcal{C}$). By construction, $\mathcal{B}$ is a subspace of $\mathcal{L}(V)$ ([[Chapter 1 - Span and Linear Independence]]) that is closed under operator composition (products).

Because all elements of $\mathcal{C}$ commute pairwise, any two finite products of elements of $\mathcal{C}$ commute, and by bilinearity of composition any two operators $A, B \in \mathcal{B}$ satisfy $AB = BA$:
$$
\begin{gather}
\left(\sum_{i=1}^k a_i P_i\right)\left(\sum_{j=1}^\ell b_j Q_j\right) = \sum_{i=1}^k \sum_{j=1}^\ell a_i b_j P_i Q_j = \sum_{i=1}^k \sum_{j=1}^\ell b_j a_i Q_j P_i = \left(\sum_{j=1}^\ell b_j Q_j\right)\left(\sum_{i=1}^k a_i P_i\right), \tag{2}
\end{gather}
$$
where $P_i, Q_j$ are finite products of elements of $\mathcal{C}$ and $a_i, b_j \in \mathbb{F}$.

By part 2 of step 1 and induction on $r \ge 1$, every finite product $S_1 \cdots S_r$ of elements of $\mathcal{C}$ is nilpotent. By parts 1 and 3 of step 1 and induction on the number of summands, every operator in $\mathcal{B}$ is nilpotent. Consequently, $\mathcal{B}$ is a subspace of $\mathcal{L}(V)$ consisting entirely of nilpotent operators and closed under products (and whenever $\mathcal{C}$ is closed under products, $\operatorname{span}(\mathcal{C}) = \mathcal{B}$).
$$\textbf{Q.E.D.}$$