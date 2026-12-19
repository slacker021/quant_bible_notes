---
dg-publish: true
---
Let $m \ge 0$ be a nonnegative integer, let $p \in \mathcal{P}_m(\mathbb{C})$ be a [[Proof of Structure and Dimensionality of Polynomial Spaces|complex polynomial of degree at most $m$]] over the [[Chapter 1 - Span and Linear Independence|linearly independent]] monomial basis, and suppose there exist $m + 1$ distinct [[Chapter 5 - Complex Numbers and Elementary Functions|real numbers]] $x_0, x_1, \dots, x_m \in \mathbb{R} \subseteq \mathbb{C}$ such that $y_k := p(x_k) \in \mathbb{R}$ for every $k \in \{0, 1, \dots, m\}$. Taking $m = 1$, $x_0 = 0$, $x_1 = 1$, and $p(z) := 2 + 3z \in \mathcal{P}_1(\mathbb{C})$—where $p(0) = 2 \in \mathbb{R}$ and $p(1) = 5 \in \mathbb{R}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Interpolation over $\mathbb{R}$ and Complex Extension
Apply [[Proof of Lagrange Polynomial Interpolation|Lagrange polynomial interpolation]] over the real scalar field $\mathbb{F} = \mathbb{R}$ to the $m + 1$ distinct real nodes $x_0, x_1, \dots, x_m \in \mathbb{R}$ and the real target values $y_0, y_1, \dots, y_m \in \mathbb{R}$. This produces a polynomial $q \in \mathcal{P}_m(\mathbb{R})$ with real coefficients $b_0, b_1, \dots, b_m \in \mathbb{R}$:
$$
\begin{gather}
q(x) = \sum_{j=0}^m b_j x^j \qquad \forall x \in \mathbb{R}, \tag{1}
\end{gather}
$$
satisfying $q(x_k) = y_k = p(x_k)$ for every $k \in \{0, 1, \dots, m\}$.

Define the complex extension $\widetilde{q} \in \mathcal{P}_m(\mathbb{C})$ using the exact same real coefficients $b_0, b_1, \dots, b_m \in \mathbb{R} \subseteq \mathbb{C}$:
$$
\begin{gather}
\widetilde{q}(z) := \sum_{j=0}^m b_j z^j \qquad \forall z \in \mathbb{C}. \tag{2}
\end{gather}
$$
For every $k \in \{0, 1, \dots, m\}$, because $x_k \in \mathbb{R} \subseteq \mathbb{C}$, step 1 and step 2 give $\widetilde{q}(x_k) = q(x_k) = p(x_k)$.

---
### Rigidity over $\mathbb{C}$ and Coefficient Comparison
Both $p$ and $\widetilde{q}$ belong to $\mathcal{P}_m(\mathbb{C})$, and they agree at the $m + 1$ distinct complex scalars $x_0, x_1, \dots, x_m \in \mathbb{R} \subseteq \mathbb{C}$. Applying the [[Proof of Finite-Point Polynomial Identity Principle|finite-point polynomial identity principle]] over $\mathbb{F} = \mathbb{C}$ yields:
$$
\begin{gather}
p = \widetilde{q} \qquad \text{in } \mathcal{P}_m(\mathbb{C}). \tag{3}
\end{gather}
$$
Writing $p(z) = \sum_{j=0}^m a_j z^j$ with [[Proof of Structure and Dimensionality of Polynomial Spaces|unique complex coefficients]] $a_0, \dots, a_m \in \mathbb{C}$, step 2 and step 3 together with coefficient uniqueness force $a_j = b_j \in \mathbb{R}$ for every $j \in \{0, 1, \dots, m\}$. Thus all coefficients of $p$ are real numbers.
$$\textbf{Q.E.D.}$$