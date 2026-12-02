---
dg-publish: true
---

Let $K \subseteq \mathbb{R}^m$ be a compact set, and let $d(K) = \sup \{d(x, y) \mid x, y \in K\}$ denote its diameter when $K \neq \emptyset$.

If $K = \emptyset$, then $K$ is bounded by definition (for instance, $K \subseteq B(0; 1)$).

Suppose now that $K \neq \emptyset$. Fix an arbitrary point $a \in \mathbb{R}^m$. For every $x \in \mathbb{R}^m$, the Archimedean property of $\mathbb{R}$ provides a positive integer $n \in \mathbb{N}$ such that $d(x, a) < n$, which means $x \in B(a; n)$. Thus $\mathbb{R}^m = \bigcup_{n=1}^\infty B(a; n)$, and in particular
$$
K \subseteq \bigcup_{n=1}^\infty B(a; n). \tag{1}
$$

Since each $B(a; n)$ is open in $\mathbb{R}^m$, step 1 shows that $\mathcal{U} = \{B(a; n) \mid n \in \mathbb{N}\}$ is an open cover of $K$. By compactness of $K$, $\mathcal{U}$ admits a finite subcover $B(a; n_1), \dots, B(a; n_k)$ with $k \ge 1$ (since $K \neq \emptyset$), so
$$
K \subseteq \bigcup_{j=1}^k B(a; n_j). \tag{2}
$$

Set $N = \max(n_1, \dots, n_k)$. Because $n_j \le N$ implies $B(a; n_j) \subseteq B(a; N)$ for every $j \in \{1, \dots, k\}$, step 2 yields
$$
K \subseteq B(a; N). \tag{3}
$$

For any two points $x, y \in K$, step 3 gives $d(x, a) < N$ and $d(y, a) < N$. By the triangle inequality,
$$
d(x, y) \le d(x, a) + d(a, y) < N + N = 2N. \tag{4}
$$

Taking the supremum over all $x, y \in K$ in step 4 gives
$$
d(K) = \sup_{x, y \in K} d(x, y) \le 2N < \infty. \tag{5}
$$

Therefore, $K$ is bounded.

$$\textbf{Q.E.D.}$$
