---
dg-publish: true
---
# Proposition 1
Let $K \subseteq \mathbb{R}^m$ be a compact set.

To show that $K$ is closed in $\mathbb{R}^m$, it suffices to show that $\mathbb{R}^m \setminus K$ is open in $\mathbb{R}^m$.

If $K = \emptyset$, then $\mathbb{R}^m \setminus K = \mathbb{R}^m$, which is open in $\mathbb{R}^m$. If $K = \mathbb{R}^m$, then $\mathbb{R}^m \setminus K = \emptyset$, which is also open in $\mathbb{R}^m$.

Assume now that $K \neq \emptyset$ and $\mathbb{R}^m \setminus K \neq \emptyset$, and let $a \in \mathbb{R}^m \setminus K$ be arbitrary. For each $x \in K$, since $a \notin K$, $x \neq a$ and hence $d(x, a) > 0$. Define
$$
r_x = \frac{1}{2} d(x, a) > 0. \tag{1}
$$

The family of open balls $\mathcal{U} = \{B(x; r_x) \mid x \in K\}$ covers $K$, since $x \in B(x; r_x)$ for every $x \in K$. Because $K$ is compact, $\mathcal{U}$ admits a finite subcover: there exist points $x_1, \dots, x_n \in K$ (with $n \ge 1$ as $K \neq \emptyset$) such that
$$
K \subseteq \bigcup_{j=1}^n B(x_j; r_{x_j}). \tag{2}
$$

Define
$$
\delta = \min_{1 \le j \le n} r_{x_j} > 0. \tag{3}
$$

Let $y \in B(a; \delta)$ be arbitrary. For any $j \in \{1, \dots, n\}$, if $y$ belonged to $B(x_j; r_{x_j})$, then the triangle inequality together with step 1 and step 3 would yield
$$
d(x_j, a) \le d(x_j, y) + d(y, a) < r_{x_j} + \delta \le r_{x_j} + r_{x_j} = 2 r_{x_j} = d(x_j, a), \tag{4}
$$
which is a contradiction. Thus $y \notin B(x_j; r_{x_j})$ for every $j \in \{1, \dots, n\}$.

By step 2, $y \notin K$. Because $y \in B(a; \delta)$ was arbitrary, $B(a; \delta) \cap K = \emptyset$, so $B(a; \delta) \subseteq \mathbb{R}^m \setminus K$. Since $a \in \mathbb{R}^m \setminus K$ was arbitrary, $\mathbb{R}^m \setminus K$ is open in $\mathbb{R}^m$, and therefore $K$ is closed in $\mathbb{R}^m$.

---
# Proposition 2
Let $K \subseteq \mathbb{R}^m$ be a compact set, and let $F \subseteq K$ be a subset that is closed in $\mathbb{R}^m$. Let $\mathcal{U}$ be an arbitrary open cover of $F$ in $\mathbb{R}^m$, so that every $G \in \mathcal{U}$ is open in $\mathbb{R}^m$ and $F \subseteq \bigcup_{G \in \mathcal{U}} G$.

Since $F$ is closed in $\mathbb{R}^m$, its complement $G_0 = \mathbb{R}^m \setminus F$ is open in $\mathbb{R}^m$. Define $\mathcal{U}' = \mathcal{U} \cup \{G_0\}$. Every member of $\mathcal{U}'$ is open in $\mathbb{R}^m$, and
$$
K \subseteq \mathbb{R}^m = F \cup (\mathbb{R}^m \setminus F) \subseteq \left(\bigcup_{G \in \mathcal{U}} G\right) \cup G_0 = \bigcup_{G \in \mathcal{U}'} G, \tag{5}
$$
so $\mathcal{U}'$ is an open cover of $K$ in $\mathbb{R}^m$.

Because $K$ is compact, $\mathcal{U}'$ admits a finite subcover $\{G_1, \dots, G_p\} \subseteq \mathcal{U}'$ satisfying $K \subseteq \bigcup_{k=1}^p G_k$. Since $F \subseteq K$, this finite subfamily also covers $F$:
$$
F \subseteq \bigcup_{k=1}^p G_k. \tag{6}
$$

Because $G_0 = \mathbb{R}^m \setminus F$ satisfies $F \cap G_0 = \emptyset$, removing $G_0$ from $\{G_1, \dots, G_p\}$ if it occurs leaves a finite subfamily $\mathcal{U}_0 = \{G_1, \dots, G_p\} \setminus \{G_0\} \subseteq \mathcal{U}$ that still covers $F$ by step 6.

Therefore, every open cover $\mathcal{U}$ of $F$ admits a finite subcover $\mathcal{U}_0 \subseteq \mathcal{U}$, so $F$ is compact.
$$\textbf{Q.E.D.}$$
