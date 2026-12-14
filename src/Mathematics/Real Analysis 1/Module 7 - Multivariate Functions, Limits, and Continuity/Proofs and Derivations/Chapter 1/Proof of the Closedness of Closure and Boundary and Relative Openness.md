---
dg-publish: true
---
# Proposition 1

Let $E \subseteq \mathbb{R}^m$ be an arbitrary subset, and let $\overline{E} = E \cup E'$ denote its closure, where $E'$ is the set of all limit points of $E$ in $\mathbb{R}^m$.

To prove that $\overline{E}$ is closed in $\mathbb{R}^m$, it suffices to prove that its complement $\mathbb{R}^m \setminus \overline{E}$ is open in $\mathbb{R}^m$.

Let $x \in \mathbb{R}^m \setminus \overline{E}$ be arbitrary. Since $x \notin \overline{E} = E \cup E'$, $x \notin E$ and $x$ is not a limit point of $E$. Because $x \notin E'$, there exists an open ball $B(x; r)$ with $r > 0$ such that $(B(x; r) \setminus \{x\}) \cap E = \emptyset$. Combining this with $x \notin E$ yields
$$
B(x; r) \cap E = \emptyset. \tag{1}
$$

Let $y \in B(x; r)$ be arbitrary, and set $\delta = r - d(x, y) > 0$. For any $z \in B(y; \delta)$, the triangle inequality gives $d(x, z) \le d(x, y) + d(y, z) < d(x, y) + \delta = r$, so $B(y; \delta) \subseteq B(x; r)$. By step 1,
$$
B(y; \delta) \cap E \subseteq B(x; r) \cap E = \emptyset, \tag{2}
$$
and therefore $B(y; \delta) \cap E = \emptyset$.

From step 2, $y \notin E$ (since $y \in B(y; \delta)$) and $(B(y; \delta) \setminus \{y\}) \cap E = \emptyset$, which means $y \notin E'$. Thus $y \notin E \cup E' = \overline{E}$, so $y \in \mathbb{R}^m \setminus \overline{E}$. Since $y \in B(x; r)$ was arbitrary, $B(x; r) \subseteq \mathbb{R}^m \setminus \overline{E}$.

Because every $x \in \mathbb{R}^m \setminus \overline{E}$ has an open ball $B(x; r) \subseteq \mathbb{R}^m \setminus \overline{E}$, the set $\mathbb{R}^m \setminus \overline{E}$ is open in $\mathbb{R}^m$. By definition, $\overline{E}$ is closed in $\mathbb{R}^m$.

---
# Proposition 2

Let $E \subseteq \mathbb{R}^m$ be an arbitrary subset, and let $\partial E$ denote its boundary, defined as the set of all points $x \in \mathbb{R}^m$ such that every open ball $B(x; r)$ with $r > 0$ contains at least one point of $E$ and at least one point of $\mathbb{R}^m \setminus E$.

First, for any subset $A \subseteq \mathbb{R}^m$, a point $x \in \mathbb{R}^m$ belongs to $\overline{A} = A \cup A'$ if and only if $B(x; r) \cap A \neq \emptyset$ for every $r > 0$. Indeed, if $x \in A$, then $x \in B(x; r) \cap A$ for all $r > 0$; if $x \in A'$, then $(B(x; r) \setminus \{x\}) \cap A \neq \emptyset$ for all $r > 0$, so $B(x; r) \cap A \neq \emptyset$. Conversely, if $B(x; r) \cap A \neq \emptyset$ for every $r > 0$ and $x \notin A$, then $(B(x; r) \setminus \{x\}) \cap A \neq \emptyset$ for every $r > 0$, whence $x \in A'$.

Applying this characterization to $A = E$ and to $A = \mathbb{R}^m \setminus E$:
- $x \in \overline{E}$ if and only if $B(x; r) \cap E \neq \emptyset$ for every $r > 0$;
- $x \in \overline{\mathbb{R}^m \setminus E}$ if and only if $B(x; r) \cap (\mathbb{R}^m \setminus E) \neq \emptyset$ for every $r > 0$.

Consequently, $x \in \overline{E} \cap \overline{\mathbb{R}^m \setminus E}$ if and only if every open ball $B(x; r)$ with $r > 0$ intersects both $E$ and $\mathbb{R}^m \setminus E$, which is the definition of $x \in \partial E$. Hence
$$
\partial E = \overline{E} \cap \overline{\mathbb{R}^m \setminus E}. \tag{3}
$$

By Proposition 1, $\overline{E}$ is closed in $\mathbb{R}^m$, and applying Proposition 1 to the subset $\mathbb{R}^m \setminus E$ shows that $\overline{\mathbb{R}^m \setminus E}$ is also closed in $\mathbb{R}^m$. Because the intersection of closed subsets of $\mathbb{R}^m$ is closed, step 3 implies that $\partial E$ is closed in $\mathbb{R}^m$.

---
# Proposition 3

Let $G \subseteq \mathbb{R}^m$ be an open set and let $F \subseteq \mathbb{R}^m$ be a closed set.

By the definition of set difference,
$$
G \setminus F = \{x \in \mathbb{R}^m \mid x \in G \text{ and } x \notin F\} = G \cap (\mathbb{R}^m \setminus F). \tag{4}
$$

Since $F$ is closed in $\mathbb{R}^m$, its complement $\mathbb{R}^m \setminus F$ is open in $\mathbb{R}^m$. Thus $G \setminus F$ in step 4 is the intersection of two open subsets of $\mathbb{R}^m$. Since the intersection of finitely many open subsets of $\mathbb{R}^m$ is open, $G \setminus F$ is open in $\mathbb{R}^m$.

$$\textbf{Q.E.D.}$$
