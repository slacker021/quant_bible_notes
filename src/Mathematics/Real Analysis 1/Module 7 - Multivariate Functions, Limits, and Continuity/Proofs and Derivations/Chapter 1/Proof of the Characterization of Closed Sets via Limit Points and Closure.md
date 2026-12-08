---
dg-publish: true
---
Let $m \in \mathbb{N}$ with $m \ge 1$, and let $F \subseteq \mathbb{R}^m$. A point $x \in \mathbb{R}^m$ is a limit point of $F$ if every neighborhood $U(x)$ of $x$ has infinite intersection with $F$ (equivalently, contains a point of $F$ distinct from $x$). Let $F'$ denote the set of all limit points of $F$, and let $\overline{F} := F \cup F'$ denote the closure of $F$. By definition, $F \subseteq \overline{F}$ holds for every $F \subseteq \mathbb{R}^m$.

---
# Forward Direction

Assume that $F$ is closed in $\mathbb{R}^m$, so that $\mathbb{R}^m \setminus F$ is open. Because $F \subseteq \overline{F}$ always holds, it suffices to prove $\overline{F} \subseteq F$, or equivalently that no point of $\mathbb{R}^m \setminus F$ belongs to $F'$.

- **Case $F = \mathbb{R}^m$:** Here $\mathbb{R}^m \setminus F = \emptyset$, so $\overline{F} \subseteq \mathbb{R}^m = F$ holds immediately.
- **Case $F \neq \mathbb{R}^m$:** Let $x \in \mathbb{R}^m \setminus F$ be arbitrary. Because $\mathbb{R}^m \setminus F$ is open and contains $x$, the set $U(x) := \mathbb{R}^m \setminus F$ is an open neighborhood of $x$. Its intersection with $F$ is
  $$F \cap U(x) = F \cap (\mathbb{R}^m \setminus F) = \emptyset. \tag{1}$$
  By step 1, $U(x)$ contains no points of $F$, so $x \notin F'$. Since $x \notin F$ and $x \notin F'$, it follows that $x \notin F \cup F' = \overline{F}$. Because $x \in \mathbb{R}^m \setminus F$ was arbitrary, $\overline{F} \subseteq F$, and hence $F = \overline{F}$.

---
# Backward Direction
Assume that $F = \overline{F}$, so that $F' \subseteq F$. To prove that $F$ is closed in $\mathbb{R}^m$, it suffices to show that $\mathbb{R}^m \setminus F$ is open.

- **Case $F = \mathbb{R}^m$:** Here $\mathbb{R}^m \setminus F = \emptyset$, which is vacuously open, so $F$ is closed.
- **Case $F \neq \mathbb{R}^m$:** Let $x \in \mathbb{R}^m \setminus F$ be arbitrary. Because $x \notin F$ and $F = \overline{F} = F \cup F'$, it follows that $x \notin F'$, meaning $x$ is not a limit point of $F$. Consequently, there exists an open neighborhood $U(x)$ of $x$ whose intersection with $F$ is finite:
  $$F \cap U(x) = \{x_1, \dots, x_k\} \quad \text{for some integer } k \ge 0. \tag{2}$$
  Since $U(x)$ is open and $x \in U(x)$, there exists $r > 0$ such that $B(x; r) \subseteq U(x)$.
  - **Subcase $k = 0$:** Step 2 gives $F \cap U(x) = \emptyset$, so $B(x; r) \subseteq U(x) \subseteq \mathbb{R}^m \setminus F$.
  - **Subcase $k \ge 1$:** For each $j \in \{1, \dots, k\}$, $x_j \in F$ whereas $x \notin F$, so $x \neq x_j$. By non-negativity and identity of indiscernibles of $d$, $d(x, x_j) > 0$ for every $j \in \{1, \dots, k\}$. Define
    $$\delta := \frac{1}{2}\min\big(\{r\} \cup \{d(x, x_j) \mid 1 \le j \le k\}\big). \tag{3}$$
    Because $\{r\} \cup \{d(x, x_j) \mid 1 \le j \le k\}$ is a finite, non-empty set of strictly positive real numbers, $\delta > 0$. Since $\delta < r$, $B(x; \delta) \subseteq B(x; r) \subseteq U(x)$. Moreover, every $y \in B(x; \delta)$ satisfies $d(x, y) < \delta \le \frac{1}{2} d(x, x_j) < d(x, x_j)$ for all $j \in \{1, \dots, k\}$, so $y \notin \{x_1, \dots, x_k\}$. Combining this with step 2 yields
    $$F \cap B(x; \delta) \subseteq (F \cap U(x)) \setminus \{x_1, \dots, x_k\} = \emptyset, \tag{4}$$
    whence $B(x; \delta) \subseteq \mathbb{R}^m \setminus F$.

  In both subcases, there exists an open ball centered at $x$ contained in $\mathbb{R}^m \setminus F$. Because $x \in \mathbb{R}^m \setminus F$ was arbitrary, $\mathbb{R}^m \setminus F$ is open, and therefore $F$ is closed.
$$\textbf{Q.E.D.}$$
