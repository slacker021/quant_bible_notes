---
dg-publish: true
---
Let $m \in \mathbb{N}$ with $m \ge 1$, let $a = (a^1, \dots, a^m) \in \mathbb{R}^m$, and let $d$ denote the Euclidean metric on $\mathbb{R}^m$. For $r \ge 0$, define the open ball (for $r > 0$), closed ball, exterior set, and sphere centered at $a$ of radius $r$ by
$$B(a; r) := \{x \in \mathbb{R}^m \mid d(a, x) < r\}, \qquad \overline{B}(a; r) := \{x \in \mathbb{R}^m \mid d(a, x) \le r\},$$
$$E(a; r) := \{x \in \mathbb{R}^m \mid d(a, x) > r\}, \qquad S(a; r) := \{x \in \mathbb{R}^m \mid d(a, x) = r\}.$$
---
# Proposition 1
Let $r > 0$. The set $B(a; r)$ is non-empty since $d(a, a) = 0 < r$ implies $a \in B(a; r)$. Let $x \in B(a; r)$ be arbitrary. By definition of $B(a; r)$, $d(a, x) < r$, so
$$\delta := r - d(a, x) > 0. \tag{1}$$
Let $y \in B(x; \delta)$ be arbitrary, so that $d(x, y) < \delta$. By the triangle inequality for $d$ and step 1,
$$d(a, y) \le d(a, x) + d(x, y) < d(a, x) + \delta = d(a, x) + (r - d(a, x)) = r. \tag{2}$$
Step 2 shows that $y \in B(a; r)$, whence $B(x; \delta) \subseteq B(a; r)$. Because $x \in B(a; r)$ was arbitrary, $B(a; r)$ is open in $\mathbb{R}^m$.

---
# Proposition 2

Let $r > 0$. The set $E(a; r)$ is non-empty; for example, the point $x_0 := (a^1 + r + 1, a^2, \dots, a^m) \in \mathbb{R}^m$ satisfies $d(a, x_0) = r + 1 > r$, so $x_0 \in E(a; r)$. Let $x \in E(a; r)$ be arbitrary. By definition of $E(a; r)$, $d(a, x) > r$, so
$$\delta := d(a, x) - r > 0. \tag{3}$$
Let $y \in B(x; \delta)$ be arbitrary, so that $d(x, y) < \delta$. By the triangle inequality and symmetry of $d$, $d(a, x) \le d(a, y) + d(y, x) = d(a, y) + d(x, y)$, and therefore
$$d(a, y) \ge d(a, x) - d(x, y) > d(a, x) - \delta = d(a, x) - (d(a, x) - r) = r. \tag{4}$$
Step 4 shows that $y \in E(a; r)$, whence $B(x; \delta) \subseteq E(a; r)$. Because $x \in E(a; r)$ was arbitrary, $E(a; r)$ is open in $\mathbb{R}^m$.

---
# Proposition 3

Let $r \ge 0$. A subset $F \subseteq \mathbb{R}^m$ is closed in $\mathbb{R}^m$ if and only if its complement $\mathbb{R}^m \setminus F$ is open in $\mathbb{R}^m$.

First, consider $\overline{B}(a; r)$, which is non-empty since $d(a, a) = 0 \le r$ implies $a \in \overline{B}(a; r)$. Its complement is
$$\mathbb{R}^m \setminus \overline{B}(a; r) = \{x \in \mathbb{R}^m \mid d(a, x) > r\} = E(a; r). \tag{5}$$
- **Case $r > 0$:** By Proposition 2, $E(a; r)$ is open in $\mathbb{R}^m$. By step 5, $\mathbb{R}^m \setminus \overline{B}(a; r)$ is open, so $\overline{B}(a; r)$ is closed.
- **Case $r = 0$:** By non-negativity and identity of indiscernibles of $d$, $d(a, x) \le 0$ holds if and only if $d(a, x) = 0$, which is equivalent to $x = a$. Hence $\overline{B}(a; 0) = \{a\}$, and its complement is $\mathbb{R}^m \setminus \{a\} = \{x \in \mathbb{R}^m \mid d(a, x) > 0\}$. Let $x \in \mathbb{R}^m \setminus \{a\}$ be arbitrary. Because $x \neq a$, $\delta := d(a, x) > 0$. For any $y \in B(x; \delta)$, the triangle inequality and symmetry of $d$ give $d(a, y) \ge d(a, x) - d(x, y) > d(a, x) - \delta = 0$, so $y \neq a$ and $B(x; \delta) \subseteq \mathbb{R}^m \setminus \{a\}$. Thus $\mathbb{R}^m \setminus \{a\}$ is open, so $\overline{B}(a; 0) = \{a\}$ is closed.

Second, consider $S(a; r)$, which is non-empty because the point $(a^1 + r, a^2, \dots, a^m)$ lies at distance $r$ from $a$.
- **Case $r > 0$:** The complement of $S(a; r)$ is
  $$\mathbb{R}^m \setminus S(a; r) = \{x \in \mathbb{R}^m \mid d(a, x) < r\} \cup \{x \in \mathbb{R}^m \mid d(a, x) > r\} = B(a; r) \cup E(a; r). \tag{6}$$
  Let $x \in \mathbb{R}^m \setminus S(a; r)$ be arbitrary. If $x \in B(a; r)$, Proposition 1 provides $\delta > 0$ such that $B(x; \delta) \subseteq B(a; r) \subseteq \mathbb{R}^m \setminus S(a; r)$. If $x \in E(a; r)$, Proposition 2 provides $\delta > 0$ such that $B(x; \delta) \subseteq E(a; r) \subseteq \mathbb{R}^m \setminus S(a; r)$. In either case, there exists $\delta > 0$ with $B(x; \delta) \subseteq \mathbb{R}^m \setminus S(a; r)$. Hence $\mathbb{R}^m \setminus S(a; r)$ is open by step 6, and $S(a; r)$ is closed.
- **Case $r = 0$:** By identity of indiscernibles of $d$, $S(a; 0) = \{x \in \mathbb{R}^m \mid d(a, x) = 0\} = \{a\}$, whose complement is $\mathbb{R}^m \setminus \{a\}$. As shown above, $\mathbb{R}^m \setminus \{a\}$ is open, so $S(a; 0)$ is closed.
$$\textbf{Q.E.D.}$$
