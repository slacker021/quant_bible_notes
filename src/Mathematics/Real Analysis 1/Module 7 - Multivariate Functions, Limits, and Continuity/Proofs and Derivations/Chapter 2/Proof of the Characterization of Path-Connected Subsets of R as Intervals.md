---
dg-publish: true
---
Let $E \subseteq \mathbb{R}$ be a non-empty subset.

---
# Backward Direction
Suppose first that $E$ is an interval in $\mathbb{R}$ (possibly a singleton, bounded, or unbounded). Let $x_0, x_1 \in E$ be arbitrary, and assume without loss of generality that $x_0 \le x_1$ (the case $x_1 \le x_0$ is symmetric by reversing the parameterization). Define $\Gamma : [0, 1] \to \mathbb{R}$ by
$$\Gamma(t) := (1 - t)x_0 + t x_1, \qquad t \in [0, 1]. \tag{1}$$
The function $\Gamma$ in step 1 is affine, hence continuous on $[0, 1]$, with $\Gamma(0) = x_0$ and $\Gamma(1) = x_1$. For every $t \in [0, 1]$, since $1 - t \ge 0$, $t \ge 0$, and $x_0 \le x_1$,
$$x_0 = (1 - t)x_0 + t x_0 \le (1 - t)x_0 + t x_1 \le (1 - t)x_1 + t x_1 = x_1. \tag{2}$$
Because $E$ is an interval containing $x_0$ and $x_1$, step 2 implies $\Gamma(t) \in E$ for all $t \in [0, 1]$. Thus $E$ is path-connected.

---
# Forward Direction
Conversely, suppose that $E \subseteq \mathbb{R}$ is path-connected. Define
$$a := \inf E \in [-\infty, +\infty), \qquad b := \sup E \in (-\infty, +\infty], \tag{3}$$
which are well-defined in the extended real line $\overline{\mathbb{R}}$ because $E$ is non-empty. By definition of infimum and supremum, $a \le x \le b$ for every $x \in E$. If $a = b$, then $E = \{a\}$ is a singleton interval. Assume now that $a < b$, and let $c \in (a, b)$ be arbitrary. Because $a < c < b$, the definitions in step 3 yield points $x_0, x_1 \in E$ such that
$$a \le x_0 < c < x_1 \le b. \tag{4}$$
Consider the identity function $\mathrm{id} : E \to \mathbb{R}$ defined by $\mathrm{id}(x) := x$, which is continuous on $E$. Applying the [[Proof of the Multivariate Intermediate Value Theorem on Path-Connected Sets|Multivariate Intermediate Value Theorem on Path-Connected Sets]] to $\mathrm{id}$ on the path-connected set $E$ with $x_0, x_1 \in E$ and step 4 yields a point $c' \in E$ such that $\mathrm{id}(c') = c$, meaning $c = c' \in E$. Because $c \in (a, b)$ was arbitrary,
$$(a, b) \subseteq E \subseteq \{x \in \mathbb{R} \mid a \le x \le b\}. \tag{5}$$
Step 5 implies that $E$ is one of the intervals $(a, b)$, $[a, b)$ (when $a \in \mathbb{R}$), $(a, b]$ (when $b \in \mathbb{R}$), or $[a, b]$ (when $a, b \in \mathbb{R}$), completing the characterization.
$$\textbf{Q.E.D.}$$
