---
dg-publish: true
---
Let $K \subseteq \mathbb{R}^m$ be non-empty and compact, let $n \in \mathbb{N}$ with $n \ge 1$, and let $f : K \to \mathbb{R}^n$ be continuous on $K$. Denote by $d$ the Euclidean metric on both $\mathbb{R}^m$ and $\mathbb{R}^n$.

# Part 1

Let $\varepsilon > 0$ be arbitrary. Because $f$ is continuous at every $x \in K$, for each $x \in K$ there exists $\delta_x > 0$ such that for all $y \in K$,
$$d(x, y) < \delta_x \implies d(f(x), f(y)) < \frac{\varepsilon}{2}. \tag{1}$$
The collection of open balls $\{B(x; \delta_x / 2)\}_{x \in K}$ is an open cover of $K$ in $\mathbb{R}^m$. By compactness of $K$ ([[Proof of the Heine-Borel Characterization of Compactness in R^m]]), there exists a finite subset $\{x_1, \dots, x_r\} \subseteq K$ ($r \in \mathbb{N}$, $r \ge 1$) such that
$$K \subseteq \bigcup_{j=1}^r B\!\left(x_j; \frac{\delta_{x_j}}{2}\right). \tag{2}$$
Define $\delta := \frac{1}{2} \min_{1 \le j \le r} \delta_{x_j} > 0$. Now let $u, v \in K$ satisfy $d(u, v) < \delta$. By step 2, there exists an index $j \in \{1, \dots, r\}$ such that $u \in B(x_j; \delta_{x_j} / 2)$, meaning $d(u, x_j) < \delta_{x_j} / 2$. By the triangle inequality for $d$ and the definition of $\delta$,
$$d(v, x_j) \le d(v, u) + d(u, x_j) < \delta + \frac{\delta_{x_j}}{2} \le \frac{\delta_{x_j}}{2} + \frac{\delta_{x_j}}{2} = \delta_{x_j}. \tag{3}$$
Since $d(u, x_j) < \delta_{x_j} / 2 < \delta_{x_j}$ and $d(v, x_j) < \delta_{x_j}$ by step 3, applying step 1 at $x = x_j$ to both $u$ and $v$ yields $d(f(u), f(x_j)) < \varepsilon / 2$ and $d(f(v), f(x_j)) < \varepsilon / 2$. Therefore,
$$d(f(u), f(v)) \le d(f(u), f(x_j)) + d(f(x_j), f(v)) < \frac{\varepsilon}{2} + \frac{\varepsilon}{2} = \varepsilon. \tag{4}$$
Because $\delta > 0$ depends only on $\varepsilon$ and not on $u, v \in K$, step 4 establishes that $f$ is uniformly continuous on $K$.

---

# Part 2

By continuity of $f$ at each $x \in K$ with tolerance $1$ (or Part 2 of [[Proof of the Local Properties of Continuous Mappings in R^m]]), for every $x \in K$ there exists $\delta_x > 0$ such that for all $y \in K \cap B(x; \delta_x)$,
$$d(f(y), f(x)) < 1. \tag{5}$$
The family $\{B(x; \delta_x)\}_{x \in K}$ is an open cover of the compact set $K$, so there exist finitely many points $x_1, \dots, x_r \in K$ ($r \ge 1$) such that
$$K \subseteq \bigcup_{j=1}^r B(x_j; \delta_{x_j}). \tag{6}$$
Set $M_0 := 1 + \max_{1 \le j \le r} d(f(x_j), f(x_1)) < +\infty$. For any $y \in K$, step 6 yields an index $j \in \{1, \dots, r\}$ such that $y \in K \cap B(x_j; \delta_{x_j})$. By the triangle inequality for $d$ and step 5,
$$d(f(y), f(x_1)) \le d(f(y), f(x_j)) + d(f(x_j), f(x_1)) < 1 + \max_{1 \le i \le r} d(f(x_i), f(x_1)) = M_0. \tag{7}$$
Step 7 shows that $f(K) \subseteq B(f(x_1); M_0)$, so $f$ is bounded on $K$.

---

# Part 3

Assume $n = 1$, so that $f : K \to \mathbb{R}$. Because $K$ is non-empty, $f(K)$ is a non-empty subset of $\mathbb{R}$, and by Part 2, $f(K)$ is bounded. By the completeness axiom of $\mathbb{R}$, the supremum
$$M := \sup_{x \in K} f(x) \in \mathbb{R} \tag{8}$$
exists and is finite. Suppose for contradiction that $f(x) < M$ for all $x \in K$. Then $M - f(x) > 0$ for every $x \in K$, so the function $g : K \to \mathbb{R}$ defined by
$$g(x) := \frac{1}{M - f(x)}, \qquad x \in K, \tag{9}$$
is well-defined and continuous on $K$ by the arithmetic properties of continuous functions (Part 5 of [[Proof of the Local Properties of Continuous Mappings in R^m]]). By Part 2 applied to $g$, there exists $C > 0$ such that $g(x) \le C$ for all $x \in K$. Rearranging step 9 gives $M - f(x) \ge \frac{1}{C}$, or
$$f(x) \le M - \frac{1}{C} \qquad \text{for all } x \in K. \tag{10}$$
Step 10 implies that $M - \frac{1}{C} < M$ is an upper bound of $f(K)$, contradicting step 8. Consequently, there exists $x_{\max} \in K$ such that $f(x_{\max}) = M$.

Applying the same argument to the continuous function $-f : K \to \mathbb{R}$ yields a point $x_{\min} \in K$ at which $-f$ attains its global maximum $\sup_{x \in K} (-f(x)) = -\inf_{x \in K} f(x)$, so that $f(x_{\min}) = \inf_{x \in K} f(x)$.

$$\textbf{Q.E.D.}$$
