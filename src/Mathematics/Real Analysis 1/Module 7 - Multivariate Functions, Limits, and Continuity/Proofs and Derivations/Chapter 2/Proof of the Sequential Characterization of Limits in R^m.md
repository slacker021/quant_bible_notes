---
dg-publish: true
---
Let $E \subseteq \mathbb{R}^m$ ($m \in \mathbb{N}$), let $a \in \mathbb{R}^m$ be a limit point of $E$, let $f : E \to \mathbb{R}^n$ ($n \in \mathbb{N}$), and let $A \in \mathbb{R}^n$.

# Part 1: Functional Limit Implies Sequential Convergence ($\Rightarrow$)
Suppose that $\lim_{E \ni x \to a} f(x) = A$, and let $\{x_k\}_{k=1}^\infty$ be an arbitrary sequence in $E \setminus \{a\}$ satisfying $\lim_{k \to \infty} x_k = a$. Given $\varepsilon > 0$, the definition of the functional limit yields $\delta > 0$ such that
$$d(f(x), A) < \varepsilon \quad \text{for all } x \in E \text{ with } 0 < d(x, a) < \delta. \tag{1}$$
Because $\lim_{k \to \infty} x_k = a$ and $x_k \in E \setminus \{a\}$ for every $k \in \mathbb{N}$, there exists $N \in \mathbb{N}$ such that
$$0 < d(x_k, a) < \delta \quad \text{for all } k > N. \tag{2}$$
Since $x_k \in E$ for all $k \in \mathbb{N}$, combining step 1 and step 2 yields $d(f(x_k), A) < \varepsilon$ for all $k > N$. Because $\varepsilon > 0$ was arbitrary, $\lim_{k \to \infty} f(x_k) = A$.

---
# Part 2: Sequential Convergence Implies Functional Limit ($\Leftarrow$)
The converse is proved by contrapositive. Suppose that $\lim_{E \ni x \to a} f(x) = A$ fails to hold. Negating the metric definition of the limit yields a constant $\varepsilon_0 > 0$ such that for every $\delta > 0$ there exists $x \in E$ satisfying $0 < d(x, a) < \delta$ and $d(f(x), A) \ge \varepsilon_0$.

For each $k \in \mathbb{N}$, setting $\delta = 1/k$ produces a point $x_k \in E$ satisfying
$$0 < d(x_k, a) < \frac{1}{k} \quad \text{and} \quad d(f(x_k), A) \ge \varepsilon_0. \tag{3}$$
From the first inequality in step 3, $d(x_k, a) > 0$ implies $x_k \neq a$, so $x_k \in E \setminus \{a\}$ for every $k \in \mathbb{N}$, and $0 < d(x_k, a) < 1/k \to 0$ as $k \to \infty$ implies $\lim_{k \to \infty} x_k = a$. However, the second inequality in step 3, $d(f(x_k), A) \ge \varepsilon_0$ for all $k \in \mathbb{N}$, precludes $\lim_{k \to \infty} f(x_k) = A$. Thus there exists a sequence $\{x_k\}_{k=1}^\infty \subset E \setminus \{a\}$ converging to $a$ for which $\{f(x_k)\}_{k=1}^\infty$ does not converge to $A$.

$$\textbf{Q.E.D.}$$