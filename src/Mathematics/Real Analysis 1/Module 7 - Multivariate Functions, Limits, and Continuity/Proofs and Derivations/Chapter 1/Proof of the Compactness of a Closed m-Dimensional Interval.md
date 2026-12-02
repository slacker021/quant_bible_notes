---
dg-publish: true
---

Let $I = \{x = (x^1, \dots, x^m) \in \mathbb{R}^m \mid a^i \le x^i \le b^i \text{ for } i = 1, \dots, m\}$ be a closed $m$-dimensional interval, where $a^i, b^i \in \mathbb{R}$ satisfy $a^i \le b^i$ for each $i \in \{1, \dots, m\}$. Let $\mathcal{U}$ be an arbitrary open cover of $I$ in $\mathbb{R}^m$, so that every $G \in \mathcal{U}$ is open in $\mathbb{R}^m$ and $I \subseteq \bigcup_{G \in \mathcal{U}} G$.

Suppose, for the sake of contradiction, that $I$ admits no finite subcover from $\mathcal{U}$.

Set $I_1 = I$, and write $[a_1^i, b_1^i] = [a^i, b^i]$ for each $i \in \{1, \dots, m\}$. Bisecting each coordinate interval $[a_1^i, b_1^i]$ at its midpoint $c_1^i = \frac{1}{2}(a_1^i + b_1^i)$ produces two closed subintervals $[a_1^i, c_1^i]$ and $[c_1^i, b_1^i]$, each of length $\frac{1}{2}(b^i - a^i)$. Forming all Cartesian products of one chosen half-interval from each coordinate partitions $I_1$ into $2^m$ closed $m$-dimensional sub-blocks whose union is $I_1$. If each of these $2^m$ sub-blocks admitted a finite subcover from $\mathcal{U}$, then taking the union of those $2^m$ finite subfamilies would yield a finite subcover of $I_1$ from $\mathcal{U}$, contradicting the assumption. Therefore, at least one of the $2^m$ sub-blocks admits no finite subcover from $\mathcal{U}$; select one such sub-block and denote it by $I_2 = \prod_{i=1}^m [a_2^i, b_2^i]$.

Repeating this bisection procedure inductively yields a nested sequence of closed $m$-dimensional blocks
$$
I = I_1 \supseteq I_2 \supseteq \dots \supseteq I_n \supseteq \dots \tag{1}
$$
such that for every $n \ge 1$:
- $I_n = \{x = (x^1, \dots, x^m) \in \mathbb{R}^m \mid a_n^i \le x^i \le b_n^i \text{ for } i = 1, \dots, m\}$ admits no finite subcover from $\mathcal{U}$;
- for each $i \in \{1, \dots, m\}$, the coordinate intervals $[a_n^i, b_n^i]$ form a nested sequence $[a_1^i, b_1^i] \supseteq [a_2^i, b_2^i] \supseteq \dots$ with length
$$
b_n^i - a_n^i = \frac{b^i - a^i}{2^{n-1}}. \tag{2}
$$

For each fixed $i \in \{1, \dots, m\}$, $([a_n^i, b_n^i])_{n=1}^\infty$ is a nested sequence of closed bounded intervals in $\mathbb{R}$ whose lengths satisfy $\lim_{n \to \infty} (b_n^i - a_n^i) = \lim_{n \to \infty} 2^{-(n-1)}(b^i - a^i) = 0$ by step 2. By `Lemma: The Cauchy-Cantor Principle of Nested Intervals` (`Module 2, Chapter 3`), there exists a unique point $\xi^i \in \bigcap_{n=1}^\infty [a_n^i, b_n^i]$ for each $i \in \{1, \dots, m\}$. Defining $\xi = (\xi^1, \dots, \xi^m) \in \mathbb{R}^m$, it follows from step 1 that
$$
\xi \in \bigcap_{n=1}^\infty I_n \subseteq I. \tag{3}
$$

Since $\xi \in I$ by step 3 and $\mathcal{U}$ is an open cover of $I$, there exists an open set $G \in \mathcal{U}$ such that $\xi \in G$. Because $G$ is open in $\mathbb{R}^m$, there exists $\delta > 0$ such that
$$
B(\xi; \delta) \subseteq G. \tag{4}
$$

Let $L = \max_{1 \le i \le m} (b^i - a^i) \ge 0$. For any $n \ge 1$ and any $x = (x^1, \dots, x^m) \in I_n$, both $x^i$ and $\xi^i$ belong to $[a_n^i, b_n^i]$, so step 2 gives $|x^i - \xi^i| \le b_n^i - a_n^i = 2^{-(n-1)}(b^i - a^i) \le 2^{-(n-1)} L$ for every $i \in \{1, \dots, m\}$. Applying the coordinate equivalence inequality $d(x, \xi) \le \sqrt{m} \max_{1 \le i \le m} |x^i - \xi^i|$ yields
$$
d(x, \xi) \le \sqrt{m} \max_{1 \le i \le m} |x^i - \xi^i| \le \frac{\sqrt{m}\, L}{2^{n-1}}. \tag{5}
$$

Since $\lim_{n \to \infty} 2^{-(n-1)} \sqrt{m}\, L = 0$, there exists $N \in \mathbb{N}$ such that $\frac{\sqrt{m}\, L}{2^{N-1}} < \delta$. By step 5, every $x \in I_N$ satisfies $d(x, \xi) < \delta$, so $I_N \subseteq B(\xi; \delta)$. Combining this inclusion with step 4 gives
$$
I_N \subseteq B(\xi; \delta) \subseteq G. \tag{6}
$$

Step 6 shows that the single set $G \in \mathcal{U}$ covers $I_N$, so $\{G\}$ is a finite subcover of $I_N$ from $\mathcal{U}$. This contradicts the construction of $I_N$ in step 1 as admitting no finite subcover from $\mathcal{U}$.

Therefore, every open cover $\mathcal{U}$ of $I$ admits a finite subcover, and $I$ is compact.

$$\textbf{Q.E.D.}$$
