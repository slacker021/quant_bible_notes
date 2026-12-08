---
dg-publish: true
---
Let $m \in \mathbb{N}$ with $m \ge 1$, and let $x_1 = (x_1^1, \dots, x_1^m)$, $x_2 = (x_2^1, \dots, x_2^m)$, and $x_3 = (x_3^1, \dots, x_3^m)$ be arbitrary points in $\mathbb{R}^m$. Define the Euclidean distance function $d : \mathbb{R}^m \times \mathbb{R}^m \to \mathbb{R}$ by
$$d(x_1, x_2) := \sqrt{\sum_{i=1}^m (x_1^i - x_2^i)^2}. \tag{1}$$

---
# Part 1

1. **Non-negativity:** For every $i \in \{1, \dots, m\}$, $(x_1^i - x_2^i)^2 \ge 0$, so the finite sum $\sum_{i=1}^m (x_1^i - x_2^i)^2$ is non-negative. By definition of the principal square root on $[0, \infty)$, $d(x_1, x_2) \ge 0$.

2. **Identity of indiscernibles:** If $x_1 = x_2$, then $x_1^i = x_2^i$ for all $i \in \{1, \dots, m\}$, and step 1 gives $d(x_1, x_2) = \sqrt{\sum_{i=1}^m 0^2} = 0$. Conversely, if $d(x_1, x_2) = 0$, then squaring step 1 yields $\sum_{i=1}^m (x_1^i - x_2^i)^2 = 0$. Because each summand $(x_1^i - x_2^i)^2$ is non-negative, a finite sum of non-negative real numbers equals zero only if every summand equals zero; hence $(x_1^i - x_2^i)^2 = 0$, which implies $x_1^i = x_2^i$ for all $i \in \{1, \dots, m\}$, and thus $x_1 = x_2$.

3. **Symmetry:** For every $i \in \{1, \dots, m\}$, $(x_1^i - x_2^i)^2 = (x_2^i - x_1^i)^2$. Substituting into step 1 gives
$$d(x_1, x_2) = \sqrt{\sum_{i=1}^m (x_1^i - x_2^i)^2} = \sqrt{\sum_{i=1}^m (x_2^i - x_1^i)^2} = d(x_2, x_1). \tag{2}$$

4. **Triangle inequality:** For each $i \in \{1, \dots, m\}$, set $u^i := x_1^i - x_2^i$ and $v^i := x_2^i - x_3^i$, so that $u^i + v^i = x_1^i - x_3^i$. By the Cauchy-Schwarz inequality (Linear Analysis Module 6),
$$\left|\sum_{i=1}^m u^i v^i\right| \le \sqrt{\sum_{i=1}^m (u^i)^2}\sqrt{\sum_{i=1}^m (v^i)^2}. \tag{3}$$
Expanding $d(x_1, x_3)^2$ and applying step 3 yields
$$d(x_1, x_3)^2 = \sum_{i=1}^m (u^i + v^i)^2 = \sum_{i=1}^m (u^i)^2 + 2\sum_{i=1}^m u^i v^i + \sum_{i=1}^m (v^i)^2 \le \sum_{i=1}^m (u^i)^2 + 2\sqrt{\sum_{i=1}^m (u^i)^2}\sqrt{\sum_{i=1}^m (v^i)^2} + \sum_{i=1}^m (v^i)^2. \tag{4}$$
The right-hand side of step 4 factors as
$$\left(\sqrt{\sum_{i=1}^m (u^i)^2} + \sqrt{\sum_{i=1}^m (v^i)^2}\right)^2 = \big(d(x_1, x_2) + d(x_2, x_3)\big)^2. \tag{5}$$
Because both $d(x_1, x_3) \ge 0$ and $d(x_1, x_2) + d(x_2, x_3) \ge 0$, taking the principal square root of step 4 and step 5 preserves the inequality:
$$d(x_1, x_3) \le d(x_1, x_2) + d(x_2, x_3). \tag{6}$$

---
# Part 2

Let $i \in \{1, \dots, m\}$ be arbitrary. Because $(x_1^j - x_2^j)^2 \ge 0$ for every $j \in \{1, \dots, m\}$, omitting the terms with $j \neq i$ yields
$$(x_1^i - x_2^i)^2 \le \sum_{j=1}^m (x_1^j - x_2^j)^2. \tag{7}$$
Taking the principal square root of both sides of step 7 gives
$$|x_1^i - x_2^i| = \sqrt{(x_1^i - x_2^i)^2} \le \sqrt{\sum_{j=1}^m (x_1^j - x_2^j)^2} = d(x_1, x_2). \tag{8}$$

For the upper bound, define $M := \max_{1 \le j \le m} |x_1^j - x_2^j|$; this maximum exists because $\{1, \dots, m\}$ is finite and non-empty ($m \ge 1$). For every $j \in \{1, \dots, m\}$, $|x_1^j - x_2^j| \le M$, and hence $(x_1^j - x_2^j)^2 \le M^2$. Summing over $j = 1, \dots, m$ yields
$$\sum_{j=1}^m (x_1^j - x_2^j)^2 \le \sum_{j=1}^m M^2 = m M^2. \tag{9}$$
Since $m \ge 1$ and $M \ge 0$, taking the principal square root of step 9 produces
$$d(x_1, x_2) \le \sqrt{m M^2} = \sqrt{m}\,M = \sqrt{m}\max_{1 \le j \le m} |x_1^j - x_2^j|. \tag{10}$$
Combining step 8 and step 10 establishes
$$|x_1^i - x_2^i| \le d(x_1, x_2) \le \sqrt{m}\max_{1 \le j \le m} |x_1^j - x_2^j|$$
for all $i \in \{1, \dots, m\}$.

$$\textbf{Q.E.D.}$$
