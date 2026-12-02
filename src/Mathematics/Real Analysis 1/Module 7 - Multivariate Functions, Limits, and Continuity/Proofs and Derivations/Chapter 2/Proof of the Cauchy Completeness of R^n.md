---
dg-publish: true
---
Let $n \in \mathbb{N}$ and let $\{y_k\}_{k=1}^\infty$ be a sequence in $\mathbb{R}^n$, with $y_k = (y_k^1, \dots, y_k^n)$ for each $k \in \mathbb{N}$.

# Part 1: Equivalence of the Cauchy Condition in $\mathbb{R}^n$ and Componentwise in $\mathbb{R}$
Suppose first that $\{y_k\}_{k=1}^\infty$ is a Cauchy sequence in $\mathbb{R}^n$. Given $\varepsilon > 0$, there exists $N \in \mathbb{N}$ such that $d(y_{k_1}, y_{k_2}) < \varepsilon$ for all $k_1, k_2 > N$. By the Coordinate Equivalence inequality in $\mathbb{R}^n$ ([[Proof of the Metric Axioms and Coordinate Equivalence of the Euclidean Distance]]), for every $i \in \{1, \dots, n\}$ and all $k_1, k_2 > N$,
$$|y_{k_1}^i - y_{k_2}^i| \le d(y_{k_1}, y_{k_2}) < \varepsilon. \tag{1}$$
Thus each coordinate sequence $\{y_k^i\}_{k=1}^\infty$ ($i = 1, \dots, n$) is a Cauchy sequence in $\mathbb{R}$.

Conversely, suppose that each coordinate sequence $\{y_k^i\}_{k=1}^\infty$ ($i = 1, \dots, n$) is a Cauchy sequence in $\mathbb{R}$. Given $\varepsilon > 0$, for each $i \in \{1, \dots, n\}$ there exists $N_i \in \mathbb{N}$ such that
$$|y_{k_1}^i - y_{k_2}^i| < \frac{\varepsilon}{\sqrt{n}} \quad \text{for all } k_1, k_2 > N_i. \tag{2}$$
Set $N := \max_{1 \le i \le n} N_i \in \mathbb{N}$. For all $k_1, k_2 > N$, one has $k_1, k_2 > N_i$ for every $i \in \{1, \dots, n\}$, so step 2 and the Coordinate Equivalence inequality in $\mathbb{R}^n$ give
$$d(y_{k_1}, y_{k_2}) \le \sqrt{n} \max_{1 \le i \le n} |y_{k_1}^i - y_{k_2}^i| < \sqrt{n} \cdot \frac{\varepsilon}{\sqrt{n}} = \varepsilon. \tag{3}$$
Hence $\{y_k\}_{k=1}^\infty$ is a Cauchy sequence in $\mathbb{R}^n$.

---
# Part 2: Equivalence with Convergence in $\mathbb{R}^n$
By the [[Proof of the Cauchy Criterion for Sequences|Theorem: Cauchy Criterion for Convergence]] (Module 3, Chapter 1), each real coordinate sequence $\{y_k^i\}_{k=1}^\infty$ is a Cauchy sequence in $\mathbb{R}$ if and only if $\{y_k^i\}_{k=1}^\infty$ converges to some $A^i \in \mathbb{R}$. Combining Part 1 with this one-dimensional criterion, $\{y_k\}_{k=1}^\infty$ is a Cauchy sequence in $\mathbb{R}^n$ if and only if there exists $A = (A^1, \dots, A^n) \in \mathbb{R}^n$ such that $\lim_{k \to \infty} y_k^i = A^i$ for every $i \in \{1, \dots, n\}$. Specializing [[Proof of the Coordinatewise Characterization of Convergence in R^n]] to the sequence filter base $\mathcal{B}(\mathbb{N}) = \{ \{k \in \mathbb{N} \mid k > N\} \mid N \in \mathbb{N} \}$ shows that $\lim_{k \to \infty} y_k^i = A^i$ for all $i \in \{1, \dots, n\}$ if and only if $\lim_{k \to \infty} y_k = A$ in $\mathbb{R}^n$. Therefore, $\{y_k\}_{k=1}^\infty$ converges to a point in $\mathbb{R}^n$ if and only if it is a Cauchy sequence in $\mathbb{R}^n$.

$$\textbf{Q.E.D.}$$