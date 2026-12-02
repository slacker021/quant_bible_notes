---
dg-publish: true
---
Let $X$ be a non-empty set, $\mathcal{B}$ a filter base in $X$, and $f : X \to \mathbb{R}^n$ ($n \in \mathbb{N}$) a mapping.

# Part 1: Existence of a Limit Implies Vanishing Oscillation ($\Rightarrow$)
Suppose that $\lim_{\mathcal{B}} f(x) = A$ for some $A \in \mathbb{R}^n$. Given $\varepsilon > 0$, there exists $B \in \mathcal{B}$ such that
$$d(f(x), A) < \frac{\varepsilon}{3} \quad \text{for all } x \in B. \tag{1}$$
For any two points $x_1, x_2 \in B$, step 1 and the triangle inequality yield
$$d(f(x_1), f(x_2)) \le d(f(x_1), A) + d(A, f(x_2)) < \frac{\varepsilon}{3} + \frac{\varepsilon}{3} = \frac{2\varepsilon}{3}. \tag{2}$$
Taking the supremum over all $x_1, x_2 \in B$ in step 2 gives
$$\omega(f; B) = \sup_{x_1, x_2 \in B} d(f(x_1), f(x_2)) \le \frac{2\varepsilon}{3} < \varepsilon. \tag{3}$$

---
# Part 2: Vanishing Oscillation Implies Existence of a Limit ($\Leftarrow$)
Conversely, suppose that for every $\varepsilon > 0$ there exists $B \in \mathcal{B}$ such that $\omega(f; B) < \varepsilon$. For each $k \in \mathbb{N}$, taking $\varepsilon = 1/k$ yields an element $B_k \in \mathcal{B}$ satisfying
$$\omega(f; B_k) < \frac{1}{k}. \tag{4}$$
Construct a nested sequence $\{\tilde{B}_k\}_{k=1}^\infty$ in $\mathcal{B}$ inductively by setting $\tilde{B}_1 := B_1$ and, for each $k \ge 2$, using the filter base intersection axiom to select $\tilde{B}_k \in \mathcal{B}$ such that
$$\tilde{B}_k \subseteq \tilde{B}_{k-1} \cap B_k. \tag{5}$$
Because every element of $\mathcal{B}$ is non-empty, for each $k \in \mathbb{N}$ a point $x_k \in \tilde{B}_k$ may be chosen. For any $N \in \mathbb{N}$ and any indices $k_1, k_2 \ge N$, step 5 implies $\tilde{B}_{k_1} \subseteq \tilde{B}_N \subseteq B_N$ and $\tilde{B}_{k_2} \subseteq \tilde{B}_N \subseteq B_N$, so $x_{k_1}, x_{k_2} \in B_N$. Consequently, step 4 gives
$$d(f(x_{k_1}), f(x_{k_2})) \le \omega(f; B_N) < \frac{1}{N} \quad \text{for all } k_1, k_2 \ge N. \tag{6}$$
For any $\eta > 0$, choosing $N \in \mathbb{N}$ with $1/N < \eta$ shows from step 6 that $d(f(x_{k_1}), f(x_{k_2})) < \eta$ for all $k_1, k_2 > N$. Thus $\{f(x_k)\}_{k=1}^\infty$ is a Cauchy sequence in $\mathbb{R}^n$. By [[Proof of the Cauchy Completeness of R^n]], there exists $A \in \mathbb{R}^n$ such that $\lim_{k \to \infty} f(x_k) = A$.

Let $\varepsilon > 0$ be arbitrary. Choose $N \in \mathbb{N}$ sufficiently large so that both
$$\frac{1}{N} < \frac{\varepsilon}{2} \quad \text{and} \quad d(f(x_N), A) < \frac{\varepsilon}{2}. \tag{7}$$
Because $\tilde{B}_N \subseteq B_N$ and $x_N \in \tilde{B}_N \subseteq B_N$, every $x \in \tilde{B}_N$ satisfies $x, x_N \in B_N$, whence step 4 gives $d(f(x), f(x_N)) \le \omega(f; B_N) < 1/N$. Combining this bound with step 7 and the triangle inequality yields, for every $x \in \tilde{B}_N$,
$$d(f(x), A) \le d(f(x), f(x_N)) + d(f(x_N), A) < \frac{1}{N} + \frac{\varepsilon}{2} < \frac{\varepsilon}{2} + \frac{\varepsilon}{2} = \varepsilon. \tag{8}$$
Since $\tilde{B}_N \in \mathcal{B}$ and $\varepsilon > 0$ was arbitrary, step 8 establishes $\lim_{\mathcal{B}} f(x) = A$.

$$\textbf{Q.E.D.}$$