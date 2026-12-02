---
dg-publish: true
---
Let $X$ be a non-empty set, $\mathcal{B}$ a filter base in $X$, $f = (f^1, \dots, f^n) : X \to \mathbb{R}^n$ a mapping ($n \in \mathbb{N}$), and $A = (A^1, \dots, A^n) \in \mathbb{R}^n$.

# Part 1: Vector Convergence Implies Coordinatewise Convergence ($\Rightarrow$)
Suppose that $\lim_{\mathcal{B}} f(x) = A$. Let $\varepsilon > 0$ be arbitrary. By definition of the limit over $\mathcal{B}$, there exists $B \in \mathcal{B}$ such that $d(f(x), A) < \varepsilon$ for all $x \in B$. By the Coordinate Equivalence inequality in $\mathbb{R}^n$ ([[Proof of the Metric Axioms and Coordinate Equivalence of the Euclidean Distance]]), for every coordinate index $i \in \{1, \dots, n\}$ and every $x \in B$,
$$|f^i(x) - A^i| \le d(f(x), A) < \varepsilon. \tag{1}$$
Because $\varepsilon > 0$ was arbitrary, step 1 establishes that $\lim_{\mathcal{B}} f^i(x) = A^i$ for every $i \in \{1, \dots, n\}$.

---
# Part 2: Coordinatewise Convergence Implies Vector Convergence ($\Leftarrow$)
Conversely, suppose that $\lim_{\mathcal{B}} f^i(x) = A^i$ for every $i \in \{1, \dots, n\}$. Let $\varepsilon > 0$ be arbitrary. For each $i \in \{1, \dots, n\}$, there exists $B_i \in \mathcal{B}$ such that
$$|f^i(x) - A^i| < \frac{\varepsilon}{\sqrt{n}} \quad \text{for all } x \in B_i. \tag{2}$$
By finite induction on the downward-directedness axiom of a filter base, there exists $B \in \mathcal{B}$ such that
$$B \subseteq \bigcap_{i=1}^n B_i. \tag{3}$$
Indeed, setting $\tilde{B}_1 := B_1 \in \mathcal{B}$ and inductively choosing $\tilde{B}_{i+1} \in \mathcal{B}$ with $\tilde{B}_{i+1} \subseteq \tilde{B}_i \cap B_{i+1}$ for $i = 1, \dots, n - 1$ produces $B := \tilde{B}_n \in \mathcal{B}$ satisfying step 3. For every $x \in B$, step 3 implies $x \in B_i$ for all $i \in \{1, \dots, n\}$, so step 2 holds for all $i \in \{1, \dots, n\}$ simultaneously, and hence $\max_{1 \le i \le n} |f^i(x) - A^i| < \varepsilon / \sqrt{n}$. Applying the Coordinate Equivalence inequality in $\mathbb{R}^n$ ([[Proof of the Metric Axioms and Coordinate Equivalence of the Euclidean Distance]]) yields, for every $x \in B$,
$$d(f(x), A) \le \sqrt{n} \max_{1 \le i \le n} |f^i(x) - A^i| < \sqrt{n} \cdot \frac{\varepsilon}{\sqrt{n}} = \varepsilon. \tag{4}$$
Since $\varepsilon > 0$ was arbitrary and $B \in \mathcal{B}$, step 4 establishes that $\lim_{\mathcal{B}} f(x) = A$.

$$\textbf{Q.E.D.}$$