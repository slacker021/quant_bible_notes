---
dg-publish: true
---
Let $X$ be a non-empty set, $\mathcal{B}$ a filter base in $X$, and $f : X \to \mathbb{R}^n$ ($n \in \mathbb{N}$) a mapping.

# Part 1: Uniqueness of the Limit
Suppose that $\lim_{\mathcal{B}} f(x) = A_1$ and $\lim_{\mathcal{B}} f(x) = A_2$ for points $A_1, A_2 \in \mathbb{R}^n$. Suppose for contradiction that $A_1 \neq A_2$. By the identity of indiscernibles for the Euclidean distance ([[Proof of the Metric Axioms and Coordinate Equivalence of the Euclidean Distance]]), $d(A_1, A_2) > 0$. Set
$$\varepsilon := \frac{1}{2} d(A_1, A_2) > 0. \tag{1}$$
By the definition of the limit of $f$ over $\mathcal{B}$, there exist $B_1, B_2 \in \mathcal{B}$ such that $f(B_1) \subseteq B(A_1; \varepsilon)$ and $f(B_2) \subseteq B(A_2; \varepsilon)$, which means
$$d(f(x), A_1) < \varepsilon \quad \text{for all } x \in B_1, \qquad d(f(x), A_2) < \varepsilon \quad \text{for all } x \in B_2. \tag{2}$$
By the downward-directedness axiom of a filter base, there exists $B_3 \in \mathcal{B}$ such that $B_3 \subseteq B_1 \cap B_2$. Since every element of a filter base is non-empty, there exists a point $x \in B_3$. Then $x \in B_1$ and $x \in B_2$, so applying the triangle inequality, symmetry of $d$, step 2, and step 1 yields
$$d(A_1, A_2) \le d(A_1, f(x)) + d(f(x), A_2) < \varepsilon + \varepsilon = 2\varepsilon = d(A_1, A_2). \tag{3}$$
Step 3 yields the contradiction $d(A_1, A_2) < d(A_1, A_2)$. Therefore $A_1 = A_2$.

---
# Part 2: Ultimate Boundedness
Suppose that $\lim_{\mathcal{B}} f(x) = A \in \mathbb{R}^n$. Taking $\varepsilon = 1$ in the definition of the limit over $\mathcal{B}$ produces an element $B \in \mathcal{B}$ such that $f(B) \subseteq B(A; 1)$, so $d(f(x), A) < 1$ for all $x \in B$. For any two points $x_1, x_2 \in B$, the triangle inequality gives
$$d(f(x_1), f(x_2)) \le d(f(x_1), A) + d(A, f(x_2)) < 1 + 1 = 2. \tag{4}$$
Taking the supremum over all $x_1, x_2 \in B$ in step 4 shows that the diameter satisfies $d(f(B)) \le 2 < \infty$. Because $f(B)$ is bounded in $\mathbb{R}^n$, $f$ is ultimately bounded over $\mathcal{B}$.

$$\textbf{Q.E.D.}$$