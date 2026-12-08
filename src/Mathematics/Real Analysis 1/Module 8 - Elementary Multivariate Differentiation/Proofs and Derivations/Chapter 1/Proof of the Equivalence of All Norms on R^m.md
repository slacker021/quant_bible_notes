---
dg-publish: true
---
Let $m \in \mathbb{N}$, and let $\|\cdot\|_a$ and $\|\cdot\|_b$ be any two norms on $\mathbb{R}^m$ satisfying the [[Chapter 1 - Inner Products and Norms|abstract norm axioms]]. Denote by $\|\cdot\|_2$ the standard Euclidean norm on $\mathbb{R}^m$ inducing the [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|Euclidean metric]] $d(x, y) := \|x - y\|_2$.

---
# Part 1
First, let $\|\cdot\|$ be any abstract norm on $\mathbb{R}^m$, and let $\{e_1, \dots, e_m\}$ be the [[Chapter 2 - Bases|standard basis]] of $\mathbb{R}^m$. Because each standard basis vector satisfies $e_i \neq 0$, positive definiteness of $\|\cdot\|$ forces $\|e_i\| > 0$ for every $i \in \{1, \dots, m\}$, so the constant
$$
\begin{gather}
C_0 := \left(\sum_{i=1}^m \|e_i\|^2\right)^{1/2} > 0 \tag{1}
\end{gather}
$$
is strictly positive. Let $x = (x^1, \dots, x^m) = \sum_{i=1}^m x^i e_i \in \mathbb{R}^m$ be arbitrary. Applying [[Proof of the Generalized Triangle Inequality for Finite Sums in Normed Spaces|Part 2 of the generalized triangle inequality for finite sums in normed spaces]] in $(\mathbb{R}^m, \|\cdot\|)$ and the [[Proof of the Cauchy-Schwarz Inequality|Cauchy-Schwarz inequality]] in $\mathbb{R}^m$ (under the Euclidean inner product) to $(|x^1|, \dots, |x^m|)$ and $(\|e_1\|, \dots, \|e_m\|)$ yields, using step 1:
$$
\begin{gather}
\|x\| = \left\|\sum_{i=1}^m x^i e_i\right\| \le \sum_{i=1}^m |x^i|\,\|e_i\| \le \left(\sum_{i=1}^m (x^i)^2\right)^{1/2} \left(\sum_{i=1}^m \|e_i\|^2\right)^{1/2} = C_0 \|x\|_2. \tag{2}
\end{gather}
$$

Next, for all $x, y \in \mathbb{R}^m$, writing $x = (x - y) + y$ and $y = (y - x) + x$ and applying the triangle inequality and absolute homogeneity ($\|y - x\| = \|(-1)(x - y)\| = \|x - y\|$) together with step 2 yields:
$$
\begin{gather}
\big|\|x\| - \|y\|\big| \le \|x - y\| \le C_0 \|x - y\|_2 = C_0 d(x, y). \tag{3}
\end{gather}
$$
For any $a \in \mathbb{R}^m$ and $\varepsilon > 0$, choosing $\delta := \varepsilon / C_0 > 0$ ensures via step 3 that $d(x, a) < \delta \implies |\|x\| - \|a\|| < \varepsilon$. Thus the function $x \mapsto \|x\|$ is [[Chapter 2 - Limits and Continuity of Functions of Several Variables|continuous]] on $(\mathbb{R}^m, d)$.

Consider now the Euclidean unit sphere $S := S(0; 1) = \{u \in \mathbb{R}^m \mid \|u\|_2 = 1\} = \{u \in \mathbb{R}^m \mid d(0, u) = 1\}$. By [[Proof of the Topological Classification of Euclidean Balls, Exteriors, and Spheres|Part 3 of the topological classification of Euclidean balls, exteriors, and spheres]], $S$ is closed in $\mathbb{R}^m$. Because $e_1 \in S$, $S$ is non-empty; moreover, for all $u, v \in S$ the Euclidean triangle inequality gives $d(u, v) \le d(u, 0) + d(0, v) = 2$, so $S$ is [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|bounded]]. By the [[Proof of the Heine-Borel Characterization of Compactness in R^m|Heine-Borel characterization of compactness in $\mathbb{R}^m$]], $S$ is non-empty and compact in $\mathbb{R}^m$. Restricting the continuous function $x \mapsto \|x\|$ to $S$ yields a [[Chapter 2 - Limits and Continuity of Functions of Several Variables|continuous function on $S$]], so [[Proof of the Global Properties of Continuous Mappings on Compact Sets|Part 3 of the global properties of continuous mappings on compact sets]] provides a point $u_* \in S$ attaining the global minimum:
$$
\begin{gather}
c_0 := \|u_*\| = \min_{u \in S} \|u\|. \tag{4}
\end{gather}
$$
Because $\|u_*\|_2 = 1$, $u_* \neq 0$, whence positive definiteness of $\|\cdot\|$ forces $c_0 > 0$. For $x = 0$, positive definiteness gives $\|0\| = 0 = c_0\|0\|_2$. For any $x \in \mathbb{R}^m \setminus \{0\}$, one has $\|x\|_2 > 0$, so $u := \frac{1}{\|x\|_2} x$ satisfies $\|u\|_2 = 1$ and lies in $S$; step 4 and absolute homogeneity of $\|\cdot\|$ therefore give:
$$
\begin{gather}
c_0 \le \left\|\frac{1}{\|x\|_2} x\right\| = \frac{1}{\|x\|_2}\,\|x\| \implies c_0 \|x\|_2 \le \|x\|. \tag{5}
\end{gather}
$$

Applying steps 2 and 5 to both $\|\cdot\|_a$ and $\|\cdot\|_b$ furnishes positive constants $c_a, C_a, c_b, C_b > 0$ such that for every $x \in \mathbb{R}^m$:
$$
\begin{gather}
c_a \|x\|_2 \le \|x\|_a \le C_a \|x\|_2 \qquad \text{and} \qquad c_b \|x\|_2 \le \|x\|_b \le C_b \|x\|_2. \tag{6}
\end{gather}
$$
Rearranging step 6 into $\frac{1}{C_a}\|x\|_a \le \|x\|_2 \le \frac{1}{c_a}\|x\|_a$ yields:
$$
\begin{gather}
c\,\|x\|_a \le \|x\|_b \le C\,\|x\|_a \qquad \text{for all } x \in \mathbb{R}^m, \tag{7}
\end{gather}
$$
where $c := \frac{c_b}{C_a} > 0$ and $C := \frac{C_b}{c_a} > 0$, establishing Part 1.

---
# Part 2
Let $n \in \mathbb{N}$, let $\|\cdot\|_a, \|\cdot\|_b$ be any two norms on $\mathbb{R}^m$ with induced metrics $d_a(x, y) := \|x - y\|_a$ and $d_b(x, y) := \|x - y\|_b$, and let $\|\cdot\|_{a'}, \|\cdot\|_{b'}$ be any two norms on $\mathbb{R}^n$ with induced metrics $d_{a'}(u, v) := \|u - v\|_{a'}$ and $d_{b'}(u, v) := \|u - v\|_{b'}$. By Part 1 (step 7), there exist positive constants $c_1, C_1, c_2, C_2 > 0$ such that for all $x, y \in \mathbb{R}^m$ and $u, v \in \mathbb{R}^n$:
$$
\begin{gather}
c_1 d_a(x, y) \le d_b(x, y) \le C_1 d_a(x, y), \qquad c_2 d_{a'}(u, v) \le d_{b'}(u, v) \le C_2 d_{a'}(u, v). \tag{8}
\end{gather}
$$
For any center $x_0 \in \mathbb{R}^m$ and radius $r > 0$, denoting the open balls by $B_a(x_0; r) := \{x \in \mathbb{R}^m \mid d_a(x_0, x) < r\}$ and $B_b(x_0; r) := \{x \in \mathbb{R}^m \mid d_b(x_0, x) < r\}$, step 8 yields the nested ball inclusions:
$$
\begin{gather}
B_a\!\left(x_0; \frac{r}{C_1}\right) \subseteq B_b(x_0; r) \subseteq B_a\!\left(x_0; \frac{r}{c_1}\right). \tag{9}
\end{gather}
$$

By symmetry between $(a, a')$ and $(b, b')$, step 8 and step 9 imply the identity of every norm-induced concept:

1. **Openness, Closedness, and Compactness:** By step 9, a subset $G \subseteq \mathbb{R}^m$ contains a $d_b$-open ball around each $x_0 \in G$ if and only if it contains a $d_a$-open ball around each $x_0 \in G$. Thus $G$ is open under $d_a$ if and only if it is open under $d_b$. Taking complements in $\mathbb{R}^m$ proves that closed subsets coincide under $d_a$ and $d_b$, and because [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|compactness]] is defined purely via open coverings, compact subsets coincide under $d_a$ and $d_b$.
2. **Boundedness:** The empty set is bounded in every norm. For any non-empty subset $E \subseteq \mathbb{R}^m$, step 8 gives $c_1 \sup_{x, y \in E} d_a(x, y) \le \sup_{x, y \in E} d_b(x, y) \le C_1 \sup_{x, y \in E} d_a(x, y)$, so $E$ has finite diameter in $d_a$ if and only if it has finite diameter in $d_b$.
3. **Sequence Convergence and Cauchy Sequences:** For any sequence $\{x_k\}_{k=1}^\infty$ in $\mathbb{R}^m$ and $A \in \mathbb{R}^m$, step 8 implies that $d_a(x_k, A) < \varepsilon / C_1 \implies d_b(x_k, A) < \varepsilon$ and $d_b(x_k, A) < c_1 \varepsilon \implies d_a(x_k, A) < \varepsilon$; hence $x_k \to A$ in $d_a$ if and only if $x_k \to A$ in $d_b$. Applying the identical rescaling to $d_a(x_k, x_r)$ and $d_b(x_k, x_r)$ shows that [[Chapter 2 - Limits and Continuity of Functions of Several Variables|Cauchy sequences]] coincide under $d_a$ and $d_b$.
4. **Continuity and Uniform Continuity:** Let $E \subseteq \mathbb{R}^m$ and $f : E \to \mathbb{R}^n$. Given $\varepsilon > 0$, if $\delta_a > 0$ satisfies $d_a(x_1, x_2) < \delta_a \implies d_{a'}(f(x_1), f(x_2)) < \varepsilon / C_2$, then setting $\delta_b := c_1 \delta_a > 0$ ensures via step 8 that $d_b(x_1, x_2) < \delta_b \implies d_a(x_1, x_2) < \delta_a \implies d_{a'}(f(x_1), f(x_2)) < \varepsilon / C_2 \implies d_{b'}(f(x_1), f(x_2)) < \varepsilon$. Hence uniform continuity on $E$—and, fixing $x_2 := x_0 \in E$, [[Chapter 2 - Limits and Continuity of Functions of Several Variables|pointwise continuity]] at $x_0$—is identical under $(d_a, d_{a'})$ and $(d_b, d_{b'})$.
5. **Landau Asymptotic Relations $o$ and $O$:** Let $X$ be a non-empty set, $\mathcal{B}$ a filter base in $X$, $f : X \to \mathbb{R}^m$, and $g : X \to \mathbb{R}^n$.
   - If $f(x) = o(g(x))$ over $\mathcal{B}$ with respect to $(\|\cdot\|_a, \|\cdot\|_{a'})$, there exist $B_0 \in \mathcal{B}$ and $\alpha_a : X \to \mathbb{R}$ with $\lim_{\mathcal{B}} \alpha_a(x) = 0$ such that $\|f(x)\|_a = \alpha_a(x)\,\|g(x)\|_{a'}$ for all $x \in B_0$. Define $\alpha_b : X \to \mathbb{R}$ by $\alpha_b(x) := \|f(x)\|_b / \|g(x)\|_{b'}$ when $x \in B_0$ and $g(x) \neq 0$, and $\alpha_b(x) := 0$ otherwise. At any $x \in B_0$ with $g(x) = 0$, positive definiteness gives $\|g(x)\|_{a'} = \|g(x)\|_{b'} = 0$, forcing $\|f(x)\|_a = 0$, $f(x) = 0$, and $\|f(x)\|_b = 0 = \alpha_b(x)\,\|g(x)\|_{b'}$. At any $x \in B_0$ with $g(x) \neq 0$, step 8 (applied with $y = 0$ and $v = 0$) yields $\|f(x)\|_b = \alpha_b(x)\,\|g(x)\|_{b'}$ and:
     $$
     \begin{gather}
     0 \le \alpha_b(x) = \frac{\|f(x)\|_b}{\|g(x)\|_{b'}} \le \frac{C_1 \|f(x)\|_a}{c_2 \|g(x)\|_{a'}} = \frac{C_1}{c_2} \alpha_a(x) \le \frac{C_1}{c_2} |\alpha_a(x)|. \tag{10}
     \end{gather}
     $$
     Because $\lim_{\mathcal{B}} |\alpha_a(x)| = 0$, [[Proof of Arithmetic Operations on Limits|arithmetic operations on limits]], [[Proof of General Limit Properties|general limit properties]], and [[Proof of Passage to Limit and Inequalities|Theorem 3 of passage to limit and inequalities]] applied to step 10 force $\lim_{\mathcal{B}} \alpha_b(x) = 0$, giving $f(x) = o(g(x))$ under $(\|\cdot\|_b, \|\cdot\|_{b'})$.
   - If $f(x) = O(g(x))$ over $\mathcal{B}$ with respect to $(\|\cdot\|_a, \|\cdot\|_{a'})$, there exist $B_0 \in \mathcal{B}$ and $K > 0$ such that $\|f(x)\|_a \le K\,\|g(x)\|_{a'}$ for all $x \in B_0$. By step 8, $\|f(x)\|_b \le C_1 \|f(x)\|_a \le C_1 K\,\|g(x)\|_{a'} \le \frac{C_1 K}{c_2}\,\|g(x)\|_{b'}$ for all $x \in B_0$ with $\frac{C_1 K}{c_2} > 0$, giving $f(x) = O(g(x))$ under $(\|\cdot\|_b, \|\cdot\|_{b'})$.

By symmetry between $(a, a')$ and $(b, b')$, every metric, topological, and asymptotic notion listed in Part 2 is invariant across all pairs of norms on $\mathbb{R}^m$ and $\mathbb{R}^n$.
$$\textbf{Q.E.D.}$$