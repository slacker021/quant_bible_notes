---
dg-publish: true
---
Let $m, n \in \mathbb{N}$, equip $\mathbb{R}^m$ and $\mathbb{R}^n$ with their standard Euclidean inner products and norms $\|\cdot\|_2$ (with Euclidean metric $d$ on $\mathbb{R}^n$), and equip $\mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$ with the operator norm $\|\cdot\|_{\mathrm{op}}$ and its induced metric $d_{\mathrm{op}}(L_1, L_2) := \|L_1 - L_2\|_{\mathrm{op}}$ ([[Chapter 6 - Consequences of Singular Value Decomposition]], [[Proof of Norm Axioms and Metric Structure of the Operator Norm]]). Let $\{L_k\}_{k=1}^\infty$ be an arbitrary Cauchy sequence in $\bigl(\mathcal{L}(\mathbb{R}^m, \mathbb{R}^n), d_{\mathrm{op}}\bigr)$, so that for every $\varepsilon > 0$ there exists $N \in \mathbb{N}$ satisfying $\|L_k - L_r\|_{\mathrm{op}} < \varepsilon$ for all $k, r > N$.

### Pointwise Cauchy Property and Candidate Limit Mapping
Fix an arbitrary vector $x \in \mathbb{R}^m$. If $x = 0$, then Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] yields $L_k(0) = 0$ for every $k \in \mathbb{N}$, so the constant sequence $\{L_k(0)\}_{k=1}^\infty$ converges in $(\mathbb{R}^n, d)$ to $0 \in \mathbb{R}^n$.

Suppose now that $x \neq 0$, so $\|x\|_2 > 0$. Let $\varepsilon > 0$ be arbitrary. Because $\{L_k\}_{k=1}^\infty$ is Cauchy in $d_{\mathrm{op}}$, there exists $N \in \mathbb{N}$ such that $\|L_k - L_r\|_{\mathrm{op}} < \varepsilon / \|x\|_2$ for all $k, r > N$. Because $\dim \mathbb{R}^m = m \ge 1$, Part 3 of [[Proof of Alternative Characterizations of the Operator Norm]] applied to $L_k - L_r \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$ yields, for all $k, r > N$:
$$
\begin{gather}
d\bigl(L_k(x), L_r(x)\bigr) = \|L_k(x) - L_r(x)\|_2 = \|(L_k - L_r)(x)\|_2 \le \|L_k - L_r\|_{\mathrm{op}}\,\|x\|_2 < \frac{\varepsilon}{\|x\|_2}\,\|x\|_2 = \varepsilon. \tag{1}
\end{gather}
$$
Step 1 certifies that $\{L_k(x)\}_{k=1}^\infty$ is a Cauchy sequence in $(\mathbb{R}^n, d)$ ([[Chapter 2 - Limits and Continuity of Functions of Several Variables]]). By [[Proof of the Cauchy Completeness of R^n]] and limit uniqueness ([[Proof of the Uniqueness and Ultimate Boundedness of Limits in R^n]]), $\{L_k(x)\}_{k=1}^\infty$ converges to a unique vector in $\mathbb{R}^n$. Consequently, setting
$$
\begin{gather}
L(x) := \lim_{k \to \infty} L_k(x) \in \mathbb{R}^n \qquad \text{for every } x \in \mathbb{R}^m \tag{2}
\end{gather}
$$
defines a mapping $L : \mathbb{R}^m \to \mathbb{R}^n$ unambiguously.

### Linearity of the Limit Mapping $L$
Let $x_1, x_2 \in \mathbb{R}^m$ and $\lambda_1, \lambda_2 \in \mathbb{R}$ be arbitrary. Write each mapping in standard-basis coordinates as $L_k = (L_k^1, \dots, L_k^n)$ and $L = (L^1, \dots, L^n)$. Because each $L_k \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$, linearity holds componentwise for every $j \in \{1, \dots, n\}$ and $k \in \mathbb{N}$:
$$
\begin{gather}
L_k^j(\lambda_1 x_1 + \lambda_2 x_2) = \lambda_1 L_k^j(x_1) + \lambda_2 L_k^j(x_2). \tag{3}
\end{gather}
$$
By [[Proof of the Coordinatewise Characterization of Convergence in R^n]] (specialized to the sequence base $\mathcal{B}(\mathbb{N})$) and step 2, $\lim_{k \to \infty} L_k^j(x) = L^j(x)$ for every $x \in \mathbb{R}^m$ and every $j \in \{1, \dots, n\}$. Passing to the limit $k \to \infty$ in step 3 via Theorems 1 and 4 of [[Proof of Arithmetic Operations Involving Limits]] gives, for every $j \in \{1, \dots, n\}$:
$$
\begin{gather}
L^j(\lambda_1 x_1 + \lambda_2 x_2) = \lim_{k \to \infty} L_k^j(\lambda_1 x_1 + \lambda_2 x_2) = \lim_{k \to \infty} \bigl(\lambda_1 L_k^j(x_1) + \lambda_2 L_k^j(x_2)\bigr) = \lambda_1 L^j(x_1) + \lambda_2 L^j(x_2). \tag{4}
\end{gather}
$$
Specializing step 4 to $(\lambda_1, \lambda_2) = (1, 1)$ and $(\lambda_1, \lambda_2) = (\lambda, 0)$ shows that every coordinate function $L^j$ belongs to $\mathcal{L}(\mathbb{R}^m, \mathbb{R})$. By Part 1 of [[Proof of the Coordinatewise Characterization of Linearity in Arbitrary Bases]] (with standard bases), $L \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$.

### Operator-Norm Convergence and Uniqueness
Let $\varepsilon > 0$ be arbitrary. Because $\{L_k\}_{k=1}^\infty$ is Cauchy in $d_{\mathrm{op}}$, there exists $N \in \mathbb{N}$ such that $\|L_k - L_r\|_{\mathrm{op}} < \varepsilon / 2$ for all $k, r > N$. Fix any integer $k > N$ and any vector $u \in \mathbb{R}^m$ satisfying $\|u\|_2 \le 1$. By Part 3 of [[Proof of Alternative Characterizations of the Operator Norm]], every $r > N$ satisfies:
$$
\begin{gather}
\|L_k(u) - L_r(u)\|_2 = \|(L_k - L_r)(u)\|_2 \le \|L_k - L_r\|_{\mathrm{op}}\,\|u\|_2 < \frac{\varepsilon}{2} \cdot 1 = \frac{\varepsilon}{2}. \tag{5}
\end{gather}
$$
Applying Part 2 of [[Proof of the Triangle Inequality and Reverse Triangle Inequality]] (reverse triangle inequality in $\mathbb{R}^n$) to $L_k(u) - L_r(u)$ and $L_k(u) - L(u)$ gives, for every $r \in \mathbb{N}$:
$$
\begin{gather}
0 \le \big|\|L_k(u) - L_r(u)\|_2 - \|L_k(u) - L(u)\|_2\big| \le \|L(u) - L_r(u)\|_2 = d\bigl(L_r(u), L(u)\bigr). \tag{6}
\end{gather}
$$
Because $\lim_{r \to \infty} d\bigl(L_r(u), L(u)\bigr) = 0$ by step 2, for every $\eta > 0$ there exists $R \in \mathbb{N}$ such that $d\bigl(L_r(u), L(u)\bigr) < \eta$ for all $r > R$, whence step 6 gives $\lim_{r \to \infty} \|L_k(u) - L_r(u)\|_2 = \|L_k(u) - L(u)\|_2$. Setting $z_r := \frac{\varepsilon}{2} - \|L_k(u) - L_r(u)\|_2$, step 5 gives $z_r > 0$ for all $r > N$, while Theorems 1 and 4 of [[Proof of Arithmetic Operations Involving Limits]] give $\lim_{r \to \infty} z_r = \frac{\varepsilon}{2} - \|L_k(u) - L(u)\|_2$. Applying Corollary 3 of [[Proof of the Corollary for Limit Inequalities]] (with $b = 0$) yields $\frac{\varepsilon}{2} - \|L_k(u) - L(u)\|_2 \ge 0$, that is:
$$
\begin{gather}
\|(L_k - L)(u)\|_2 = \|L_k(u) - L(u)\|_2 \le \frac{\varepsilon}{2} \qquad \text{for every } u \in \mathbb{R}^m \text{ with } \|u\|_2 \le 1. \tag{7}
\end{gather}
$$
Because $L_k - L \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$ ([[Chapter 1 - Vector Space of Linear Maps]]) and step 7 holds uniformly for all $u \in \mathbb{R}^m$ with $\|u\|_2 \le 1$, taking the maximum over $\{u \in \mathbb{R}^m : \|u\|_2 \le 1\}$ in the definition of $\|\cdot\|_{\mathrm{op}}$ ([[Proof of Norm Axioms and Metric Structure of the Operator Norm]]) gives, for all $k > N$:
$$
\begin{gather}
d_{\mathrm{op}}(L_k, L) = \|L_k - L\|_{\mathrm{op}} = \max\{\|(L_k - L)(u)\|_2 : u \in \mathbb{R}^m,\; \|u\|_2 \le 1\} \le \frac{\varepsilon}{2} < \varepsilon. \tag{8}
\end{gather}
$$
Since $\varepsilon > 0$ was arbitrary, step 8 establishes that $\lim_{k \to \infty} \|L_k - L\|_{\mathrm{op}} = 0$.

Finally, if $\tilde{L} \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$ also satisfies $\lim_{k \to \infty} \|L_k - \tilde{L}\|_{\mathrm{op}} = 0$, then Part 3 of [[Proof of Norm Axioms and Metric Structure of the Operator Norm]] (triangle inequality and symmetry of $d_{\mathrm{op}}$) yields, for all $k \in \mathbb{N}$:
$$
\begin{gather}
0 \le d_{\mathrm{op}}(L, \tilde{L}) \le d_{\mathrm{op}}(L, L_k) + d_{\mathrm{op}}(L_k, \tilde{L}) = \|L_k - L\|_{\mathrm{op}} + \|L_k - \tilde{L}\|_{\mathrm{op}}. \tag{9}
\end{gather}
$$
For any $\varepsilon > 0$, choosing $K \in \mathbb{N}$ large enough that $\|L_K - L\|_{\mathrm{op}} < \varepsilon / 2$ and $\|L_K - \tilde{L}\|_{\mathrm{op}} < \varepsilon / 2$ makes $0 \le d_{\mathrm{op}}(L, \tilde{L}) < \varepsilon$ by step 9; hence $d_{\mathrm{op}}(L, \tilde{L}) = 0$, and identity of indiscernibles (Part 3 of [[Proof of Norm Axioms and Metric Structure of the Operator Norm]]) forces $\tilde{L} = L$. Thus $\bigl(\mathcal{L}(\mathbb{R}^m, \mathbb{R}^n), d_{\mathrm{op}}\bigr)$ is a complete metric space.

$$\textbf{Q.E.D.}$$