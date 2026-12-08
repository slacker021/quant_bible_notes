---
dg-publish: true
---
Let $m, n \in \mathbb{N}$, let $U(x) \subseteq \mathbb{R}^m$ be an open neighborhood of $x = (x^1, \dots, x^m) \in \mathbb{R}^m$, and let $f \in C^n\bigl(U(x), \mathbb{R}\bigr)$. Equip $\mathbb{R}^m$ with the [[Chapter 1 - The Linear Structure on R^m|Euclidean norm]] $\|\cdot\|_2$ and [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|distance]] $d$.

Because $U(x)$ is open in $\mathbb{R}^m$ and $x \in U(x)$, there exists a radius $r > 0$ such that $B(x; r) \subseteq U(x)$ by the definition of [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|Neighborhood, Interior, Exterior, and Boundary Points]], and hence $B(0; r) \subseteq U(x) - x := \{h \in \mathbb{R}^m \mid x + h \in U(x)\}$. Because $x + t e_1 \in B(x; r) \setminus \{x\}$ for all $0 < t < r$, $x$ is a limit point of $U(x)$ and $0$ is a limit point of $U(x) - x$, with [[Chapter 2 - Limits and Continuity of Functions of Several Variables|punctured filter bases]] $\mathcal{B}_{U(x)}(x) := \{U(x) \cap \mathring{B}(x; \delta) \mid \delta > 0\}$ and $\mathcal{B}_{U(x) - x}(0) := \{(U(x) - x) \cap \mathring{B}(0; \delta) \mid \delta > 0\}$. For every $h \in B(0; r)$ and every $t \in [0, 1]$, $d(x + t h, x) = \|t h\|_2 = t\|h\|_2 \le \|h\|_2 < r$, so $x + t h \in B(x; r) \subseteq U(x)$ and thus $[x, x + h] \subseteq U(x)$.

Define the degree-$n$ remainder $R_n(x; \cdot) : U(x) - x \to \mathbb{R}$ by:
$$
\begin{gather}
R_n(x; h) := f(x + h) - f(x) - \sum_{k=1}^n \frac{1}{k!}(h^1 \partial_1 + \cdots + h^m \partial_m)^k f(x) \qquad \bigl(h \in U(x) - x\bigr). \tag{1}
\end{gather}
$$
Fix any $h \in \mathring{B}(0; r) \subset U(x) - x$, so $h \neq 0$ and $[x, x + h] \subseteq U(x)$. Applying the [[Proof of the Multivariate Taylor Formula with Lagrange Remainder|multivariate Taylor formula with Lagrange remainder]] to $f \in C^n\bigl(U(x), \mathbb{R}\bigr)$ yields a scalar $\theta_h \in (0, 1)$ such that:
$$
\begin{gather}
f(x + h) - f(x) = \sum_{k=1}^{n-1} \frac{1}{k!}(h^1 \partial_1 + \cdots + h^m \partial_m)^k f(x) + \frac{1}{n!}(h^1 \partial_1 + \cdots + h^m \partial_m)^n f(x + \theta_h h), \tag{2}
\end{gather}
$$
where the sum over $k \in \{1, \dots, n - 1\}$ is zero when $n = 1$. Subtracting $\sum_{k=1}^n \frac{1}{k!}(h^1 \partial_1 + \cdots + h^m \partial_m)^k f(x)$ from step 2 and substituting into step 1 isolates the order-$n$ increment:
$$
\begin{gather}
R_n(x; h) = \frac{1}{n!}\Bigl[(h^1 \partial_1 + \cdots + h^m \partial_m)^n f(x + \theta_h h) - (h^1 \partial_1 + \cdots + h^m \partial_m)^n f(x)\Bigr]. \tag{3}
\end{gather}
$$
Expanding both order-$n$ directional operators in step 3 via step 6 of Part 3 of the [[Proof of the Multinomial Expansion and Multi-Index Differential Formula|multinomial expansion and multi-index differential formula]] (valid because $f \in C^n\bigl(U(x), \mathbb{R}\bigr)$ and both $x$ and $x + \theta_h h$ lie in $U(x)$) gives, for every $h \in \mathring{B}(0; r)$:
$$
\begin{gather}
R_n(x; h) = \frac{1}{n!} \sum_{i_1=1}^m \cdots \sum_{i_n=1}^m \Bigl[\partial_{i_1 \dots i_n} f(x + \theta_h h) - \partial_{i_1 \dots i_n} f(x)\Bigr]\,h^{i_1} \cdots h^{i_n}. \tag{4}
\end{gather}
$$

By Part 2 of the [[Proof of the Equivalence Inequalities for Euclidean, Max, and Taxicab Norms on R^m|equivalence inequalities for Euclidean, max, and taxicab norms on $\mathbb{R}^m$]], $|h^i| \le \|h\|_2$ for every $i \in \{1, \dots, m\}$, whence $|h^{i_1} \cdots h^{i_n}| = |h^{i_1}| \cdots |h^{i_n}| \le \|h\|_2^n$ for every $n$-tuple $(i_1, \dots, i_n) \in \{1, \dots, m\}^n$. Applying the [[Proof of the Generalized Triangle Inequality for Finite Sums in Normed Spaces|generalized triangle inequality for finite sums in normed spaces]] on $(\mathbb{R}, |\cdot|)$ to step 4 yields, for every $h \in \mathring{B}(0; r)$:
$$
\begin{gather}
\bigl|R_n(x; h)\bigr| \le \frac{1}{n!} \sum_{i_1=1}^m \cdots \sum_{i_n=1}^m \bigl|\partial_{i_1 \dots i_n} f(x + \theta_h h) - \partial_{i_1 \dots i_n} f(x)\bigr|\,\|h\|_2^n = \eta(h)\,\|h\|_2^n, \tag{5}
\end{gather}
$$
where $\eta : U(x) - x \to \mathbb{R}$ is defined by:
$$
\begin{gather}
\eta(h) := \begin{cases} \dfrac{1}{n!} \sum_{i_1=1}^m \cdots \sum_{i_n=1}^m \bigl|\partial_{i_1 \dots i_n} f(x + \theta_h h) - \partial_{i_1 \dots i_n} f(x)\bigr|, & h \in \mathring{B}(0; r), \\[2mm] 0, & h \in (U(x) - x) \setminus \mathring{B}(0; r). \end{cases} \tag{6}
\end{gather}
$$

To prove $\lim_{\mathcal{B}_{U(x) - x}(0)} \eta(h) = 0$, define the intermediate-point map $\psi : U(x) - x \to U(x)$ by $\psi(h) := x + \theta_h h$ for $h \in \mathring{B}(0; r)$ and $\psi(h) := x + h$ for $h \in (U(x) - x) \setminus \mathring{B}(0; r)$. Because $0 < \theta_h < 1$ strictly on $\mathring{B}(0; r)$, every $h \in \mathring{B}(0; r)$ satisfies:
$$
\begin{gather}
0 < d\bigl(\psi(h), x\bigr) = \theta_h \|h\|_2 < \|h\|_2. \tag{7}
\end{gather}
$$
Given any base element $B_Y = U(x) \cap \mathring{B}(x; \delta_1) \in \mathcal{B}_{U(x)}(x)$ ($\delta_1 > 0$), set $\delta_0 := \min(\delta_1, r) > 0$ and $B_X := (U(x) - x) \cap \mathring{B}(0; \delta_0) = \mathring{B}(0; \delta_0) \in \mathcal{B}_{U(x) - x}(0)$. By step 7, every $h \in B_X$ satisfies $0 < d(\psi(h), x) < \delta_0 \le \delta_1$ and $\psi(h) \in B(x; r) \subseteq U(x)$, so $\psi(B_X) \subseteq B_Y$. Because $f \in C^n\bigl(U(x), \mathbb{R}\bigr)$, each $n$-th order partial derivative $\partial_{i_1 \dots i_n} f$ is continuous at $x$, meaning $\lim_{\mathcal{B}_{U(x)}(x)} |\partial_{i_1 \dots i_n} f(y) - \partial_{i_1 \dots i_n} f(x)| = 0$. Applying the [[Proof of the Limit of a Composite Mapping over Filter Bases|limit of a composite mapping over filter bases]] to each $g_{i_1 \dots i_n}(y) := |\partial_{i_1 \dots i_n} f(y) - \partial_{i_1 \dots i_n} f(x)|$ composed with $\psi$ gives:
$$
\begin{gather}
\lim_{\mathcal{B}_{U(x) - x}(0)} \bigl|\partial_{i_1 \dots i_n} f(x + \theta_h h) - \partial_{i_1 \dots i_n} f(x)\bigr| = 0 \qquad \text{for every } (i_1, \dots, i_n) \in \{1, \dots, m\}^n. \tag{8}
\end{gather}
$$
Applying Theorems 1 and 2 of [[Proof of Arithmetic Operations on Limits|arithmetic operations on limits]] to the finite sum in step 6 using step 8 yields $\lim_{\mathcal{B}_{U(x) - x}(0)} \eta(h) = 0$.

Now define $\alpha : U(x) - x \to \mathbb{R}$ by $\alpha(h) := |R_n(x; h)| / \|h\|_2^n$ for $h \in \mathring{B}(0; r)$ (where $\|h\|_2 > 0$) and $\alpha(h) := 0$ for $h \in (U(x) - x) \setminus \mathring{B}(0; r)$. On $\mathring{B}(0; r) \in \mathcal{B}_{U(x) - x}(0)$, step 5 guarantees:
$$
\begin{gather}
\bigl|R_n(x; h)\bigr| = \alpha(h)\,\|h\|_2^n \qquad \text{and} \qquad 0 \le \alpha(h) \le \eta(h). \tag{9}
\end{gather}
$$
Because $\lim_{\mathcal{B}_{U(x) - x}(0)} 0 = 0 = \lim_{\mathcal{B}_{U(x) - x}(0)} \eta(h)$, Theorem 3 (Squeeze Theorem) of [[Proof of Passage to Limit and Inequalities|passage to limit and inequalities]] applied to step 9 gives $\lim_{\mathcal{B}_{U(x) - x}(0)} \alpha(h) = 0$. By the definition of [[Chapter 1 - The Linear Structure on R^m|Landau Asymptotic Comparison (o and O) for Vector-Valued Mappings over a Filter Base]], $R_n(x; h) = o\bigl(\|h\|_2^n\bigr)$ over $\mathcal{B}_{U(x) - x}(0)$, which rewrites step 1 as:
$$
\begin{gather}
f(x + h) - f(x) = \sum_{k=1}^n \frac{1}{k!}(h^1 \partial_1 + \cdots + h^m \partial_m)^k f(x) + o\bigl(\|h\|_2^n\bigr) \qquad \text{as } h \to 0,\; x + h \in U(x). \tag{10}
\end{gather}
$$

Finally, applying Part 2 of the [[Proof of the Multinomial Expansion and Multi-Index Differential Formula|multinomial expansion and multi-index differential formula]] to each $k \in \{1, \dots, n\}$ at $x \in U(x)$ (valid since $f \in C^n\bigl(U(x), \mathbb{R}\bigr) \subseteq C^k\bigl(U(x), \mathbb{R}\bigr)$) and partitioning $\{\alpha \in \mathbb{N}_0^m \mid 1 \le |\alpha| \le n\}$ by $k = |\alpha|$ converts the polynomial in step 10 into multi-index form:
$$
\begin{gather}
\sum_{k=1}^n \frac{1}{k!}(h^1 \partial_1 + \cdots + h^m \partial_m)^k f(x) = \sum_{k=1}^n \sum_{|\alpha| = k} \frac{1}{\alpha!}\,D^\alpha f(x)\,h^\alpha = \sum_{1 \le |\alpha| \le n} \frac{1}{\alpha!}\,D^\alpha f(x)\,h^\alpha. \tag{11}
\end{gather}
$$
Substituting step 11 into step 10 yields the multi-index Peano Taylor expansion.
$$\textbf{Q.E.D.}$$
