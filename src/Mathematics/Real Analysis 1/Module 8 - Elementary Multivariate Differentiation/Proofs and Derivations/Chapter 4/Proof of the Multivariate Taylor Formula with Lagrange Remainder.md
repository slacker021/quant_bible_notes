---
dg-publish: true
---
Let $m, n \in \mathbb{N}$, let $U(x) \subseteq \mathbb{R}^m$ be an open neighborhood of $x = (x^1, \dots, x^m) \in \mathbb{R}^m$, let $f \in C^n\bigl(U(x), \mathbb{R}\bigr)$, and let $h = (h^1, \dots, h^m) \in \mathbb{R}^m$ satisfy $[x, x + h] := \{x + t h \mid t \in [0, 1]\} \subseteq U(x)$.

If $h = 0$, then $x + h = x$ and $f(x + h) - f(x) = 0$. Furthermore, every directional operator term $(h^1 \partial_1 + \cdots + h^m \partial_m)^k f$ ($k \in \{1, \dots, n\}$) vanishes identically because $h^1 = \cdots = h^m = 0$, and every multi-index monomial $0^\alpha$ with $|\alpha| \ge 1$ equals $0$ because at least one component $\alpha_i \ge 1$. Hence $r_{n-1}(x; 0) = 0$ and the identity reduces to $0 = 0$ for every $\theta \in (0, 1)$.

Assume henceforth that $h \neq 0$. Define the affine-line restriction $\varphi(t) := f(x + t h)$. By the [[Proof of Higher-Order Derivatives of Affine-Line Restrictions|higher-order derivatives of affine-line restrictions]], there exists $\delta > 0$ such that $x + t h \in U(x)$ for all $t \in (-\delta, 1 + \delta)$, $\varphi \in C^n\bigl((-\delta, 1 + \delta), \mathbb{R}\bigr)$, and for every $k \in \{1, \dots, n\}$ and every $t \in [0, 1]$:
$$
\begin{gather}
\varphi^{(k)}(t) = (h^1 \partial_1 + \cdots + h^m \partial_m)^k f(x + t h). \tag{1}
\end{gather}
$$

Set $N := n - 1 \in \mathbb{N}_0 = \{0, 1, 2, \dots\}$. By the [[Proof of the Multivariate Taylor Formula with Integral Remainder|multivariate Taylor formula with integral remainder]], the increment $f(x + h) - f(x)$ satisfies:
$$
\begin{gather}
f(x + h) - f(x) = \sum_{k=1}^{n-1} \frac{1}{k!}(h^1 \partial_1 + \cdots + h^m \partial_m)^k f(x) + r_{n-1}(x; h), \tag{2}
\end{gather}
$$
where the sum over $k \in \{1, \dots, n - 1\}$ is zero when $n = 1$, and substituting $\varphi(1) = f(x + h)$, $\varphi(0) = f(x)$, and step 1 (at $t = 0$) identifies $r_{n-1}(x; h)$ with the one-dimensional degree-$N$ Taylor remainder $r_N(0; 1)$ of $\varphi$ at basepoint $t_0 = 0$ and evaluation point $t = 1$:
$$
\begin{gather}
r_{n-1}(x; h) = \varphi(1) - \sum_{k=0}^{n-1} \frac{\varphi^{(k)}(0)}{k!}\,(1 - 0)^k = r_N(0; 1). \tag{3}
\end{gather}
$$

Because $\varphi \in C^n\bigl((-\delta, 1 + \delta), \mathbb{R}\bigr)$ and $N + 1 = n$, $\varphi$ possesses continuous derivatives up to order $N$ (in fact, up to order $n$) on the closed interval $[0, 1]$ with distinct endpoints $0$ and $1$, and its $(N+1)$-th derivative $\varphi^{(N+1)} = \varphi^{(n)}$ exists at every point of the open interior $(0, 1)$. Applying [[Proof of Lagrange's Form of the Taylor Remainder|Lagrange's form of the Taylor remainder]] to $\varphi$ of order $N = n - 1$ on $[0, 1]$ guarantees the existence of a scalar $\theta \in (0, 1)$ strictly between $0$ and $1$ such that:
$$
\begin{gather}
r_{n-1}(x; h) = r_N(0; 1) = \frac{\varphi^{(n)}\bigl(0 + \theta(1 - 0)\bigr)}{n!}\,(1 - 0)^n = \frac{\varphi^{(n)}(\theta)}{n!}. \tag{4}
\end{gather}
$$
Substituting step 1 evaluated at $t = \theta \in (0, 1)$ into step 4 yields the directional operator form of the Lagrange remainder:
$$
\begin{gather}
r_{n-1}(x; h) = \frac{1}{n!}(h^1 \partial_1 + \cdots + h^m \partial_m)^n f(x + \theta h). \tag{5}
\end{gather}
$$

Finally, because $x + \theta h \in [x, x + h] \subseteq U(x)$ and $f \in C^n\bigl(U(x), \mathbb{R}\bigr)$, applying Part 2 of the [[Proof of the Multinomial Expansion and Multi-Index Differential Formula|multinomial expansion and multi-index differential formula]] at $x$ for each $k \in \{1, \dots, n - 1\}$ (when $n \ge 2$, and with empty sums equal to $0$ when $n = 1$) converts the polynomial sum in step 2 into $\sum_{1 \le |\alpha| \le n-1} \frac{1}{\alpha!}\,D^\alpha f(x)\,h^\alpha$, and applying the same identity at $x + \theta h \in U(x)$ for order $n$ transforms step 5 into:
$$
\begin{gather}
r_{n-1}(x; h) = \frac{1}{n!} \sum_{|\alpha| = n} \frac{n!}{\alpha!}\,D^\alpha f(x + \theta h)\,h^\alpha = \sum_{|\alpha| = n} \frac{1}{\alpha!}\,D^\alpha f(x + \theta h)\,h^\alpha. \tag{6}
\end{gather}
$$
$$\textbf{Q.E.D.}$$
