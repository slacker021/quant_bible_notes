---
dg-publish: true
---
Let $m, n \in \mathbb{N}$, let $U(x) \subseteq \mathbb{R}^m$ be an open neighborhood of $x = (x^1, \dots, x^m) \in \mathbb{R}^m$, let $f \in C^n\bigl(U(x), \mathbb{R}\bigr)$, and let $h = (h^1, \dots, h^m) \in \mathbb{R}^m$ satisfy $[x, x + h] := \{x + t h \mid t \in [0, 1]\} \subseteq U(x)$.

Define the affine-line restriction $\varphi(t) := f(x + t h)$ for $t \in [0, 1]$. Because $U(x)$ is open, $f \in C^n\bigl(U(x), \mathbb{R}\bigr)$, and $[x, x + h] \subseteq U(x)$, [[Proof of Higher-Order Derivatives of Affine-Line Restrictions|the higher-order derivatives of affine-line restrictions]] guarantees the existence of $\delta > 0$ such that $x + t h \in U(x)$ for all $t \in (-\delta, 1 + \delta)$, $\varphi \in C^n\bigl((-\delta, 1 + \delta), \mathbb{R}\bigr)$ (and hence $\varphi \in C^n[0, 1]$ by restriction), and for every $k \in \{1, \dots, n\}$ and every $t \in [0, 1]$:
$$
\begin{gather}
\varphi^{(k)}(t) = (h^1 \partial_1 + \cdots + h^m \partial_m)^k f(x + t h). \tag{1}
\end{gather}
$$
Set $N := n - 1 \in \mathbb{N}_0 = \{0, 1, 2, \dots\}$, so that $N + 1 = n$ and $\varphi \in C^{N+1}[0, 1]$ on the non-degenerate compact interval $[0, 1]$. Applying [[Proof of Taylor's Formula with Integral Remainder|Taylor's formula with integral remainder]] to $\varphi \in C^{N+1}[0, 1]$ with expansion basepoint $t_0 = 0 \in [0, 1]$ and evaluation point $t = 1 \in [0, 1]$ produces:
$$
\begin{gather}
\varphi(1) = \sum_{k=0}^{n-1} \frac{\varphi^{(k)}(0)}{k!}\,(1 - 0)^k + \frac{1}{(n - 1)!} \int_0^1 \varphi^{(n)}(t)\,(1 - t)^{n-1}\,dt. \tag{2}
\end{gather}
$$
Separating the $k = 0$ summand $\varphi^{(0)}(0) = \varphi(0) = f(x)$ in step 2 (taking the sum over $k \in \{1, \dots, n - 1\}$ to be $0$ when $n = 1$) and substituting $\varphi(1) = f(x + h)$ together with step 1 (evaluated at $t = 0$ for $1 \le k \le n - 1$ and at $t \in [0, 1]$ for $k = n$) yields:
$$
\begin{gather}
f(x + h) - f(x) = \sum_{k=1}^{n-1} \frac{1}{k!}(h^1 \partial_1 + \cdots + h^m \partial_m)^k f(x) + r_{n-1}(x; h), \tag{3}
\end{gather}
$$
where the integral remainder $r_{n-1}(x; h)$ of degree $n - 1$ is given by:
$$
\begin{gather}
r_{n-1}(x; h) = \int_0^1 \frac{(1 - t)^{n-1}}{(n - 1)!}\,(h^1 \partial_1 + \cdots + h^m \partial_m)^n f(x + t h)\,dt. \tag{4}
\end{gather}
$$

To obtain the multi-index forms in the expansion and remainder, invoke Part 2 of [[Proof of the Multinomial Expansion and Multi-Index Differential Formula|the multinomial expansion and multi-index differential formula]] (using [[Chapter 4 - The Basic Facts of Multivariate Differentiation|Multi-Index Notation and Multi-Index Differential Operators]]):
- For the Taylor polynomial in step 3: when $n = 1$, both $\sum_{k=1}^0$ and $\sum_{1 \le |\alpha| \le 0}$ are empty sums equal to $0$. When $n \ge 2$, for every $k \in \{1, \dots, n - 1\}$, $f \in C^n\bigl(U(x), \mathbb{R}\bigr) \subseteq C^k\bigl(U(x), \mathbb{R}\bigr)$ and $x \in U(x)$, so Part 2 of [[Proof of the Multinomial Expansion and Multi-Index Differential Formula|the multinomial expansion and multi-index differential formula]] yields $\frac{1}{k!}(h^1 \partial_1 + \cdots + h^m \partial_m)^k f(x) = \sum_{|\alpha|=k} \frac{1}{\alpha!}\,D^\alpha f(x)\,h^\alpha$. Summing over $k = 1, \dots, n - 1$ and partitioning $\{\alpha \in \mathbb{N}_0^m \mid 1 \le |\alpha| \le n - 1\}$ by $k = |\alpha|$ gives:
  $$
  \begin{gather}
  \sum_{k=1}^{n-1} \frac{1}{k!}(h^1 \partial_1 + \cdots + h^m \partial_m)^k f(x) = \sum_{1 \le |\alpha| \le n - 1} \frac{1}{\alpha!}\,D^\alpha f(x)\,h^\alpha. \tag{5}
  \end{gather}
  $$
- For the integral remainder in step 4: at every $t \in [0, 1]$, one has $x + t h \in [x, x + h] \subseteq U(x)$ and $f \in C^n\bigl(U(x), \mathbb{R}\bigr)$, so Part 2 of [[Proof of the Multinomial Expansion and Multi-Index Differential Formula|the multinomial expansion and multi-index differential formula]] produces $(h^1 \partial_1 + \cdots + h^m \partial_m)^n f(x + t h) = \sum_{|\alpha| = n} \frac{n!}{\alpha!}\,D^\alpha f(x + t h)\,h^\alpha$. Because $t \mapsto x + t h$ is [[Proof of the Coordinatewise Characterization of Continuity in R^n|continuous]] on $[0, 1]$ and each $D^\alpha f$ ($|\alpha| = n$) is continuous on $U(x)$, Parts 3 and 5 of [[Proof of the Local Properties of Continuous Mappings in R^m|the local properties of continuous mappings]] ensure that $t \mapsto (1 - t)^{n-1} \sum_{|\alpha|=n} \frac{1}{\alpha!}\,D^\alpha f(x + t h)\,h^\alpha$ is continuous on $[0, 1]$ and hence [[Proof of the Integrability of Continuous Functions on Compact Intervals|Riemann integrable]]. Using $\frac{n!}{(n - 1)!} = n$ and factoring out the constant $n$ via [[Proof of the Linearity of the Riemann Integral|linearity of the Riemann integral]] transforms step 4 into:
  $$
  \begin{gather}
  r_{n-1}(x; h) = \int_0^1 \frac{(1 - t)^{n-1}}{(n - 1)!} \sum_{|\alpha| = n} \frac{n!}{\alpha!}\,D^\alpha f(x + t h)\,h^\alpha\,dt = n \int_0^1 (1 - t)^{n-1} \sum_{|\alpha| = n} \frac{1}{\alpha!}\,D^\alpha f(x + t h)\,h^\alpha\,dt. \tag{6}
  \end{gather}
  $$

Combining step 3, step 4, step 5, and step 6 establishes both forms of the expansion and integral remainder.
$$\textbf{Q.E.D.}$$
