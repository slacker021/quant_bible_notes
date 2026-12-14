---
dg-publish: true
---
Let $m \in \mathbb{N}$ and equip $\mathbb{R}^m$ with its [[Chapter 1 - The Linear Structure on R^m|standard Euclidean norm $\|\cdot\|_2$ and metric $d(x, y) = \|x - y\|_2$]].

---
# Proposition 1
Let $f : \mathbb{R}^m \to \mathbb{R}$ be differentiable everywhere on $\mathbb{R}^m$ and coercive ($\lim_{x \to \infty} f(x) = +\infty$, meaning $\lim_{\|x\|_2 \to +\infty} f(x) = +\infty$). Because $\mathbb{R}^m$ is open, every $x \in \mathbb{R}^m$ satisfies $x \in \operatorname{int}(\mathbb{R}^m)$ and is a limit point of $\mathbb{R}^m$; since [[Proof that Differentiability Implies Continuity of a Multivariate Mapping|differentiability implies continuity]], $f$ is continuous on $\mathbb{R}^m$.

Set $c := f(0) \in \mathbb{R}$ and define the sublevel set:
$$
\begin{gather}
K := \{x \in \mathbb{R}^m \mid f(x) \le c\}. \tag{1}
\end{gather}
$$
Because $f(0) = c \le c$, the origin satisfies $0 \in K$, so $K$ is non-empty. Since $f$ is continuous on $\mathbb{R}^m$ and satisfies $\lim_{x \to \infty} f(x) = +\infty$, the [[Proof of the Sublevel, Level, and Coercive Compactness Properties of Continuous Functions|coercive compactness property of continuous functions]] guarantees that $K$ in step 1 is compact in $\mathbb{R}^m$. Since $K$ is compact and $f|_K$ is continuous, [[Proof of the Global Properties of Continuous Mappings on Compact Sets|the extreme value property on compact sets]] ensures that $f|_K$ attains its global minimum on $K$ at some point $x_* \in K$:
$$
\begin{gather}
f(x_*) \le f(x) \qquad \text{for all } x \in K. \tag{2}
\end{gather}
$$
In particular, evaluating step 2 at $x = 0 \in K$ gives $f(x_*) \le f(0) = c$. Meanwhile, for every $x \in \mathbb{R}^m \setminus K$, step 1 gives:
$$
\begin{gather}
f(x) > c \ge f(x_*). \tag{3}
\end{gather}
$$
Combining step 2 and step 3 shows that $f(x_*) \le f(x)$ for all $x \in \mathbb{R}^m$, so $f$ attains a global minimum at $x_*$ on $\mathbb{R}^m$.

Now let $y \in \mathbb{R}^m$ be any global minimum of $f$ on $\mathbb{R}^m$. Then $y$ is a local minimum of $f$ on $\mathbb{R}^m$, and because $\mathbb{R}^m$ is open, $y \in \operatorname{int}(\mathbb{R}^m)$. Since $f$ is differentiable at $y$, [[Proof of the Multivariate First-Order Necessary Condition for Interior Extrema|the multivariate first-order necessary condition for interior extrema]] yields $\partial_1 f(y) = \cdots = \partial_m f(y) = 0$ (equivalently, $df(y) = 0$ and $\nabla f(y) = 0$), so $y$ is a [[Chapter 4 - The Basic Facts of Multivariate Differentiation|critical point]] of $f$.

Suppose in addition that $f$ has a unique critical point $x_0 \in \mathbb{R}^m$. Because every global minimum of $f$ is a critical point, the global minimizer $x_*$ obtained above must satisfy $x_* = x_0$, and no point $y \in \mathbb{R}^m \setminus \{x_0\}$ can satisfy $f(y) \le f(x_0)$ (for otherwise $f(y) = f(x_0) = \min_{\mathbb{R}^m} f$ would make $y$ a second global minimum and hence a second critical point). Thus $f(x) > f(x_0)$ for all $x \in \mathbb{R}^m \setminus \{x_0\}$, proving that $x_0$ is the unique global minimum of $f$ on $\mathbb{R}^m$.

---
# Proposition 2
Let $f : \mathbb{R}^m \to \mathbb{R}$ be differentiable everywhere on $\mathbb{R}^m$ with $\lim_{x \to \infty} f(x) = -\infty$, and assume that $f$ has a unique critical point $x_0 \in \mathbb{R}^m$. Define $g : \mathbb{R}^m \to \mathbb{R}$ by $g(x) := -f(x)$. By [[Proof of Linearity of Differentiation for Multivariate Mappings|linearity of differentiation]] (with $\lambda_1 = -1$), $g$ is differentiable on $\mathbb{R}^m$ with $dg(x) = -df(x)$ for every $x \in \mathbb{R}^m$, so $dg(x) = 0$ if and only if $df(x) = 0$; hence $x_0$ is the unique critical point of $g$.

Moreover, $\lim_{x \to \infty} f(x) = -\infty$ means that for every $M \in \mathbb{R}$ there exists $r > 0$ such that $\|x\|_2 > r$ implies $f(x) < -M$, equivalently $g(x) = -f(x) > M$. Therefore $\lim_{x \to \infty} g(x) = +\infty$, so $g$ is coercive on $\mathbb{R}^m$. Applying Part 1 to $g$ proves that $x_0$ is the unique global minimum of $g$ on $\mathbb{R}^m$, meaning $g(x) > g(x_0)$ and hence $f(x) < f(x_0)$ for all $x \in \mathbb{R}^m \setminus \{x_0\}$. Thus $x_0$ is the unique global maximum of $f$ on $\mathbb{R}^m$.

---
# Proposition 3
Let $G \subseteq \mathbb{R}^m$ be an open set, let $f : G \to \mathbb{R}$ be differentiable everywhere on $G$, and suppose there exist a point $a \in G$ and a compact subset $K \subseteq G$ satisfying the stated exterior inequality.

- **Minimum case ($f(x) > f(a)$ for all $x \in G \setminus K$):** If $a$ belonged to $G \setminus K$, the hypothesis would yield the contradiction $f(a) > f(a)$; therefore $a \in K$, ensuring that $K$ is non-empty. Because $G$ is open, every point of $G$ lies in $\operatorname{int}(G)$ and is a limit point of $G$, so [[Proof that Differentiability Implies Continuity of a Multivariate Mapping|differentiability implies continuity]] on $G$, and its restriction $f|_K$ is continuous on the non-empty compact set $K$. By [[Proof of the Global Properties of Continuous Mappings on Compact Sets|the extreme value property on compact sets]], $f|_K$ attains its minimum on $K$ at some point $x_* \in K$:
  $$
  \begin{gather}
  f(x_*) \le f(x) \qquad \text{for all } x \in K. \tag{4}
  \end{gather}
  $$
  Since $a \in K$, step 4 gives $f(x_*) \le f(a)$. For every $x \in G \setminus K$, the exterior hypothesis gives:
  $$
  \begin{gather}
  f(x) > f(a) \ge f(x_*). \tag{5}
  \end{gather}
  $$
  Combining step 4 and step 5 establishes $f(x_*) \le f(x)$ for all $x \in G$, so $x_*$ is a global minimum of $f$ on $G$. Because $G$ is open, every global minimum $y \in G$ satisfies $y \in \operatorname{int}(G)$ and is therefore a critical point of $f$ by [[Proof of the Multivariate First-Order Necessary Condition for Interior Extrema|the multivariate first-order necessary condition for interior extrema]]. If $f$ has a unique critical point $x_0 \in G$, then $x_* = x_0$ and no other point $y \in G \setminus \{x_0\}$ can attain $f(y) \le f(x_0)$, making $x_0$ the unique global minimum of $f$ on $G$.

- **Maximum case ($f(x) < f(a)$ for all $x \in G \setminus K$):** Set $g := -f : G \to \mathbb{R}$. By [[Proof of Linearity of Differentiation for Multivariate Mappings|linearity of differentiation]], $g$ is differentiable on $G$ with $dg(x) = -df(x)$ (so $g$ and $f$ share the exact same critical points in $G$), and $g(x) > g(a)$ for all $x \in G \setminus K$. Applying the minimum case established above to $g$ proves that $g$ attains a global minimum on $G$—equivalently, $f$ attains a global maximum on $G$—and that if $f$ has a unique critical point $x_0 \in G$, then $x_0$ is the unique global maximum of $f$ on $G$.
$$\textbf{Q.E.D.}$$