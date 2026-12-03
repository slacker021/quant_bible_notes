---
dg-publish: true
---
Let $m \in \mathbb{N}$, let $G \subseteq \mathbb{R}^m$ be a non-empty convex open subset (so $(1 - t)u + t v \in G$ for all $u, v \in G$ and $t \in [0, 1]$), and let $f : G \to \mathbb{R}$ be a real-valued function. Note first that $G$ is a domain in $\mathbb{R}^m$ (`Definition: Path-Connected Set and Domain in R^m` in [[Chapter 2 - Limits and Continuity of Functions of Several Variables]]): for any $u, v \in G$, the straight-line mapping $\Gamma(t) := (1 - t)u + t v$ ($t \in [0, 1]$) is continuous in each coordinate ([[Proof of the Coordinatewise Characterization of Continuity in R^n]], [[Proof of the Local Properties of Continuous Mappings in R^m]]) and takes values in $G$ by convexity.

---
# Part 1: Global Positive Homogeneity on Convex Sets
Assume that $f$ is locally positively homogeneous of degree $p \in \mathbb{R}$ on $G$. Fix an arbitrary point $x \in G$ and an arbitrary positive scalar $\lambda > 0$ satisfying $\lambda x \in G$. Three exhaustive cases determine $f(\lambda x)$:

- **Case 1 ($\lambda = 1$):** Directly, $\lambda x = x$ and $1^p = 1$, whence $f(1 \cdot x) = f(x) = 1^p f(x)$.
- **Case 2 ($x = 0$):** Because $0 = x \in G$, local positive homogeneity at $0$ yields an open neighborhood $U(0) \subseteq G$ of $0$ on which $f|_{U(0)}$ is positively homogeneous of degree $p$. Both $0$ and $2 \cdot 0 = 0$ belong to $U(0)$ with $2 > 0$, forcing $f(0) = f(2 \cdot 0) = 2^p f(0)$, or $(2^p - 1)f(0) = 0$. If $p \neq 0$, then $2^p \neq 1$, which forces $f(0) = 0$ and gives $f(\lambda \cdot 0) = 0 = \lambda^p f(0)$; if $p = 0$, then $\lambda^0 = 1$, giving $f(\lambda \cdot 0) = f(0) = \lambda^0 f(0)$.
- **Case 3 ($x \neq 0$ and $\lambda \neq 1$):** Set $a := \min(1, \lambda) > 0$ and $b := \max(1, \lambda) > a$, and consider the closed bounded interval $I := [a, b] \subset (0, \infty)$. For every $t \in [a, b]$, setting $s := \frac{t - 1}{\lambda - 1}$ gives $s \in [0, 1]$ (since $t$ lies between $1$ and $\lambda$) and $t = (1 - s) \cdot 1 + s \cdot \lambda$. Because $x \in G$ and $\lambda x \in G$, convexity of $G$ ensures:
  $$
  \begin{gather}
  t x = (1 - s)x + s(\lambda x) \in G \qquad \text{for all } t \in [a, b]. \tag{1}
  \end{gather}
  $$
  Define $\varphi : [a, b] \to \mathbb{R}$ by $\varphi(t) := t^{-p} f(t x)$ (well-defined because $t \ge a > 0$ and $t x \in G$ by step 1).

  First establish that $\varphi$ is locally constant on $[a, b]$. Fix an arbitrary $t_0 \in [a, b]$. Because $t_0 x \in G$, local positive homogeneity provides an open neighborhood $U(t_0 x) \subseteq G$ of $t_0 x$ on which $f|_{U(t_0 x)}$ is positively homogeneous of degree $p$. By `Definition: Open and Closed Subsets of R^m` ([[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets]]), there exists $r_0 > 0$ with $B(t_0 x; r_0) \subseteq U(t_0 x)$. Because $x \neq 0$, $\|x\|_2 > 0$, so $\delta_0 := r_0 / \|x\|_2 > 0$ is well-defined. For every $t \in [a, b]$ satisfying $|t - t_0| < \delta_0$, one has:
  $$
  \begin{gather}
  d(t x, t_0 x) = \|(t - t_0)x\|_2 = |t - t_0|\,\|x\|_2 < \delta_0 \|x\|_2 = r_0, \tag{2}
  \end{gather}
  $$
  whence $t x \in B(t_0 x; r_0) \subseteq U(t_0 x)$. Since $t / t_0 > 0$, local positive homogeneity on $U(t_0 x)$ applied to $t_0 x \in U(t_0 x)$ and $(t / t_0)(t_0 x) = t x \in U(t_0 x)$ gives:
  $$
  \begin{gather}
  f(t x) = \left(\frac{t}{t_0}\right)^p f(t_0 x) \implies t^{-p} f(t x) = t_0^{-p} f(t_0 x) \implies \varphi(t) = \varphi(t_0) \qquad \text{for all } t \in [a, b] \cap (t_0 - \delta_0, t_0 + \delta_0). \tag{3}
  \end{gather}
  $$

  Next deduce via completeness of $\mathbb{R}$ ([[Chapter 3 - Basic Lemmas Connected with the Completeness of the Real Numbers]], [[Chapter 1 - Basic Properties of Real Numbers]]) that $\varphi$ is globally constant on $[a, b]$. Define:
  $$
  \begin{gather}
  S := \bigl\{s \in [a, b] \;\big|\; \varphi(t) = \varphi(a) \text{ for all } t \in [a, s]\bigr\}. \tag{4}
  \end{gather}
  $$
  Because $a \in S$ (the interval $[a, a] = \{a\}$ satisfies $\varphi(a) = \varphi(a)$) and $S$ is bounded above by $b$, [[Proof of Least Upper Bound Principle]] guarantees that $s_* := \sup S \in [a, b]$ exists. Applying step 3 at $t_0 := s_* \in [a, b]$ yields $\delta_* > 0$ such that $\varphi(t) = \varphi(s_*)$ for all $t \in [a, b] \cap (s_* - \delta_*, s_* + \delta_*)$. Because $s_* - \delta_* < s_* = \sup S$, there exists $s_1 \in S$ with $s_* - \delta_* < s_1 \le s_*$. Then $s_1 \in [a, b] \cap (s_* - \delta_*, s_* + \delta_*)$, forcing $\varphi(s_*) = \varphi(s_1) = \varphi(a)$, and for every $t \in [a, s_*]$, either $t \le s_1$ (giving $\varphi(t) = \varphi(a)$ by step 4 for $s_1$) or $s_1 < t \le s_*$ (giving $\varphi(t) = \varphi(s_*) = \varphi(a)$); hence $s_* \in S$. If $s_* < b$, setting $s_2 := \min(b, s_* + \delta_*/2) \in (s_*, b]$ satisfies $\varphi(t) = \varphi(s_*) = \varphi(a)$ for all $t \in [s_*, s_2] \subseteq [a, b] \cap (s_* - \delta_*, s_* + \delta_*)$ and therefore for all $t \in [a, s_2]$, yielding $s_2 \in S$ with $s_2 > s_*$ and contradicting $s_* = \sup S$. Consequently $s_* = b \in S$. Because $\{1, \lambda\} = \{a, b\} \subseteq [a, b]$, step 4 gives $\varphi(\lambda) = \varphi(1)$, i.e.:
  $$
  \begin{gather}
  \lambda^{-p} f(\lambda x) = 1^{-p} f(x) = f(x) \implies f(\lambda x) = \lambda^p f(x). \tag{5}
  \end{gather}
  $$

In all three cases, $f(\lambda x) = \lambda^p f(x)$, proving that $f$ is globally positively homogeneous of degree $p$ on $G$.

---
# Part 2: Global Integer and Absolute Homogeneity
Assume now that $f$ is locally homogeneous of integer degree $k \in \mathbb{Z}$ (respectively, locally absolutely homogeneous of degree $p \in \mathbb{R}$) on $G$. Whenever $f|_{U(x_0)}$ is homogeneous of degree $k \in \mathbb{Z}$ (resp. absolutely homogeneous of degree $p \in \mathbb{R}$) on an open neighborhood $U(x_0) \subseteq G$, restricting to positive scalars $\lambda > 0$ gives $|\lambda|^p = \lambda^p$ (and $\lambda^k$ in the integer case), so $f$ is locally positively homogeneous of degree $k$ (resp. $p$) on $G$. By Part 1, $f$ is globally positively homogeneous of degree $k$ (resp. $p$) on $G$:
$$
\begin{gather}
f(\mu y) = \mu^k f(y) \quad \bigl(\text{resp. } f(\mu y) = \mu^p f(y)\bigr) \qquad \text{for all } y \in G \text{ and } \mu > 0 \text{ with } \mu y \in G. \tag{6}
\end{gather}
$$

Now let $x \in G$ and $\lambda \in \mathbb{R}$ satisfy $\lambda x \in G$, where either $\lambda \neq 0$, or $\lambda = 0$ when $k \in \mathbb{N}$ (resp. $p > 0$). Examine the three sign cases for $\lambda$:

- **Case A ($\lambda > 0$):** Step 6 applied with $y = x$ and $\mu = \lambda$ directly yields $f(\lambda x) = \lambda^k f(x)$ (resp. $|\lambda|^p f(x)$).
- **Case B ($\lambda < 0$):** Because $\lambda < 0$, the coefficient $s := \frac{1}{1 - \lambda}$ lies strictly in $(0, 1)$, with $1 - s = \frac{-\lambda}{1 - \lambda} \in (0, 1)$. Since $x \in G$ and $\lambda x \in G$, convexity of $G$ forces:
  $$
  \begin{gather}
  0 = \frac{-\lambda}{1 - \lambda} x + \frac{1}{1 - \lambda}(\lambda x) = (1 - s)x + s(\lambda x) \in G. \tag{7}
  \end{gather}
  $$
  By local homogeneity (resp. local absolute homogeneity) at $0 \in G$ (step 7), there exist an open neighborhood $U(0) \subseteq G$ and a radius $r > 0$ such that $B(0; r) \subseteq U(0)$ and $f|_{B(0; r)}$ is homogeneous of degree $k$ (resp. absolutely homogeneous of degree $p$). Define:
  $$
  \begin{gather}
  \mu := \frac{r}{2\bigl(\|x\|_2 + \|\lambda x\|_2 + 1\bigr)} > 0. \tag{8}
  \end{gather}
  $$
  By step 8, $\|\mu x\|_2 < r/2 < r$ and $\|\mu \lambda x\|_2 < r/2 < r$, so both $\mu x \in B(0; r) \subseteq G$ and $\lambda(\mu x) = \mu \lambda x \in B(0; r) \subseteq G$. Applying step 6 at $(y, \mu) = (x, \mu)$ and at $(y, \mu) = (\lambda x, \mu)$ yields:
  $$
  \begin{gather}
  f(\mu x) = \mu^k f(x), \qquad f(\mu \lambda x) = \mu^k f(\lambda x) \qquad \bigl(\text{resp. } f(\mu x) = \mu^p f(x), \quad f(\mu \lambda x) = \mu^p f(\lambda x)\bigr). \tag{9}
  \end{gather}
  $$
  On the other hand, because $\mu x \in B(0; r)$, $\lambda(\mu x) \in B(0; r)$, and $\lambda \neq 0$, local homogeneity on $B(0; r) \subseteq U(0)$ yields:
  $$
  \begin{gather}
  f(\mu \lambda x) = f\bigl(\lambda(\mu x)\bigr) = \lambda^k f(\mu x) \qquad \bigl(\text{resp. } |\lambda|^p f(\mu x)\bigr). \tag{10}
  \end{gather}
  $$
  Combining step 9 and step 10 gives $\mu^k f(\lambda x) = \lambda^k \mu^k f(x)$ (resp. $\mu^p f(\lambda x) = |\lambda|^p \mu^p f(x)$). Since $\mu > 0$, dividing by $\mu^k > 0$ (resp. $\mu^p > 0$) establishes $f(\lambda x) = \lambda^k f(x)$ (resp. $|\lambda|^p f(x)$).
- **Case C ($\lambda = 0$, with $k \in \mathbb{N}$ or $p > 0$):** Here $0 = 0 \cdot x \in G$. Selecting $U(0) \subseteq G$ as in Case B and applying local homogeneity at $0 \in U(0)$ with $2 \cdot 0 = 0 \in U(0)$ yields $f(0) = 2^k f(0)$ (resp. $2^p f(0)$). Because $k \ge 1$ (resp. $p > 0$), $2^k \neq 1$ (resp. $2^p \neq 1$), forcing $f(0) = 0$. Therefore $f(0 \cdot x) = f(0) = 0 = 0^k f(x)$ (resp. $|0|^p f(x)$).

Thus $f$ is globally homogeneous of degree $k$ (resp. globally absolutely homogeneous of degree $p$) on $G$.

$$\textbf{Q.E.D.}$$