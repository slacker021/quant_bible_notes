---
dg-publish: true
---
Let $V := C([-1, 1], \mathbb{R})$ denote the real vector space of continuous real-valued functions on $[-1, 1]$ under [[Proof of Vector Space Structure of Function Spaces|pointwise addition and scalar multiplication]], where [[Proof of Preservation of Continuity under Algebraic Field Operations|algebraic combinations of continuous functions remain continuous]], equipped with the $L^2$-type inner product
$$
\begin{gather}
\langle f, g \rangle := \int_{-1}^1 f(x)g(x)\,dx \qquad \big(f, g \in C([-1, 1], \mathbb{R})\big), \tag{1}
\end{gather}
$$
and let $U := \{f \in V : f(0) = 0\}$. For any $f, g \in V$, the pointwise product $fg$ [[Proof of Preservation of Continuity under Algebraic Field Operations|belongs to]] $C([-1, 1], \mathbb{R})$ and is therefore [[Proof of the Integrability of Continuous Functions on Compact Intervals|Riemann integrable]] on $[-1, 1]$; additivity, homogeneity, and symmetry follow from [[Proof of the Linearity of the Riemann Integral|linearity of the Riemann integral]] and commutativity of real multiplication, while positivity and definiteness follow from [[Proof of Monotonicity and the Absolute Value Integral Inequality|monotonicity of the Riemann integral]] applied to $f^2 \in C([-1, 1], \mathbb{R})$, so $(V, \langle \cdot, \cdot \rangle)$ is a well-defined [[Chapter 1 - Inner Products and Norms|real inner product space]] (shown to be infinite-dimensional below, together with $U$). Taking $f_0(x) := x$ in $U$ ($f_0(0) = 0$) and $h_0(x) := 1$ in $V \setminus U$ ($h_0(0) = 1 \neq 0$)—alongside the additive identity $0_V$ (the constant zero function) satisfying $0_V(0) = 0$—supplies an explicit **Non-Vacuity Witness** showing that $\{0_V\} \subsetneq U \subsetneq V$.

---
### Verification That $U$ Is a Proper Subspace of $V$
The three conditions of the [[Proof of the Subspace Criterion|subspace criterion]] are checked for $U \subseteq V$:
1. The additive identity $0_V \in V$ satisfies $0_V(0) = 0$, so $0_V \in U$.
2. For any $f, g \in U$, $(f + g)(0) = f(0) + g(0) = 0 + 0 = 0$, so $f + g \in U$.
3. For any $c \in \mathbb{R}$ and $f \in U$, $(cf)(0) = c f(0) = c \cdot 0 = 0$, so $cf \in U$.

Thus $U$ is a subspace of $V$. Because $h_0(x) := 1$ satisfies $h_0 \in V$ and $h_0(0) = 1 \neq 0$, $h_0 \notin U$, so $U$ is a proper subspace of $V$ ($U \neq V$). Moreover, for any $m \in \mathbb{N}$, the monomials $g_k(x) := x^k$ ($k = 1, \dots, m$) belong to $V$ (from the continuous identity map $x \mapsto x$ and [[Proof of Preservation of Continuity under Algebraic Field Operations|closure of continuity under products]]) and satisfy $g_k(0) = 0^k = 0$, placing $g_k \in U$. If scalars $a_1, \dots, a_m \in \mathbb{R}$ satisfy $\sum_{k=1}^m a_k x^k = 0$ for all $x \in [-1, 1]$, then dividing by $x > 0$ on $(0, 1]$ yields $p(x) := \sum_{k=1}^m a_k x^{k-1} = 0$ for all $x \in (0, 1]$; continuity of $p$ on $[0, 1]$ forces $p(0) = 0$ as well (otherwise [[Proof of Local Neighborhood Invariance of Sign|local neighborhood invariance of sign]] would produce some $x \in (0, 1]$ with $p(x) \neq 0$), so $p$ vanishes identically on $[0, 1]$, whence $a_1 = \cdots = a_m = 0$ by the [[Proof of Infinite-Dimensionality of Sequence and Continuous Function Spaces|linear independence of monomials]] on $[0, 1]$. Thus $g_1, \dots, g_m$ is linearly independent in $U$ (and in $V$) for every $m \in \mathbb{N}$, so the [[Proof of Sequential Characterization of Infinite-Dimensional Vector Spaces|sequential characterization of infinite-dimensional vector spaces]] establishes that both $U$ and $V$ are infinite-dimensional.

---
### Part (a): Proof That $U^\perp = \{0_V\}$
By [[Proof of Elementary Properties of Orthogonal Complements|elementary properties of orthogonal complements]], $U^\perp$ is a subspace of $V$ and therefore contains $0_V$, giving $\{0_V\} \subseteq U^\perp$.

To prove the reverse inclusion $U^\perp \subseteq \{0_V\}$, let $g \in U^\perp$, so that:
$$
\begin{gather}
\langle f, g \rangle = \int_{-1}^1 f(x)g(x)\,dx = 0 \qquad \text{for every } f \in U. \tag{2}
\end{gather}
$$

1. **Vanishing of $g$ on $[-1, 1] \setminus \{0\}$:** Fix an arbitrary point $x_0 \in [-1, 1] \setminus \{0\}$, and assume toward a contradiction that $g(x_0) \neq 0$.
   - Because $g$ is continuous at $x_0$ and $g(x_0) \neq 0$, [[Proof of Local Neighborhood Invariance of Sign|local neighborhood invariance of sign]] furnishes $\delta_0 > 0$ such that for every $x \in [-1, 1] \cap (x_0 - \delta_0, x_0 + \delta_0)$, $g(x)$ has the same strict sign as $g(x_0)$: if $g(x_0) > 0$ then $g(x) > 0$, and if $g(x_0) < 0$ then $g(x) < 0$.
   - Set $\delta := \min\{\delta_0, |x_0|\} > 0$ (strictly positive because $x_0 \neq 0$), and define the continuous tent function $f : [-1, 1] \to \mathbb{R}$ by:
$$
\begin{gather}
f(x) := \max\!\left(0,\, 1 - \frac{|x - x_0|}{\delta}\right) \qquad \big(x \in [-1, 1]\big). \tag{3}
\end{gather}
$$
     For all $a, b \in \mathbb{R}$, $|\max(0, a) - \max(0, b)| \le |a - b|$; combining this bound with the [[Proof of the Triangle Inequality|reverse triangle inequality]] $\big||x - x_0| - |y - x_0|\big| \le |x - y|$ yields $|f(x) - f(y)| \le \frac{1}{\delta}|x - y|$ for all $x, y \in [-1, 1]$, verifying that $f \in C([-1, 1], \mathbb{R}) = V$.
   - By step 3, $f(x) \ge 0$ for all $x \in [-1, 1]$, $f(x_0) = 1$, and $f(x) = 0$ whenever $|x - x_0| \ge \delta$. Because $|0 - x_0| = |x_0| \ge \delta$, one has $f(0) = 0$, placing $f \in U$.
   - Define $s := 1$ if $g(x_0) > 0$ and $s := -1$ if $g(x_0) < 0$, and set $h(x) := s\, f(x) g(x)$ for $x \in [-1, 1]$. By [[Proof of Preservation of Continuity under Algebraic Field Operations|preservation of continuity under algebraic operations]], $h \in C([-1, 1], \mathbb{R})$. If $x \in [-1, 1]$ satisfies $|x - x_0| \ge \delta$, then $f(x) = 0$ and hence $h(x) = 0$; if instead $|x - x_0| < \delta \le \delta_0$, then $f(x) > 0$ and $s\, g(x) > 0$, so $h(x) > 0$. Thus $h(x) \ge 0$ for all $x \in [-1, 1]$, and $h(x_0) = s\, g(x_0) = |g(x_0)| > 0$.
   - Applying [[Proof of Monotonicity and the Absolute Value Integral Inequality|strict positivity of the Riemann integral]] to $h \in C([-1, 1], \mathbb{R})$ at $x_0 \in [-1, 1]$ alongside [[Proof of the Linearity of the Riemann Integral|linearity of the Riemann integral]] yields:
$$
\begin{gather}
s \int_{-1}^1 f(x)g(x)\,dx = \int_{-1}^1 h(x)\,dx > 0. \tag{4}
\end{gather}
$$
     Step 4 forces $\langle f, g \rangle = \int_{-1}^1 f(x)g(x)\,dx \neq 0$, contradicting step 2 for $f \in U$. Therefore $g(x_0) = 0$ for every $x_0 \in [-1, 1] \setminus \{0\}$.
2. **Vanishing of $g$ at $0$:** Let $\varepsilon > 0$ be arbitrary. Because $g$ is continuous at $0$, there exists $\eta > 0$ such that every $x \in [-1, 1]$ satisfying $|x| < \eta$ satisfies $|g(x) - g(0)| < \varepsilon$. Choosing $x := \min\{\eta/2, 1/2\} \in (0, 1] \subseteq [-1, 1] \setminus \{0\}$ gives $g(x) = 0$ by item 1 and $|x| < \eta$, whence $|g(0)| = |g(x) - g(0)| < \varepsilon$. Because $\varepsilon > 0$ is arbitrary, $g(0) = 0$.

Consequently, $g(x) = 0$ for all $x \in [-1, 1]$, meaning $g = 0_V$. Thus $U^\perp = \{0_V\}$.

---
### Part (b): Failure of Finite-Dimensional Orthogonal Complement Theorems
Using $U^\perp = \{0_V\}$ from part (a) and $U \subsetneq V$:
1. **Failure of Direct-Sum Decomposition:** Because $U^\perp = \{0_V\}$ and $U$ is a subspace containing $0_V$, $U + U^\perp = U + \{0_V\} = U \neq V$. Hence $V \neq U + U^\perp$, and in particular $V \neq U \oplus U^\perp$, demonstrating that [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement|orthogonal direct-sum decomposition]] fails when $U$ is infinite-dimensional.
2. **Failure of Double Orthogonal Complement Recovery:** Applying [[Proof of Elementary Properties of Orthogonal Complements|elementary properties of orthogonal complements]] yields:
$$
\begin{gather}
(U^\perp)^\perp = \{0_V\}^\perp = V \neq U, \tag{5}
\end{gather}
$$
   demonstrating that [[Proof of Double Orthogonal Complement Recovery|double orthogonal complement recovery]] fails when $U$ is infinite-dimensional.
3. **Failure of the Full-Space Criterion:** Although $U^\perp = \{0_V\}$ holds, $U \neq V$, demonstrating that the [[Proof of Trivial Orthogonal Complement Criterion for Full Space|trivial orthogonal complement criterion for the full space]] fails when $U$ is infinite-dimensional.
$$\textbf{Q.E.D.}$$