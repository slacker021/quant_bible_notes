---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $U$ be an arbitrary (not necessarily finite-dimensional) vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_U$. Recall that a norm on $U$ is a function $\|\cdot\| : U \to [0, \infty)$ satisfying definiteness ($\|u\| = 0$ if and only if $u = 0_U$), absolute homogeneity ($\|\alpha u\| = |\alpha|\|u\|$ for all $\alpha \in \mathbb{F}$ and $u \in U$), and the triangle inequality ($\|u + v\| \le \|u\| + \|v\|$ for all $u, v \in U$). Taking $U = \mathbb{F}^2$ with the [[Chapter 1 - Inner Products and Norms|Euclidean norm]] $\|(x_1, x_2)\|_2 := \sqrt{|x_1|^2 + |x_2|^2}$ (using the [[Proof of Algebraic Properties of Fn|algebraic properties of $\mathbb{F}^n$]]) supplies an explicit **Non-Vacuity Witness** satisfying all hypotheses of Parts 1–3, while $p = 2$ and $p = 1$ on $\mathbb{R}^2$ witness the equivalence and its failure in Part 4. (In the degenerate boundary case $U = \{0_U\}$, the zero functional $\langle 0_U, 0_U \rangle := 0_{\mathbb{F}}$ is the unique inner product and induces the unique norm $\|0_U\| = 0$, which satisfies the parallelogram equality identically.)

---
### Part 1 (Necessity of the Parallelogram Equality)
Suppose there exists an inner product $\langle \cdot, \cdot \rangle$ on $U$ such that $\|u\| = \langle u, u \rangle^{1/2}$ for all $u \in U$. By [[Proof of the Parallelogram Equality and Apollonius Identity|the parallelogram equality]], $\|\cdot\|$ satisfies:
$$
\|x + y\|^2 + \|x - y\|^2 = 2\bigl(\|x\|^2 + \|y\|^2\bigr) \quad \text{for all } x, y \in U. \tag{1}
$$

---
### Part 2 (Sufficiency in the Real Case, $\mathbb{F} = \mathbb{R}$)
Assume $\mathbb{F} = \mathbb{R}$ and $\|\cdot\| : U \to [0, \infty)$ is a norm on $U$ satisfying equation 1. Motivated by [[Proof of the Polarization Identities|the polarization identities]], define $\langle \cdot, \cdot \rangle : U \times U \to \mathbb{R}$ by
$$
\langle u, v \rangle := \frac{1}{4}\bigl(\|u + v\|^2 - \|u - v\|^2\bigr). \tag{2}
$$
The [[Chapter 1 - Inner Products and Norms|axioms of a real inner product]] and the relation $\|v\| = \langle v, v \rangle^{1/2}$ are verified in four steps.

1. **Symmetry:** For all $u, v \in U$, $u + v = v + u$ and $u - v = (-1)(v - u)$ by [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary vector space arithmetic]], so homogeneity of $\|\cdot\|$ gives $\|u - v\| = |-1|\|v - u\| = \|v - u\|$. Hence
$$
\langle u, v \rangle = \frac{1}{4}\bigl(\|v + u\|^2 - \|v - u\|^2\bigr) = \langle v, u \rangle.
$$

2. **Positivity, Definiteness, and Norm Recovery:** For every $v \in U$, homogeneity gives $\|2v\| = 2\|v\|$ and definiteness gives $\|v - v\| = \|0_U\| = 0$. Equation 2 therefore yields
$$
\langle v, v \rangle = \frac{1}{4}\bigl(\|2v\|^2 - \|0_U\|^2\bigr) = \frac{1}{4}\bigl(4\|v\|^2 - 0\bigr) = \|v\|^2 \ge 0. \tag{3}
$$
Consequently, $\langle v, v \rangle \ge 0$, $\langle v, v \rangle^{1/2} = \|v\|$, and by norm definiteness $\langle v, v \rangle = 0$ if and only if $\|v\| = 0$, which holds if and only if $v = 0_U$.

3. **Additivity in the First Slot:** Note first that for any $v \in U$, $\|0_U + v\| = \|v\| = |-1|\|v\| = \|0_U - v\|$, so $\langle 0_U, v \rangle = 0$. Let $x, y, v \in U$. Applying equation 1 to the pair $(x + v, y)$ and then to the pair $(x - v, y)$ gives
$$
\begin{align}
\|(x + y) + v\|^2 + \|(x - y) + v\|^2 &= 2\bigl(\|x + v\|^2 + \|y\|^2\bigr), \tag{4} \\[2mm]
\|(x + y) - v\|^2 + \|(x - y) - v\|^2 &= 2\bigl(\|x - v\|^2 + \|y\|^2\bigr). \tag{5}
\end{align}
$$
Subtracting equation 5 from equation 4 eliminates $2\|y\|^2$ and produces
$$
\bigl(\|(x + y) + v\|^2 - \|(x + y) - v\|^2\bigr) + \bigl(\|(x - y) + v\|^2 - \|(x - y) - v\|^2\bigr) = 2\bigl(\|x + v\|^2 - \|x - v\|^2\bigr).
$$
Dividing by $4$ gives the midpoint-linearity identity
$$
\langle x + y, v \rangle + \langle x - y, v \rangle = 2\langle x, v \rangle \quad \text{for all } x, y, v \in U. \tag{6}
$$
Setting $y = x$ in equation 6 and using $\langle 0_U, v \rangle = 0$ yields
$$
\langle 2x, v \rangle = 2\langle x, v \rangle \quad \text{for all } x, v \in U. \tag{7}
$$
Now let $u, w \in U$ be arbitrary, and set $x := \frac{1}{2}(u + w)$ and $y := \frac{1}{2}(u - w)$ so that $x + y = u$ and $x - y = w$. Applying equation 6 and equation 7 gives
$$
\langle u, v \rangle + \langle w, v \rangle = \langle x + y, v \rangle + \langle x - y, v \rangle = 2\langle x, v \rangle = \langle 2x, v \rangle = \langle u + w, v \rangle.
$$

4. **Homogeneity in the First Slot:** Fix $u, v \in U$.
   - *Zero and Positive Integers ($\mathbb{N}$):* $\langle 0 \cdot u, v \rangle = \langle 0_U, v \rangle = 0 = 0\langle u, v \rangle$. For $n = 1$, $\langle 1 \cdot u, v \rangle = \langle u, v \rangle$. Assuming $\langle ku, v \rangle = k\langle u, v \rangle$ for $k \in \mathbb{N}$, additivity in the first slot gives $\langle (k + 1)u, v \rangle = \langle ku + u, v \rangle = \langle ku, v \rangle + \langle u, v \rangle = (k + 1)\langle u, v \rangle$. By [[Proof that Induction Works|mathematical induction]], $\langle nu, v \rangle = n\langle u, v \rangle$ for all $n \in \mathbb{N}$.
   - *Integers ($\mathbb{Z}$):* By homogeneity of $\|\cdot\|$, $\|-u + v\| = \|u - v\|$ and $\|-u - v\| = \|u + v\|$, so equation 2 gives
$$
\langle -u, v \rangle = \frac{1}{4}\bigl(\|u - v\|^2 - \|u + v\|^2\bigr) = -\langle u, v \rangle. \tag{8}
$$
Hence for any $n \in \mathbb{N}$, $\langle (-n)u, v \rangle = \langle -(nu), v \rangle = -\langle nu, v \rangle = -n\langle u, v \rangle$, proving $\langle mu, v \rangle = m\langle u, v \rangle$ for all $m \in \mathbb{Z}$.
   - *Rationals ($\mathbb{Q}$):* Let $q = m/n \in \mathbb{Q}$ with $m \in \mathbb{Z}$ and $n \in \mathbb{N}$. Applying the $\mathbb{N}$-homogeneity property to $\frac{1}{n}u$ gives $n\langle \frac{1}{n}u, v \rangle = \langle n(\frac{1}{n}u), v \rangle = \langle u, v \rangle$, so $\langle \frac{1}{n}u, v \rangle = \frac{1}{n}\langle u, v \rangle$. Combining this with $\mathbb{Z}$-homogeneity yields $\langle \frac{m}{n}u, v \rangle = \langle m(\frac{1}{n}u), v \rangle = m\langle \frac{1}{n}u, v \rangle = \frac{m}{n}\langle u, v \rangle$.
   - *Reals ($\mathbb{R}$):* For any fixed $w \in U$, define $g_w : \mathbb{R} \to \mathbb{R}$ by $g_w(t) := \|tu + w\|$. For arbitrary $t, s \in \mathbb{R}$, the norm's triangle inequality and homogeneity give
$$
\|tu + w\| = \|(t - s)u + (su + w)\| \le |t - s|\|u\| + \|su + w\|,
$$
and symmetrically $\|su + w\| \le |t - s|\|u\| + \|tu + w\|$, whence
$$
\bigl|g_w(t) - g_w(s)\bigr| = \bigl|\|tu + w\| - \|su + w\|\bigr| \le |t - s|\|u\|. \tag{9}
$$
Inequality 9 implies that $g_w$ is continuous at every $t_0 \in \mathbb{R}$: if $\|u\| = 0$, $g_w$ is constant; if $\|u\| > 0$, then for every $\varepsilon > 0$, setting $\delta := \varepsilon / \|u\| > 0$ ensures that $|t - t_0| < \delta$ implies $|g_w(t) - g_w(t_0)| < \varepsilon$. By [[Proof of Preservation of Continuity under Algebraic Field Operations|preservation of continuity under algebraic operations]], the functions $t \mapsto (g_v(t))^2 = \|tu + v\|^2$, $t \mapsto (g_{-v}(t))^2 = \|tu - v\|^2$, and therefore
$$
f(t) := \langle tu, v \rangle - t\langle u, v \rangle = \frac{1}{4}\bigl((g_v(t))^2 - (g_{-v}(t))^2\bigr) - t\langle u, v \rangle
$$
are continuous on $\mathbb{R}$. Let $\lambda \in \mathbb{R}$ be arbitrary. Suppose for contradiction that $f(\lambda) \neq 0$, and set $\varepsilon := \frac{1}{2}|f(\lambda)| > 0$. Continuity of $f$ at $\lambda$ provides $\delta > 0$ such that $|t - \lambda| < \delta$ implies $|f(t) - f(\lambda)| < \varepsilon$. By [[Proof of the Principle of Archimedes|the Archimedean property]] and [[Proof of the Bounds in the Natural Numbers and Integers|the integer-bounds property]], there exist $n \in \mathbb{N}$ with $n > 1/\delta$ and $m \in \mathbb{Z}$ with $m \le n\lambda < m + 1$, so $q := m/n \in \mathbb{Q}$ satisfies $|q - \lambda| < 1/n < \delta$. Because $q \in \mathbb{Q}$, the rational homogeneity proved above gives $f(q) = 0$, whence $|f(\lambda)| = |f(q) - f(\lambda)| < \varepsilon = \frac{1}{2}|f(\lambda)|$, a contradiction. Thus $f(\lambda) = 0$, i.e., $\langle \lambda u, v \rangle = \lambda\langle u, v \rangle$ for all $\lambda \in \mathbb{R}$.

Thus $\langle \cdot, \cdot \rangle$ is a real inner product on $U$ inducing $\|\cdot\|$.

---
### Part 3 (Sufficiency in the Complex Case, $\mathbb{F} = \mathbb{C}$)
Assume $\mathbb{F} = \mathbb{C}$ and $\|\cdot\| : U \to [0, \infty)$ is a complex norm on $U$ satisfying equation 1. Restricting scalar multiplication on $U$ from $\mathbb{C}$ to $\mathbb{R}$ makes $U$ a real vector space on which $\|\cdot\|$ is a real norm satisfying equation 1. By Part 2,
$$
\langle u, v \rangle_{\mathbb{R}} := \frac{1}{4}\bigl(\|u + v\|^2 - \|u - v\|^2\bigr) \tag{10}
$$
is a real inner product on $U$ satisfying $\langle v, v \rangle_{\mathbb{R}} = \|v\|^2$ for all $v \in U$. Motivated by [[Proof of the Polarization Identities|the polarization identities]], define $\langle \cdot, \cdot \rangle : U \times U \to \mathbb{C}$ by
$$
\langle u, v \rangle := \frac{1}{4}\bigl(\|u + v\|^2 - \|u - v\|^2 + i\|u + iv\|^2 - i\|u - iv\|^2\bigr) = \langle u, v \rangle_{\mathbb{R}} + i\langle u, iv \rangle_{\mathbb{R}}. \tag{11}
$$
Observe first that for all $x, y \in U$, complex homogeneity of $\|\cdot\|$ with $|i| = 1$ (from [[Proof of Algebraic and Modulus Identities for Complex Conjugation|the modulus identities for complex conjugation]]) gives
$$
\langle ix, iy \rangle_{\mathbb{R}} = \frac{1}{4}\bigl(\|i(x + y)\|^2 - \|i(x - y)\|^2\bigr) = \frac{1}{4}\bigl(\|x + y\|^2 - \|x - y\|^2\bigr) = \langle x, y \rangle_{\mathbb{R}}. \tag{12}
$$
In particular, setting $x = iu$ and $y = v$ (so $ix = i^2 u = -u$) and using $\mathbb{R}$-linearity of $\langle \cdot, \cdot \rangle_{\mathbb{R}}$ in the first slot yields
$$
\langle iu, v \rangle_{\mathbb{R}} = \langle i(iu), iv \rangle_{\mathbb{R}} = \langle -u, iv \rangle_{\mathbb{R}} = -\langle u, iv \rangle_{\mathbb{R}}. \tag{13}
$$
The [[Chapter 1 - Inner Products and Norms|axioms of a complex inner product]] and norm recovery follow from equations 11, 12, and 13:

1. **Positivity, Definiteness, and Norm Recovery:** For any $v \in U$, symmetry and equation 13 give $\langle v, iv \rangle_{\mathbb{R}} = \langle iv, v \rangle_{\mathbb{R}} = -\langle v, iv \rangle_{\mathbb{R}}$, forcing $\langle v, iv \rangle_{\mathbb{R}} = 0$. Therefore equation 11 gives
$$
\langle v, v \rangle = \langle v, v \rangle_{\mathbb{R}} + i \cdot 0 = \|v\|^2 \ge 0,
$$
so $\langle v, v \rangle^{1/2} = \|v\|$ and $\langle v, v \rangle = 0$ if and only if $v = 0_U$.

2. **Additivity in the First Slot:** For $u, w, v \in U$, additivity of $\langle \cdot, \cdot \rangle_{\mathbb{R}}$ in the first slot yields
$$
\langle u + w, v \rangle = \langle u + w, v \rangle_{\mathbb{R}} + i\langle u + w, iv \rangle_{\mathbb{R}} = \bigl(\langle u, v \rangle_{\mathbb{R}} + i\langle u, iv \rangle_{\mathbb{R}}\bigr) + \bigl(\langle w, v \rangle_{\mathbb{R}} + i\langle w, iv \rangle_{\mathbb{R}}\bigr) = \langle u, v \rangle + \langle w, v \rangle.
$$

3. **Homogeneity in the First Slot:** Let $u, v \in U$. For $r \in \mathbb{R}$, $\mathbb{R}$-homogeneity of $\langle \cdot, \cdot \rangle_{\mathbb{R}}$ gives
$$
\langle ru, v \rangle = \langle ru, v \rangle_{\mathbb{R}} + i\langle ru, iv \rangle_{\mathbb{R}} = r\langle u, v \rangle_{\mathbb{R}} + ir\langle u, iv \rangle_{\mathbb{R}} = r\langle u, v \rangle.
$$
For multiplication by $i$, equations 12 and 13 yield
$$
\langle iu, v \rangle = \langle iu, v \rangle_{\mathbb{R}} + i\langle iu, iv \rangle_{\mathbb{R}} = -\langle u, iv \rangle_{\mathbb{R}} + i\langle u, v \rangle_{\mathbb{R}} = i\bigl(\langle u, v \rangle_{\mathbb{R}} + i\langle u, iv \rangle_{\mathbb{R}}\bigr) = i\langle u, v \rangle.
$$
Hence for an arbitrary $\lambda = a + bi \in \mathbb{C}$ with $a, b \in \mathbb{R}$, additivity in the first slot, $\mathbb{R}$-homogeneity, and $i$-homogeneity give
$$
\langle \lambda u, v \rangle = \langle au + b(iu), v \rangle = a\langle u, v \rangle + b\langle iu, v \rangle = (a + bi)\langle u, v \rangle = \lambda\langle u, v \rangle.
$$

4. **Conjugate Symmetry:** For all $u, v \in U$, symmetry of $\langle \cdot, \cdot \rangle_{\mathbb{R}}$ and equation 13 give
$$
\overline{\langle v, u \rangle} = \overline{\langle v, u \rangle_{\mathbb{R}} + i\langle v, iu \rangle_{\mathbb{R}}} = \langle v, u \rangle_{\mathbb{R}} - i\langle v, iu \rangle_{\mathbb{R}} = \langle u, v \rangle_{\mathbb{R}} - i\bigl(-\langle u, iv \rangle_{\mathbb{R}}\bigr) = \langle u, v \rangle_{\mathbb{R}} + i\langle u, iv \rangle_{\mathbb{R}} = \langle u, v \rangle.
$$

Thus $\langle \cdot, \cdot \rangle$ is a complex inner product on $U$ inducing $\|\cdot\|$.

---
### Part 4 (Classification of $\ell^p$ Norms on $\mathbb{R}^2$)
Let $p > 0$ and define $\|\cdot\|_p : \mathbb{R}^2 \to [0, \infty)$ by $\|(x, y)\|_p := (|x|^p + |y|^p)^{1/p}$.
- **Sufficiency ($p = 2$):** When $p = 2$, $\|(x, y)\|_2 = (x^2 + y^2)^{1/2} = \langle (x, y), (x, y) \rangle^{1/2}$ is the norm associated with the [[Chapter 1 - Inner Products and Norms|Euclidean inner product]] on $\mathbb{R}^2$ (using the [[Proof of Algebraic Properties of Fn|algebraic properties of $\mathbb{F}^n$]]).
- **Necessity ($p = 2$):** Suppose $\|\cdot\|_p$ is the norm associated with some inner product on $\mathbb{R}^2$. By Part 1, $\|\cdot\|_p$ must satisfy equation 1. Evaluating equation 1 at $u = (1, 0)$ and $v = (0, 1)$, for which $\|u\|_p = 1$, $\|v\|_p = 1$, $\|u + v\|_p = \|(1, 1)\|_p = 2^{1/p}$, and $\|u - v\|_p = \|(1, -1)\|_p = 2^{1/p}$, gives
$$
2^{2/p} + 2^{2/p} = 2\bigl(1^2 + 1^2\bigr) = 4, \quad \text{whence} \quad 2^{2/p} = 2 = 2^1.
$$
Because $t \mapsto 2^t$ is strictly increasing on $\mathbb{R}$ (if $t > 1$, then $2^t = 2 \cdot 2^{t - 1} > 2$; if $t < 1$, then $2^t = 2 / 2^{1 - t} < 2$), $2^{2/p} = 2^1$ forces $2/p = 1$, so $p = 2$. (Moreover, for $0 < p < 1$, $\|\cdot\|_p$ fails even [[Proof of the Triangle Inequality and Reverse Triangle Inequality|the triangle inequality]], since $\|(1, 0) + (0, 1)\|_p = 2^{1/p} > 2 = \|(1, 0)\|_p + \|(0, 1)\|_p$.)
$$\textbf{Q.E.D.}$$