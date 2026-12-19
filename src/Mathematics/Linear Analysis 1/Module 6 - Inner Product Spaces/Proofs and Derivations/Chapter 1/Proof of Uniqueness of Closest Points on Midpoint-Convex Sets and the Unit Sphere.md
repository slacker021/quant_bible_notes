---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with [[Chapter 1 - Scalar Fields and Coordinate Spaces|additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$]], and let $V$ be an arbitrary (not necessarily finite-dimensional) inner product space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity $0_V$]], inner product $\langle \cdot, \cdot \rangle$, and [[Chapter 1 - Inner Products and Norms|induced norm $\|x\| := \sqrt{\langle x, x \rangle}$]]. Taking $V = \mathbb{F}^2$ with the [[Chapter 1 - Inner Products and Norms|Euclidean inner product]] on [[Proof of Algebraic Properties of Fn|$\mathbb{F}^n$]], $E = \{(t \cdot 1_{\mathbb{F}}, 0_{\mathbb{F}}) : t \in [0, 1]\}$, $w = (2 \cdot 1_{\mathbb{F}}, 0_{\mathbb{F}})$, and $v = (2 \cdot 1_{\mathbb{F}}, 0_{\mathbb{F}}) \neq 0_V$ yields $u = (1_{\mathbb{F}}, 0_{\mathbb{F}}) = v/\|v\|$ as the unique closest point in $E$ to $w$ and the unique closest unit vector to $v$; this supplies an explicit **Non-Vacuity Witness** satisfying the hypotheses of both parts simultaneously.

---
### Part 1 (Uniqueness of Closest Points on Midpoint-Convex Sets)
Let $E \subseteq V$ satisfy $\frac{1}{2}(u + v) \in E$ for all $u, v \in E$, and let $w \in V$. (In the boundary cases $E = \emptyset$, $V = \{0_V\}$, or whenever no element of $E$ minimizes $\|w - x\|$ over $x \in E$, the number of closest points in $E$ to $w$ is $0$ or $1$, so uniqueness holds.)

Suppose $u_1, u_2 \in E$ both satisfy
$$
\|w - u_1\| \le \|w - x\| \quad \text{and} \quad \|w - u_2\| \le \|w - x\| \quad \text{for all } x \in E. \tag{1}
$$
Setting $x = u_2$ in the first inequality of relation 1 and $x = u_1$ in the second yields $\|w - u_1\| = \|w - u_2\|$; denote this common nonnegative distance by $d := \|w - u_1\| = \|w - u_2\|$.

By the midpoint-closure hypothesis on $E$, the midpoint $m := \frac{1}{2}(u_1 + u_2)$ belongs to $E$. Setting $x = m$ in relation 1 gives $d = \|w - u_1\| \le \|w - m\|$, and squaring both nonnegative sides yields $d^2 \le \|w - m\|^2$. Applying the [[Proof of the Parallelogram Equality and Apollonius Identity|midpoint identity]] to $u_1, u_2, w \in V$ gives
$$
\|w - m\|^2 = \left\|w - \frac{1}{2}(u_1 + u_2)\right\|^2 = \frac{\|w - u_1\|^2 + \|w - u_2\|^2}{2} - \frac{\|u_1 - u_2\|^2}{4} = d^2 - \frac{\|u_1 - u_2\|^2}{4}. \tag{2}
$$
Combining $d^2 \le \|w - m\|^2$ with equation 2 produces
$$
d^2 \le d^2 - \frac{\|u_1 - u_2\|^2}{4}, \quad \text{whence} \quad \|u_1 - u_2\|^2 \le 0. \tag{3}
$$
Because $\|u_1 - u_2\|^2 \ge 0$, inequality 3 forces $\|u_1 - u_2\|^2 = 0$, and thus $\|u_1 - u_2\| = 0$. By [[Chapter 1 - Inner Products and Norms|definiteness of the norm]], $u_1 - u_2 = 0_V$, so $u_1 = u_2$. Hence there is at most one $u \in E$ satisfying $\|w - u\| \le \|w - x\|$ for all $x \in E$.

---
### Part 2 (Closest Point on the Unit Sphere)
Let $v \in V \setminus \{0_V\}$ and let $u \in V$ satisfy $\|u\| = 1$. Because $v \neq 0_V$, definiteness gives $\|v\| > 0$, so $v_0 := \frac{v}{\|v\|} \in V$ is well-defined and satisfies $\|v_0\| = \frac{1}{\|v\|}\|v\| = 1$. By [[Chapter 1 - Inner Products and Norms|homogeneity of the norm]],
$$
\left\|v - \frac{v}{\|v\|}\right\| = \left\|\left(1 - \frac{1}{\|v\|}\right)v\right\| = \left|1 - \frac{1}{\|v\|}\right|\|v\| = \bigl|\|v\| - 1\bigr|. \tag{4}
$$
Since $\|u\| = 1$, applying the [[Proof of the Triangle Inequality and Reverse Triangle Inequality|reverse triangle inequality]] directly yields
$$
\left\|v - \frac{v}{\|v\|}\right\| = \bigl|\|v\| - \|u\|\bigr| \le \|v - u\|. \tag{5}
$$

To determine when equality holds in inequality 5, compute $\|v - u\|^2$ and $\left\|v - \frac{v}{\|v\|}\right\|^2$ explicitly. Using [[Chapter 1 - Inner Products and Norms|additivity and conjugate symmetry]], [[Proof of Algebraic and Modulus Identities for Complex Conjugation|complex conjugation identities]], and $\|u\| = 1$,
$$
\|v - u\|^2 = \langle v - u, v - u \rangle = \|v\|^2 - \langle v, u \rangle - \overline{\langle v, u \rangle} + \|u\|^2 = \|v\|^2 - 2\operatorname{Re}\langle v, u \rangle + 1, \tag{6}
$$
while squaring equation 4 yields
$$
\left\|v - \frac{v}{\|v\|}\right\|^2 = \bigl(\|v\| - 1\bigr)^2 = \|v\|^2 - 2\|v\| + 1. \tag{7}
$$
Subtracting equation 7 from equation 6 gives
$$
\|v - u\|^2 - \left\|v - \frac{v}{\|v\|}\right\|^2 = 2\bigl(\|v\| - \operatorname{Re}\langle v, u \rangle\bigr). \tag{8}
$$
By [[Proof of Algebraic and Modulus Identities for Complex Conjugation|$\operatorname{Re}(z) \le |z|$]], the [[Proof of the Cauchy-Schwarz Inequality|Cauchy–Schwarz inequality]], and $\|u\| = 1$,
$$
\operatorname{Re}\langle v, u \rangle \le |\langle v, u \rangle| \le \|v\|\|u\| = \|v\|. \tag{9}
$$
Equality holds in inequality 5 if and only if $\|v - u\|^2 = \left\|v - \frac{v}{\|v\|}\right\|^2$, which by equation 8 holds if and only if $\operatorname{Re}\langle v, u \rangle = \|v\|$. By inequality 9, this occurs if and only if
$$
\operatorname{Re}\langle v, u \rangle = |\langle v, u \rangle| = \|v\|\|u\|. \tag{10}
$$
Writing $\langle v, u \rangle = x + iy$ with $x, y \in \mathbb{R}$, the first equality in relation 10 gives $x = \sqrt{x^2 + y^2}$, so squaring forces $y = 0$ and hence $\langle v, u \rangle = \|v\|\|u\| = \|v\|$. By the [[Proof of the Cauchy-Schwarz Inequality|equality condition of the Cauchy–Schwarz inequality]] (noting $v \neq 0_V$ and $u \neq 0_V$ since $\|u\| = 1$), $u = \lambda v$ for some $\lambda \in \mathbb{F}$. Substituting $u = \lambda v$ into $\langle v, u \rangle = \|v\|$ gives $\overline{\lambda}\|v\|^2 = \|v\|$; dividing by $\|v\|^2 > 0$ yields $\overline{\lambda} = \frac{1}{\|v\|} \in \mathbb{R}$, whence $\lambda = \frac{1}{\|v\|}$ and $u = \frac{v}{\|v\|}$. Conversely, substituting $u = \frac{v}{\|v\|}$ makes inequality 5 an equality.
$$\textbf{Q.E.D.}$$