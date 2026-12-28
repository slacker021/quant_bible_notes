---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ be an arbitrary (not necessarily finite-dimensional) inner product space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V$, inner product $\langle \cdot, \cdot \rangle$, and [[Chapter 1 - Inner Products and Norms|induced norm]] $\|x\| := \sqrt{\langle x, x \rangle}$. Let $u, v, w \in V$ be arbitrary vectors. Taking $V = \mathbb{F}^2$ with the [[Proof of Algebraic Properties of Fn|algebraic properties]] of $\mathbb{F}^n$ and the [[Chapter 1 - Inner Products and Norms|Euclidean inner product]], $u = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, $v = (0_{\mathbb{F}}, 1_{\mathbb{F}})$, and $w = (1_{\mathbb{F}}, 1_{\mathbb{F}})$ gives $\|u + v\|^2 + \|u - v\|^2 = 2 + 2 = 4 = 2(\|u\|^2 + \|v\|^2)$ and $\|w - \frac{1}{2}(u + v)\|^2 = \frac{1}{2} = \frac{1}{2}(1 + 1) - \frac{1}{4}(2)$, providing an explicit **Non-Vacuity Witness** satisfying all hypotheses.

---
### Part 1 (The Parallelogram Equality)
Note that in the boundary case $V = \{0_V\}$ (or whenever $u = 0_V$ or $v = 0_V$), the identity reduces directly to $0 = 0$ or $2\|u\|^2 = 2\|u\|^2$, and is also covered by the general expansion below. By [[Chapter 1 - Inner Products and Norms|additivity and homogeneity in the first slot]], [[Proof of Elementary Algebraic Properties of an Inner Product|additivity and conjugate homogeneity in the second slot]] (with $\overline{-1_{\mathbb{F}}} = -1_{\mathbb{F}}$), and [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]], expanding $\|u + v\|^2$ and $\|u - v\|^2$ yields
$$
\begin{align}
\|u + v\|^2 &= \langle u + v, u + v \rangle = \|u\|^2 + \langle u, v \rangle + \langle v, u \rangle + \|v\|^2, \tag{1} \\[2mm]
\|u - v\|^2 &= \langle u - v, u - v \rangle = \|u\|^2 - \langle u, v \rangle - \langle v, u \rangle + \|v\|^2. \tag{2}
\end{align}
$$
Adding equation 1 and equation 2 cancels the cross terms $\langle u, v \rangle + \langle v, u \rangle$, giving the parallelogram equality:
$$
\|u + v\|^2 + \|u - v\|^2 = 2\bigl(\|u\|^2 + \|v\|^2\bigr). \tag{3}
$$

---
### Part 2 (The Midpoint Identity)
Define $x := w - u \in V$ and $y := w - v \in V$. By the [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties|vector space axioms]] and [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]],
$$
x + y = 2w - (u + v) = 2\left(w - \frac{1}{2}(u + v)\right) \quad \text{and} \quad x - y = (w - u) - (w - v) = v - u. \tag{4}
$$
Applying equation 3 to $x$ and $y$ yields
$$
\left\|2\left(w - \frac{1}{2}(u + v)\right)\right\|^2 + \|v - u\|^2 = 2\bigl(\|w - u\|^2 + \|w - v\|^2\bigr). \tag{5}
$$
Using the [[Chapter 1 - Inner Products and Norms|norm scaling identity]] $\|\lambda z\|^2 = \langle \lambda z, \lambda z \rangle = |\lambda|^2\|z\|^2$ with $\lambda = 2$ and $\lambda = -1_{\mathbb{F}}$ (so $\|v - u\|^2 = \|u - v\|^2$), equation 5 becomes
$$
4\left\|w - \frac{1}{2}(u + v)\right\|^2 + \|u - v\|^2 = 2\bigl(\|w - u\|^2 + \|w - v\|^2\bigr). \tag{6}
$$
Subtracting $\|u - v\|^2$ from both sides of equation 6 and dividing by $4$ produces the midpoint identity:
$$
\left\|w - \frac{1}{2}(u + v)\right\|^2 = \frac{\|w - u\|^2 + \|w - v\|^2}{2} - \frac{\|u - v\|^2}{4}. \tag{7}
$$

---
### Part 3 (Apollonius's Identity)
Let $a, b, c \ge 0$ be the side lengths of a triangle in $\mathbb{R}^2$ (so that $a + b \ge c$, $a + c \ge b$, and $b + c \ge a$), and let $d \ge 0$ be the length of the line segment from the midpoint of the side of length $c$ to the opposite vertex. Realize the triangle in $\mathbb{R}^2$ endowed with the [[Proof of Algebraic Properties of Fn|algebraic properties]] of $\mathbb{F}^n$ and the [[Chapter 1 - Inner Products and Norms|Euclidean inner product]] by setting $u = (0, 0)$ and $v = (c, 0)$.
- If $c = 0$, then $u = v = (0, 0)$, the triangle inequality forces $a = b$, and taking $w = (a, 0)$ gives $\|w - u\| = \|w - v\| = a = b$, $\|u - v\| = 0 = c$, and $d = \|w - \frac{1}{2}(u + v)\| = a$.
- If $c > 0$, set $x_0 := \frac{a^2 + c^2 - b^2}{2c}$. Because
$$
a^2 - x_0^2 = \frac{4a^2c^2 - (a^2 + c^2 - b^2)^2}{4c^2} = \frac{(b + a - c)(b - a + c)(a + c + b)(a + c - b)}{4c^2} \ge 0,
$$
$y_0 := \sqrt{a^2 - x_0^2} \in \mathbb{R}$ exists, and $w := (x_0, y_0) \in \mathbb{R}^2$ satisfies $\|u - v\| = c$, $\|w - u\| = \sqrt{x_0^2 + y_0^2} = a$, and
$$
\|w - v\|^2 = (x_0 - c)^2 + y_0^2 = x_0^2 - 2cx_0 + c^2 + (a^2 - x_0^2) = a^2 + c^2 - (a^2 + c^2 - b^2) = b^2,
$$
so $\|w - v\| = b$. Moreover, the midpoint of the side joining $u$ and $v$ is $\frac{1}{2}(u + v)$, and the length of the segment joining $w$ to this midpoint is $d = \left\|w - \frac{1}{2}(u + v)\right\|$.

Substituting $\|w - u\| = a$, $\|w - v\| = b$, $\|u - v\| = c$, and $\left\|w - \frac{1}{2}(u + v)\right\| = d$ into equation 7 yields
$$
d^2 = \frac{a^2 + b^2}{2} - \frac{c^2}{4}. \tag{8}
$$
Multiplying equation 8 by $2$ and rearranging establishes Apollonius's identity:
$$
a^2 + b^2 = \frac{1}{2}c^2 + 2d^2.
$$
$$\textbf{Q.E.D.}$$