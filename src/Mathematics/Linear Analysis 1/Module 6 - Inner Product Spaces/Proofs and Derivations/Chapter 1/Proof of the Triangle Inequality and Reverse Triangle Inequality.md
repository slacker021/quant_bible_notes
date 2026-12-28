---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ be an arbitrary (not necessarily finite-dimensional) inner product space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V$, [[Chapter 1 - Inner Products and Norms|inner product]] $\langle \cdot, \cdot \rangle$, and induced norm $\|x\| := \sqrt{\langle x, x \rangle}$. Let $u, v \in V$ be arbitrary vectors. Taking $V = \mathbb{F}^2$ ([[Proof of Algebraic Properties of Fn|algebraic properties of coordinate spaces]]) with the [[Chapter 1 - Inner Products and Norms|Euclidean inner product]], $u = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, and $v = (0_{\mathbb{F}}, 1_{\mathbb{F}})$ gives $\|u + v\| = \sqrt{2} < 2 = \|u\| + \|v\|$ and $|\|u\| - \|v\|| = 0 < \sqrt{2} = \|u - v\|$, supplying an explicit **Non-Vacuity Witness** satisfying all hypotheses.

---
### Part 1 (The Triangle Inequality and Its Equality Condition)
Expanding $\|u + v\|^2$ via [[Chapter 1 - Inner Products and Norms|additivity in both slots and conjugate symmetry]] of the inner product and [[Proof of Algebraic and Modulus Identities for Complex Conjugation|complex conjugation identities]] yields
$$
\begin{align}
\|u + v\|^2 &= \langle u + v, u + v \rangle \\
&= \langle u, u \rangle + \langle v, v \rangle + \langle u, v \rangle + \langle v, u \rangle \\
&= \|u\|^2 + \|v\|^2 + \langle u, v \rangle + \overline{\langle u, v \rangle} \\
&= \|u\|^2 + \|v\|^2 + 2\operatorname{Re}\langle u, v \rangle. \tag{1}
\end{align}
$$
For any complex number $z = x + iy$ with $x, y \in \mathbb{R}$, the [[Proof of Algebraic and Modulus Identities for Complex Conjugation|complex modulus component bound]] gives $\operatorname{Re}(z) = x \le \sqrt{x^2 + y^2} = |z|$; when $\mathbb{F} = \mathbb{R}$, $\operatorname{Re}\langle u, v \rangle = \langle u, v \rangle \le |\langle u, v \rangle|$ holds directly. Applying this bound to $\langle u, v \rangle$ and then invoking the [[Proof of the Cauchy-Schwarz Inequality|Cauchy-Schwarz inequality]] yields
$$
\begin{align}
\|u + v\|^2 &= \|u\|^2 + \|v\|^2 + 2\operatorname{Re}\langle u, v \rangle \\
&\le \|u\|^2 + \|v\|^2 + 2|\langle u, v \rangle| \tag{2} \\
&\le \|u\|^2 + \|v\|^2 + 2\|u\|\|v\| \tag{3} \\
&= (\|u\| + \|v\|)^2.
\end{align}
$$
Because $\|u + v\| \ge 0$ and $\|u\| + \|v\| \ge 0$, taking nonnegative square roots gives the triangle inequality $\|u + v\| \le \|u\| + \|v\|$.

To establish the equality characterization, observe from inequalities 2 and 3 that $\|u + v\| = \|u\| + \|v\|$ holds if and only if $\|u + v\|^2 = (\|u\| + \|v\|)^2$, which occurs if and only if equality holds in both inequality 2 and inequality 3:
$$
\operatorname{Re}\langle u, v \rangle = |\langle u, v \rangle| \quad \text{and} \quad |\langle u, v \rangle| = \|u\|\|v\|. \tag{4}
$$
Condition 4 is equivalent to the single equation
$$
\langle u, v \rangle = \|u\|\|v\|. \tag{5}
$$
Indeed, if equation 5 holds, then $\langle u, v \rangle$ is real and nonnegative, whence $\operatorname{Re}\langle u, v \rangle = \langle u, v \rangle = |\langle u, v \rangle| = \|u\|\|v\|$, so condition 4 holds. Conversely, if condition 4 holds, write $\langle u, v \rangle = x + iy$ with $x, y \in \mathbb{R}$; then $x = \operatorname{Re}\langle u, v \rangle = |\langle u, v \rangle| = \sqrt{x^2 + y^2} \ge 0$, so squaring gives $x^2 = x^2 + y^2$, forcing $y^2 = 0$ and thus $y = 0$. Therefore $\langle u, v \rangle = x = |\langle u, v \rangle| = \|u\|\|v\|$, proving equation 5.

It remains to show that equation 5 holds if and only if one of $u, v$ is a nonnegative real multiple of the other.
- **Sufficiency:** Suppose first that $u = cv$ for some $c \in [0, \infty)$. Then [[Chapter 1 - Inner Products and Norms|homogeneity in the first slot]] gives $\langle u, v \rangle = c\|v\|^2$, while $\|cv\| = |c|\|v\| = c\|v\|$ (since $c \ge 0$) gives $\|u\|\|v\| = c\|v\|^2$, so equation 5 holds. Symmetrically, if $v = cu$ for some $c \in [0, \infty)$, then conjugate homogeneity in the second slot and $\overline{c} = c$ give $\langle u, v \rangle = \overline{c}\|u\|^2 = c\|u\|^2 = \|u\|\|cu\| = \|u\|\|v\|$.
- **Necessity:** Suppose equation 5 holds. If $u = 0_V$ or $v = 0_V$ (covering in particular $V = \{0_V\}$), then the zero vector equals $0 \cdot v$ or $0 \cdot u$ with $0 \in [0, \infty)$. Assume now that $u \neq 0_V$ and $v \neq 0_V$. Equation 5 implies $|\langle u, v \rangle| = \langle u, v \rangle = \|u\|\|v\|$, so the equality condition of the [[Proof of the Cauchy-Schwarz Inequality|Cauchy-Schwarz inequality]] guarantees that one of $u, v$ is a scalar multiple of the other. Because both $u$ and $v$ are nonzero, neither can equal $0_{\mathbb{F}}$ times the other, so there exists $\lambda \in \mathbb{F} \setminus \{0_{\mathbb{F}}\}$ such that $u = \lambda v$. Substituting $u = \lambda v$ into equation 5 yields
$$
\lambda \|v\|^2 = \langle \lambda v, v \rangle = \langle u, v \rangle = \|u\|\|v\| = \|\lambda v\|\|v\| = |\lambda|\|v\|^2.
$$
Because $v \neq 0_V$, definiteness gives $\|v\|^2 > 0$; dividing by $\|v\|^2$ leaves $\lambda = |\lambda| \in (0, \infty) \subseteq [0, \infty)$. Thus $u$ is a nonnegative real multiple of $v$.

---
### Part 2 (The Reverse Triangle Inequality)
Writing $u = (u - v) + v$ and applying Part 1 to the vectors $u - v$ and $v$ yields
$$
\|u\| = \|(u - v) + v\| \le \|u - v\| + \|v\|, \quad \text{so} \quad \|u\| - \|v\| \le \|u - v\|. \tag{6}
$$
Writing $v = (v - u) + u$, applying Part 1 to $v - u$ and $u$, and using $\|v - u\| = \|(-1_{\mathbb{F}})(u - v)\| = |-1_{\mathbb{F}}|\|u - v\| = \|u - v\|$ via [[Chapter 1 - Inner Products and Norms|absolute homogeneity]] and [[Proof of Elementary Arithmetic Properties of Vector Spaces|vector space arithmetic]] gives
$$
\|v\| = \|(v - u) + u\| \le \|v - u\| + \|u\| = \|u - v\| + \|u\|, \quad \text{so} \quad -(\|u\| - \|v\|) = \|v\| - \|u\| \le \|u - v\|. \tag{7}
$$
Combining inequalities 6 and 7 gives $|\|u\| - \|v\|| \le \|u - v\|$.
$$\textbf{Q.E.D.}$$