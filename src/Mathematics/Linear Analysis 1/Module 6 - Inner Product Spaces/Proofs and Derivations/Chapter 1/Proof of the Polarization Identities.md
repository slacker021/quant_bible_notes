---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ be an arbitrary (not necessarily finite-dimensional) inner product space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V$, [[Chapter 1 - Inner Products and Norms|inner product]] $\langle \cdot, \cdot \rangle$, and induced norm $\|x\| := \sqrt{\langle x, x \rangle}$. Let $u, v \in V$ be arbitrary vectors. Taking $V = \mathbb{R}^2$ with the [[Chapter 1 - Inner Products and Norms|Euclidean inner product]] and $u = (2, 1)$, $v = (1, 0)$ yields $\frac{1}{4}(\|u + v\|^2 - \|u - v\|^2) = \frac{1}{4}(10 - 2) = 2 = \langle u, v \rangle$, while taking $V = \mathbb{C}^2$ (a [[Proof of Algebraic Properties of Fn|standard coordinate space]]) with the Euclidean inner product and $u = (1, 1)$, $v = (i, 1)$ yields $\frac{1}{4}(\|(1 + i, 2)\|^2 - \|(1 - i, 0)\|^2 + i\|(0, 1 + i)\|^2 - i\|(2, 1 - i)\|^2) = \frac{1}{4}(6 - 2 + 2i - 6i) = 1 - i = \langle u, v \rangle$; these supply explicit **Non-Vacuity Witnesses** for both scalar fields. (In the boundary case $V = \{0_V\}$, all norms and inner products vanish, so both identities reduce to $0_{\mathbb{F}} = 0_{\mathbb{F}}$.)

---
### Part 1 (Real Polarization Identity, $\mathbb{F} = \mathbb{R}$)
Suppose $\mathbb{F} = \mathbb{R}$. Because every real number equals its complex conjugate, [[Chapter 1 - Inner Products and Norms|conjugate symmetry]] of the inner product simplifies to $\langle v, u \rangle = \langle u, v \rangle$. Expanding $\|u + v\|^2$ and $\|u - v\|^2$ by [[Chapter 1 - Inner Products and Norms|additivity and homogeneity in the first slot]] together with [[Proof of Elementary Algebraic Properties of an Inner Product|additivity and conjugate homogeneity in the second slot]] (where $\overline{-1} = -1$) gives
$$
\begin{align}
\|u + v\|^2 &= \langle u + v, u + v \rangle = \|u\|^2 + \langle u, v \rangle + \langle v, u \rangle + \|v\|^2 = \|u\|^2 + 2\langle u, v \rangle + \|v\|^2, \tag{1} \\[2mm]
\|u - v\|^2 &= \langle u - v, u - v \rangle = \|u\|^2 - \langle u, v \rangle - \langle v, u \rangle + \|v\|^2 = \|u\|^2 - 2\langle u, v \rangle + \|v\|^2. \tag{2}
\end{align}
$$
Subtracting equation 2 from equation 1 cancels $\|u\|^2$ and $\|v\|^2$, leaving
$$
\|u + v\|^2 - \|u - v\|^2 = 4\langle u, v \rangle.
$$
Dividing by $4$ yields the real polarization identity:
$$
\langle u, v \rangle = \frac{1}{4}\bigl(\|u + v\|^2 - \|u - v\|^2\bigr).
$$

---
### Part 2 (Complex Polarization Identity, $\mathbb{F} = \mathbb{C}$)
Suppose $\mathbb{F} = \mathbb{C}$. Expanding $\|u + v\|^2$ and $\|u - v\|^2$ via [[Chapter 1 - Inner Products and Norms|additivity and homogeneity in the first slot]] and [[Proof of Elementary Algebraic Properties of an Inner Product|additivity and conjugate homogeneity in the second slot]] (with $\overline{-1} = -1$) gives
$$
\begin{align}
\|u + v\|^2 &= \langle u + v, u + v \rangle = \|u\|^2 + \langle u, v \rangle + \langle v, u \rangle + \|v\|^2, \tag{3} \\[2mm]
\|u - v\|^2 &= \langle u - v, u - v \rangle = \|u\|^2 - \langle u, v \rangle - \langle v, u \rangle + \|v\|^2. \tag{4}
\end{align}
$$
Subtracting equation 4 from equation 3 yields
$$
\|u + v\|^2 - \|u - v\|^2 = 2\bigl(\langle u, v \rangle + \langle v, u \rangle\bigr). \tag{5}
$$
Next, replace $v$ by $iv$ in equation 5. Using [[Chapter 1 - Inner Products and Norms|homogeneity in the first slot]] and [[Proof of Elementary Algebraic Properties of an Inner Product|conjugate homogeneity in the second slot]] ($\langle u, iv \rangle = \overline{i}\langle u, v \rangle = -i\langle u, v \rangle$ and $\langle iv, u \rangle = i\langle v, u \rangle$, via [[Proof of Algebraic and Modulus Identities for Complex Conjugation|complex conjugation]]), equation 5 becomes
$$
\|u + iv\|^2 - \|u - iv\|^2 = 2\bigl(\langle u, iv \rangle + \langle iv, u \rangle\bigr) = 2\bigl(-i\langle u, v \rangle + i\langle v, u \rangle\bigr). \tag{6}
$$
Multiplying equation 6 by $i$ and using $i^2 = -1$ gives
$$
i\|u + iv\|^2 - i\|u - iv\|^2 = 2\bigl(\langle u, v \rangle - \langle v, u \rangle\bigr). \tag{7}
$$
Adding equation 5 and equation 7 cancels $\langle v, u \rangle$, producing
$$
\|u + v\|^2 - \|u - v\|^2 + i\|u + iv\|^2 - i\|u - iv\|^2 = 4\langle u, v \rangle.
$$
Dividing by $4$ establishes the complex polarization identity:
$$
\langle u, v \rangle = \frac{1}{4}\bigl(\|u + v\|^2 - \|u - v\|^2 + i\|u + iv\|^2 - i\|u - iv\|^2\bigr).
$$
$$\textbf{Q.E.D.}$$