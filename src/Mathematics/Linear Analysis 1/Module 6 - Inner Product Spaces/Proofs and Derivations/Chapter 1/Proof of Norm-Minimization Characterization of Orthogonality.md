---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ be an arbitrary (not necessarily finite-dimensional) inner product space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V$, inner product $\langle \cdot, \cdot \rangle$, and [[Chapter 1 - Inner Products and Norms|induced norm]] $\|x\| := \sqrt{\langle x, x \rangle}$. Let $u, v \in V$ be arbitrary vectors. Taking $V = \mathbb{F}^2$ as a [[Proof of Algebraic Properties of Fn|coordinate space]] with the [[Chapter 1 - Inner Products and Norms|Euclidean inner product]], $u = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, and $v = (0_{\mathbb{F}}, 1_{\mathbb{F}})$ gives $\langle u, v \rangle = 0_{\mathbb{F}}$ and $\|u + av\| = \sqrt{1 + |a|^2} \ge 1 = \|u\|$ for every $a \in \mathbb{F}$, providing an explicit **Non-Vacuity Witness** satisfying all hypotheses.

---
### Forward Direction ($\langle u, v \rangle = 0_{\mathbb{F}} \implies \|u\| \le \|u + av\|$ for all $a \in \mathbb{F}$)
Suppose $\langle u, v \rangle = 0_{\mathbb{F}}$, and let $a \in \mathbb{F}$ be arbitrary. Using [[Chapter 1 - Inner Products and Norms|conjugate symmetry and homogeneity in the first slot]], one obtains
$$
\langle u, av \rangle = \overline{\langle av, u \rangle} = \overline{a \langle v, u \rangle} = \overline{a}\,\overline{\langle v, u \rangle} = \overline{a}\langle u, v \rangle = 0_{\mathbb{F}}. \tag{1}
$$
Thus $u$ and $av$ are orthogonal. Applying the [[Proof of the Pythagorean Theorem in Inner Product Spaces|Pythagorean Theorem in inner product spaces]] to $u$ and $av$ yields
$$
\|u + av\|^2 = \|u\|^2 + \|av\|^2. \tag{2}
$$
By positivity of the inner product, $\|av\|^2 = \langle av, av \rangle \ge 0$, so equation 2 implies $\|u\|^2 \le \|u + av\|^2$. Since $\|u\| \ge 0$ and $\|u + av\| \ge 0$, taking nonnegative square roots gives $\|u\| \le \|u + av\|$ for every $a \in \mathbb{F}$.

---
### Reverse Direction ($\|u\| \le \|u + av\|$ for all $a \in \mathbb{F} \implies \langle u, v \rangle = 0_{\mathbb{F}}$)
Assume that $\|u\| \le \|u + av\|$ for all $a \in \mathbb{F}$.

- **Boundary Case ($v = 0_V$, Including $V = \{0_V\}$):** If $v = 0_V$, then linearity in the first slot gives $\langle 0_V, u \rangle = \langle 0_{\mathbb{F}} 0_V, u \rangle = 0_{\mathbb{F}} \langle 0_V, u \rangle = 0_{\mathbb{F}}$, and [[Chapter 1 - Inner Products and Norms|conjugate symmetry]] gives $\langle u, 0_V \rangle = \overline{\langle 0_V, u \rangle} = 0_{\mathbb{F}}$.

- **Main Case ($v \neq 0_V$):** Assume $v \neq 0_V$. By [[Chapter 1 - Inner Products and Norms|definiteness and positivity of the inner product]], $\|v\|^2 = \langle v, v \rangle > 0$, so the scalar
$$
a_0 := -\frac{\langle u, v \rangle}{\|v\|^2} \in \mathbb{F} \tag{3}
$$
is well-defined. By hypothesis, $\|u\| \le \|u + a_0 v\|$; because both norms are nonnegative, squaring preserves the inequality and gives $\|u\|^2 \le \|u + a_0 v\|^2$. Expanding $\|u + a_0 v\|^2$ via [[Chapter 1 - Inner Products and Norms|additivity and homogeneity in the first slot and conjugate symmetry]], [[Proof of Elementary Algebraic Properties of an Inner Product|additivity and conjugate homogeneity in the second slot]], and the [[Proof of Algebraic and Modulus Identities for Complex Conjugation|modulus-square identity]] yields
$$
\begin{align}
\|u + a_0 v\|^2 &= \langle u + a_0 v, u + a_0 v \rangle \\
&= \langle u, u \rangle + \langle u, a_0 v \rangle + \langle a_0 v, u \rangle + \langle a_0 v, a_0 v \rangle \\
&= \|u\|^2 + \overline{a_0}\langle u, v \rangle + a_0\langle v, u \rangle + |a_0|^2\|v\|^2 \\
&= \|u\|^2 + \overline{a_0}\langle u, v \rangle + a_0\overline{\langle u, v \rangle} + |a_0|^2\|v\|^2. \tag{4}
\end{align}
$$
Because $\|v\|^2$ is a positive real number, $\overline{\|v\|^2} = \|v\|^2$, so equation 3 gives $\overline{a_0} = -\frac{\overline{\langle u, v \rangle}}{\|v\|^2}$ and $|a_0|^2 = a_0\overline{a_0} = \frac{|\langle u, v \rangle|^2}{\|v\|^4}$. Substituting these into equation 4 produces
$$
\begin{align}
\|u + a_0 v\|^2 &= \|u\|^2 - \frac{\overline{\langle u, v \rangle}\langle u, v \rangle}{\|v\|^2} - \frac{\langle u, v \rangle\overline{\langle u, v \rangle}}{\|v\|^2} + \frac{|\langle u, v \rangle|^2}{\|v\|^4}\|v\|^2 \\
&= \|u\|^2 - 2\frac{|\langle u, v \rangle|^2}{\|v\|^2} + \frac{|\langle u, v \rangle|^2}{\|v\|^2} \\
&= \|u\|^2 - \frac{|\langle u, v \rangle|^2}{\|v\|^2}. \tag{5}
\end{align}
$$
Combining $\|u\|^2 \le \|u + a_0 v\|^2$ with equation 5 yields
$$
\|u\|^2 \le \|u\|^2 - \frac{|\langle u, v \rangle|^2}{\|v\|^2}, \quad \text{whence} \quad -\frac{|\langle u, v \rangle|^2}{\|v\|^2} \ge 0. \tag{6}
$$
Multiplying inequality 6 by $-\|v\|^2 < 0$ gives $|\langle u, v \rangle|^2 \le 0$. Since $|\langle u, v \rangle|^2 \ge 0$, it follows that $|\langle u, v \rangle|^2 = 0$, and therefore $\langle u, v \rangle = 0_{\mathbb{F}}$.
$$\textbf{Q.E.D.}$$