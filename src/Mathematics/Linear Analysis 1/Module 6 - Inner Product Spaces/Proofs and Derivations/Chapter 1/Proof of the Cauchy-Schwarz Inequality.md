---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ be an arbitrary (not necessarily finite-dimensional) inner product space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V$, inner product $\langle \cdot, \cdot \rangle$, and [[Chapter 1 - Inner Products and Norms|induced norm]] $\|x\| := \sqrt{\langle x, x \rangle}$. Taking $V = \mathbb{F}^2$ as a [[Proof of Algebraic Properties of Fn|coordinate space]] with the [[Chapter 1 - Inner Products and Norms|Euclidean inner product]], $u = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, and $v = (1_{\mathbb{F}}, 1_{\mathbb{F}})$ yields $|\langle u, v \rangle| = 1 < \sqrt{2} = \|u\|\|v\|$, while $u = (1_{\mathbb{F}}, 0_{\mathbb{F}})$ and $v = (2\cdot 1_{\mathbb{F}}, 0_{\mathbb{F}})$ yield $|\langle u, v \rangle| = 2 = \|u\|\|v\|$; this supplies an explicit **Non-Vacuity Witness** satisfying all hypotheses.

---
### Case 1 ($v = 0_V$, Including the Zero Space $V = \{0_V\}$)
Suppose $v = 0_V$ (which encompasses the boundary case $V = \{0_V\}$). By [[Chapter 1 - Inner Products and Norms|linearity in the first slot and conjugate symmetry]] of the inner product and [[Proof of Algebraic and Modulus Identities for Complex Conjugation|conjugation properties]], one has $\langle 0_V, u \rangle = \langle 0_{\mathbb{F}} 0_V, u \rangle = 0_{\mathbb{F}} \langle 0_V, u \rangle = 0_{\mathbb{F}}$, and hence
$$
\langle u, 0_V \rangle = \overline{\langle 0_V, u \rangle} = \overline{0_{\mathbb{F}}} = 0_{\mathbb{F}}, \qquad \|0_V\| = \sqrt{\langle 0_V, 0_V \rangle} = 0. \tag{1}
$$
Consequently, $|\langle u, v \rangle| = 0 = \|u\| \cdot 0 = \|u\|\|v\|$, so the Cauchy–Schwarz inequality holds with equality. Moreover, $v = 0_V = 0_{\mathbb{F}} u$ is a scalar multiple of $u$, so the equality condition holds in this case as well.

---
### Case 2 ($v \neq 0_V$)
Assume $v \neq 0_V$. By [[Chapter 1 - Inner Products and Norms|positivity and definiteness]] of the inner product, $\langle v, v \rangle > 0$, and thus $\|v\|^2 = \langle v, v \rangle > 0$. Applying [[Proof of One-Dimensional Orthogonal Decomposition|one-dimensional orthogonal decomposition]] to $u$ and $v$ yields a scalar $c := \frac{\langle u, v \rangle}{\|v\|^2} \in \mathbb{F}$ and a vector $w := u - cv \in V$ such that
$$
u = cv + w \quad \text{and} \quad \langle w, v \rangle = 0_{\mathbb{F}}. \tag{2}
$$
By [[Chapter 1 - Inner Products and Norms|conjugate symmetry and homogeneity in the first slot]],
$$
\langle w, cv \rangle = \overline{\langle cv, w \rangle} = \overline{c \langle v, w \rangle} = \overline{c} \overline{\langle v, w \rangle} = \overline{c}\langle w, v \rangle = 0_{\mathbb{F}},
$$
so $cv$ and $w$ are orthogonal. Applying the [[Proof of the Pythagorean Theorem in Inner Product Spaces|Pythagorean theorem in inner product spaces]] to the orthogonal vectors $cv$ and $w$ gives
$$
\|u\|^2 = \|cv + w\|^2 = \|cv\|^2 + \|w\|^2. \tag{3}
$$
Using homogeneity in the first slot, conjugate homogeneity in the second slot, and the [[Proof of Algebraic and Modulus Identities for Complex Conjugation|modulus-square identity]] $|c|^2 = c\overline{c}$, one computes
$$
\|cv\|^2 = \langle cv, cv \rangle = c\overline{c}\langle v, v \rangle = |c|^2\|v\|^2 = \frac{|\langle u, v \rangle|^2}{\|v\|^4}\|v\|^2 = \frac{|\langle u, v \rangle|^2}{\|v\|^2}. \tag{4}
$$
Substituting equation 4 into equation 3 and using $\|w\|^2 = \langle w, w \rangle \ge 0$ produces
$$
\|u\|^2 = \frac{|\langle u, v \rangle|^2}{\|v\|^2} + \|w\|^2 \ge \frac{|\langle u, v \rangle|^2}{\|v\|^2}. \tag{5}
$$
Multiplying inequality 5 by $\|v\|^2 > 0$ yields $|\langle u, v \rangle|^2 \le \|u\|^2\|v\|^2$. Because $|\langle u, v \rangle| \ge 0$ and $\|u\|\|v\| \ge 0$, taking nonnegative square roots preserves the order relation and gives
$$
|\langle u, v \rangle| \le \|u\|\|v\|. \tag{6}
$$

---
### Equality Characterization (for $v \neq 0_V$)
Suppose $v \neq 0_V$. Equality holds in inequality 6 if and only if $|\langle u, v \rangle|^2 = \|u\|^2\|v\|^2$, which by division by $\|v\|^2 > 0$ holds if and only if equality holds in inequality 5. By equation 5, equality holds if and only if $\|w\|^2 = 0$. By [[Chapter 1 - Inner Products and Norms|definiteness of the inner product]], $\|w\|^2 = \langle w, w \rangle = 0$ if and only if $w = 0_V$, which by equation 2 is equivalent to $u = cv$.

Thus, if $|\langle u, v \rangle| = \|u\|\|v\|$, then $u = cv$ is a scalar multiple of $v$. Conversely, suppose one of $u, v$ is a scalar multiple of the other. If $u = \lambda v$ for some $\lambda \in \mathbb{F}$, then homogeneity in the first slot and the norm scaling calculation analogous to equation 4 yield
$$
|\langle u, v \rangle| = |\langle \lambda v, v \rangle| = |\lambda|\langle v, v \rangle = |\lambda|\|v\|^2 = \|\lambda v\|\|v\| = \|u\|\|v\|.
$$
If instead $v = \lambda u$ for some $\lambda \in \mathbb{F}$, then $v \neq 0_V$ forces $\lambda \neq 0_{\mathbb{F}}$ (otherwise $v = 0_{\mathbb{F}} u = 0_V$ by [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary vector space arithmetic]]), so $u = \lambda^{-1}v$ reduces to the preceding case. Hence, for all $u, v \in V$, $|\langle u, v \rangle| \le \|u\|\|v\|$, with equality if and only if one of $u, v$ is a scalar multiple of the other.
$$\textbf{Q.E.D.}$$