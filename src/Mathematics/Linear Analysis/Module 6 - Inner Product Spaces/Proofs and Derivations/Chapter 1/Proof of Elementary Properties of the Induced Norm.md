---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), and let $V$ be an arbitrary (not necessarily finite-dimensional) inner product space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$ ([[Chapter 1 - Inner Products and Norms]]). For every $v \in V$, positivity of the inner product ensures that $\langle v, v \rangle$ is real and nonnegative, so the induced norm $\|v\| := \sqrt{\langle v, v \rangle}$ is well-defined as the principal nonnegative square root of $\langle v, v \rangle$ ([[Chapter 1 - Inner Products and Norms]]). Taking $V = \mathbb{C}$ over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with the Euclidean inner product $\langle u, v \rangle := u\overline{v}$, $v = 3 + 4i$, and $\lambda = 2i$—where $\|v\| = \sqrt{25} = 5 \ge 0$ and $\|\lambda v\| = |-8 + 6i| = 10 = |2i| \cdot 5 = |\lambda|\|v\|$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($V = \{0_V\}$)
Suppose first that $V = \{0_V\}$. The sole vector in $V$ is $v = 0_V$, for which definiteness of the inner product yields $\langle 0_V, 0_V \rangle = 0$ and hence $\|0_V\| = \sqrt{0} = 0 \ge 0$. Moreover, for every $\lambda \in \mathbb{F}$, Proposition 2 of [[Proof of Elementary Arithmetic Properties of Vector Spaces]] gives $\lambda 0_V = 0_V$, so $\|\lambda 0_V\| = \|0_V\| = 0 = |\lambda| \cdot 0 = |\lambda|\|0_V\|$.

---
### Nonnegativity, Definiteness, and Absolute Homogeneity
Let $v \in V$ and $\lambda \in \mathbb{F}$ be arbitrary.

1. **Nonnegativity ($\|v\| \ge 0$):** By positivity of the inner product ([[Chapter 1 - Inner Products and Norms]]), $\langle v, v \rangle \in [0, \infty)$. Because the principal square root takes values in $[0, \infty)$, it follows immediately from $\|v\| = \sqrt{\langle v, v \rangle}$ that:
$$
\begin{gather}
\|v\| \ge 0. \tag{1}
\end{gather}
$$
2. **Definiteness ($\|v\| = 0 \iff v = 0_V$):** By definition of the principal square root of a nonnegative real number, $\|v\|^2 = \langle v, v \rangle$, and $\sqrt{\langle v, v \rangle} = 0$ holds if and only if $\langle v, v \rangle = 0$. Combining this with definiteness of the inner product ([[Chapter 1 - Inner Products and Norms]]) yields:
$$
\begin{gather}
\|v\| = 0 \iff \|v\|^2 = 0 \iff \langle v, v \rangle = 0 \iff v = 0_V. \tag{2}
\end{gather}
$$
3. **Absolute Homogeneity ($\|\lambda v\| = |\lambda|\|v\|$):** By item 3 of [[Proof of Algebraic and Modulus Identities for Complex Conjugation]], $\lambda \overline{\lambda} = |\lambda|^2$ holds for $\lambda \in \mathbb{C}$, and when $\lambda \in \mathbb{R}$, $\overline{\lambda} = \lambda$ gives $\lambda \overline{\lambda} = \lambda^2 = |\lambda|^2$ as well. Using $\|w\|^2 = \langle w, w \rangle$, homogeneity in the first slot ([[Chapter 1 - Inner Products and Norms]]), and conjugate homogeneity in the second slot (part (e) of [[Proof of Elementary Algebraic Properties of an Inner Product]]):
$$
\begin{align}
\|\lambda v\|^2 &= \langle \lambda v, \lambda v \rangle \\[2mm]
&= \lambda \langle v, \lambda v \rangle \\[2mm]
&= \lambda \overline{\lambda} \langle v, v \rangle \\[2mm]
&= |\lambda|^2 \|v\|^2 = \big(|\lambda|\|v\|\big)^2. \tag{3}
\end{align}
$$
   By step 1, $\|\lambda v\| \ge 0$ and $\|v\| \ge 0$, and $|\lambda| \ge 0$, so $|\lambda|\|v\| \ge 0$. Taking the unique nonnegative real square root of both sides of step 3 yields:
$$
\begin{gather}
\|\lambda v\| = |\lambda|\|v\|. \tag{4}
\end{gather}
$$
Steps 1, 2, and 4 establish all three elementary properties of the induced norm.
$$\textbf{Q.E.D.}$$