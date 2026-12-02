---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), and let $V$ be an arbitrary (not necessarily finite-dimensional) inner product space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$ ([[Chapter 1 - Inner Products and Norms]]). Recall that two vectors $u, v \in V$ are *orthogonal*, denoted $u \perp v$, if $\langle u, v \rangle = 0_{\mathbb{F}}$ ([[Chapter 1 - Inner Products and Norms]]). Taking $V = \mathbb{F}$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with the Euclidean inner product $\langle x, y \rangle := x\overline{y}$ and $v = 1_{\mathbb{F}}$—where $\langle 0_{\mathbb{F}}, 1_{\mathbb{F}} \rangle = 0_{\mathbb{F}}$ (so $0_{\mathbb{F}} \perp 1_{\mathbb{F}}$) while $\langle 1_{\mathbb{F}}, 1_{\mathbb{F}} \rangle = 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$ (so $1_{\mathbb{F}} \not\perp 1_{\mathbb{F}}$)—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($V = \{0_V\}$)
Suppose first that $V = \{0_V\}$. Every vector $v \in V$ equals $0_V$, and definiteness of the inner product gives $\langle 0_V, 0_V \rangle = 0_{\mathbb{F}}$ ([[Chapter 1 - Inner Products and Norms]]). Thus $0_V \perp v$ holds for all $v \in V$, and the unique vector $v \in V$ satisfying $\langle v, v \rangle = 0_{\mathbb{F}}$ is $v = 0_V$.

---
### Orthogonality of $0_V$ to Every Vector (Part (a))
Let $v \in V$ be arbitrary. By part (b) of [[Proof of Elementary Algebraic Properties of an Inner Product]]:
$$
\begin{gather}
\langle 0_V, v \rangle = 0_{\mathbb{F}}. \tag{1}
\end{gather}
$$
By definition of orthogonality ([[Chapter 1 - Inner Products and Norms]]), step 1 states precisely that $0_V \perp v$. Likewise, part (c) of [[Proof of Elementary Algebraic Properties of an Inner Product]] yields $\langle v, 0_V \rangle = 0_{\mathbb{F}}$, so $v \perp 0_V$ holds as well.

---
### Self-Orthogonality Characterization of $0_V$ (Part (b))
Let $v \in V$ be arbitrary. By definition of orthogonality, $v$ is orthogonal to itself ($v \perp v$) if and only if $\langle v, v \rangle = 0_{\mathbb{F}}$. By the definiteness axiom of an inner product ([[Chapter 1 - Inner Products and Norms]]):
$$
\begin{gather}
\langle v, v \rangle = 0_{\mathbb{F}} \iff v = 0_V. \tag{2}
\end{gather}
$$
Step 2 shows that $0_V$ is orthogonal to itself (agreeing with step 1 at $v = 0_V$) and that any vector $v \in V$ satisfying $v \perp v$ must equal $0_V$. Therefore $0_V$ is the unique vector in $V$ orthogonal to itself.
$$\textbf{Q.E.D.}$$