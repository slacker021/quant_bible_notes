---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), and let $V$ be an arbitrary (not necessarily finite-dimensional) inner product space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$ ([[Chapter 1 - Inner Products and Norms]]). For $\lambda \in \mathbb{F}$, let $\overline{\lambda}$ denote the complex conjugate of $\lambda$ when $\mathbb{F} = \mathbb{C}$ and $\overline{\lambda} := \lambda$ when $\mathbb{F} = \mathbb{R}$ ([[Proof of Algebraic and Modulus Identities for Complex Conjugation]]). Taking $V = \mathbb{F}$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) equipped with the Euclidean inner product $\langle x, y \rangle := x\overline{y}$ ([[Chapter 1 - Inner Products and Norms]]), together with $u = 1_{\mathbb{F}}$, $v = 1_{\mathbb{F}}$, $w = 1_{\mathbb{F}}$, and $\lambda = 1_{\mathbb{F}} + 1_{\mathbb{F}}$—where $\langle u, v + w \rangle = 1_{\mathbb{F}}\overline{(1_{\mathbb{F}} + 1_{\mathbb{F}})} = 1_{\mathbb{F}} + 1_{\mathbb{F}} = \langle u, v \rangle + \langle u, w \rangle$ and $\langle 0_{\mathbb{F}}, v \rangle = 0_{\mathbb{F}}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($V = \{0_V\}$)
Consider first the zero-dimensional boundary case $V = \{0_V\}$. Every vector in $V$ equals $0_V$, and definiteness of the inner product forces $\langle 0_V, 0_V \rangle = 0_{\mathbb{F}}$ ([[Chapter 1 - Inner Products and Norms]]). Consequently, for the sole vector $v = 0_V \in V$, the map $u \mapsto \langle u, 0_V \rangle$ is the zero functional in $\mathcal{L}(V, \mathbb{F})$, both $\langle 0_V, v \rangle = 0_{\mathbb{F}}$ and $\langle v, 0_V \rangle = 0_{\mathbb{F}}$ hold, and $\langle 0_V, 0_V + 0_V \rangle = 0_{\mathbb{F}} = 0_{\mathbb{F}} + 0_{\mathbb{F}}$ as well as $\langle 0_V, \lambda 0_V \rangle = 0_{\mathbb{F}} = \overline{\lambda}0_{\mathbb{F}}$ hold identically for every $\lambda \in \mathbb{F}$.

---
### Linearity and Zero Identities in the First and Second Slots (Parts (a)–(c))
1. **Linearity in the First Slot (Part (a)):** Fix $v \in V$ and define $\varphi_v : V \to \mathbb{F}$ by $\varphi_v(u) := \langle u, v \rangle$ for all $u \in V$. For arbitrary $u_1, u_2 \in V$ and $\lambda \in \mathbb{F}$, additivity and homogeneity in the first slot of $\langle \cdot, \cdot \rangle$ ([[Chapter 1 - Inner Products and Norms]]) give:
$$
\begin{align}
\varphi_v(u_1 + u_2) &= \langle u_1 + u_2, v \rangle = \langle u_1, v \rangle + \langle u_2, v \rangle = \varphi_v(u_1) + \varphi_v(u_2), \tag{1} \\[2mm]
\varphi_v(\lambda u_1) &= \langle \lambda u_1, v \rangle = \lambda \langle u_1, v \rangle = \lambda \varphi_v(u_1). \tag{2}
\end{align}
$$
   Steps 1 and 2 verify additivity and homogeneity of $\varphi_v$, proving $\varphi_v \in \mathcal{L}(V, \mathbb{F})$ ([[Chapter 1 - Vector Space of Linear Maps]]).
2. **Zero in the First Slot (Part (b)):** Fix $v \in V$. By part (a), $\varphi_v \in \mathcal{L}(V, \mathbb{F})$. Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] guarantees that every linear map sends the additive identity of its domain to the additive identity of its codomain, yielding:
$$
\begin{gather}
\langle 0_V, v \rangle = \varphi_v(0_V) = 0_{\mathbb{F}}. \tag{3}
\end{gather}
$$
3. **Zero in the Second Slot (Part (c)):** Fix $v \in V$. Note that $\overline{0_{\mathbb{F}}} = 0_{\mathbb{F}}$ holds in $\mathbb{R}$ by definition ($\overline{x} := x$ for $x \in \mathbb{R}$) and in $\mathbb{C}$ by item 5 of [[Proof of Algebraic and Modulus Identities for Complex Conjugation]] because $0_{\mathbb{C}} \in \mathbb{R}$. Applying conjugate symmetry of the inner product ([[Chapter 1 - Inner Products and Norms]]) and step 3 yields:
$$
\begin{gather}
\langle v, 0_V \rangle = \overline{\langle 0_V, v \rangle} = \overline{0_{\mathbb{F}}} = 0_{\mathbb{F}}. \tag{4}
\end{gather}
$$

---
### Additivity and Conjugate Homogeneity in the Second Slot (Parts (d)–(e))
4. **Additivity in the Second Slot (Part (d)):** Let $u, v, w \in V$ be arbitrary. Conjugation is additive on $\mathbb{F}$ (by item 4 of [[Proof of Algebraic and Modulus Identities for Complex Conjugation]] when $\mathbb{F} = \mathbb{C}$, and by definition when $\mathbb{F} = \mathbb{R}$). Applying conjugate symmetry twice together with additivity in the first slot yields:
$$
\begin{align}
\langle u, v + w \rangle &= \overline{\langle v + w, u \rangle} \\[2mm]
&= \overline{\langle v, u \rangle + \langle w, u \rangle} \\[2mm]
&= \overline{\langle v, u \rangle} + \overline{\langle w, u \rangle} \\[2mm]
&= \langle u, v \rangle + \langle u, w \rangle. \tag{5}
\end{align}
$$
5. **Conjugate Homogeneity in the Second Slot (Part (e)):** Let $\lambda \in \mathbb{F}$ and $u, v \in V$ be arbitrary. Conjugation is multiplicative on $\mathbb{F}$ (by item 4 of [[Proof of Algebraic and Modulus Identities for Complex Conjugation]] when $\mathbb{F} = \mathbb{C}$, and by definition when $\mathbb{F} = \mathbb{R}$). Applying conjugate symmetry twice together with homogeneity in the first slot yields:
$$
\begin{align}
\langle u, \lambda v \rangle &= \overline{\langle \lambda v, u \rangle} \\[2mm]
&= \overline{\lambda \langle v, u \rangle} \\[2mm]
&= \overline{\lambda}\,\overline{\langle v, u \rangle} \\[2mm]
&= \overline{\lambda}\langle u, v \rangle. \tag{6}
\end{align}
$$
Steps 1–6 establish all five elementary algebraic properties of an inner product.
$$\textbf{Q.E.D.}$$