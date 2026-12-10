---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be an arbitrary (not necessarily finite-dimensional) inner product space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$ and inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$ inducing the [[Chapter 1 - Inner Products and Norms|norm]] $\|w\| := \sqrt{\langle w, w \rangle}$, and let $u, v \in V$ be orthogonal vectors, meaning $\langle u, v \rangle = 0_{\mathbb{F}}$. Taking $V = \mathbb{F}^2$ [[Proof of Algebraic Properties of Fn|over $\mathbb{F}$]] with the [[Chapter 1 - Inner Products and Norms|Euclidean inner product]], $u = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, and $v = (0_{\mathbb{F}}, 1_{\mathbb{F}})$—where $\langle u, v \rangle = 1_{\mathbb{F}}\overline{0_{\mathbb{F}}} + 0_{\mathbb{F}}\overline{1_{\mathbb{F}}} = 0_{\mathbb{F}}$ and $\|u + v\|^2 = \|(1_{\mathbb{F}}, 1_{\mathbb{F}})\|^2 = 2 = 1 + 1 = \|u\|^2 + \|v\|^2$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($V = \{0_V\}$, $u = 0_V$, or $v = 0_V$)
If $V = \{0_V\}$, then $u = v = 0_V$, and [[Proof of Elementary Properties of the Induced Norm|the elementary properties of the induced norm]] give $\|0_V + 0_V\|^2 = 0 = 0 + 0 = \|0_V\|^2 + \|0_V\|^2$. More generally, if $u = 0_V$ (respectively $v = 0_V$), then $u \perp v$ holds unconditionally by [[Proof of Orthogonality Properties of the Zero Vector|the orthogonality properties of the zero vector]], and $\|0_V\| = 0$ yields $\|0_V + v\|^2 = \|v\|^2 = 0 + \|v\|^2 = \|0_V\|^2 + \|v\|^2$ (respectively $\|u + 0_V\|^2 = \|u\|^2 = \|u\|^2 + 0 = \|u\|^2 + \|0_V\|^2$).

---
### Proof of the Pythagorean Identity
Suppose $u, v \in V$ satisfy $\langle u, v \rangle = 0_{\mathbb{F}}$. Because $\overline{0_{\mathbb{F}}} = 0_{\mathbb{F}}$ (by definition when $\mathbb{F} = \mathbb{R}$, and by [[Proof of Algebraic and Modulus Identities for Complex Conjugation|item 5 of the algebraic and modulus identities for complex conjugation]] when $\mathbb{F} = \mathbb{C}$), [[Chapter 1 - Inner Products and Norms|conjugate symmetry of the inner product]] yields:
$$
\begin{gather}
\langle v, u \rangle = \overline{\langle u, v \rangle} = \overline{0_{\mathbb{F}}} = 0_{\mathbb{F}}. \tag{1}
\end{gather}
$$
Using $\|w\|^2 = \langle w, w \rangle$, expanding $\langle u + v, u + v \rangle$ via [[Chapter 1 - Inner Products and Norms|additivity in the first slot]] and [[Proof of Elementary Algebraic Properties of an Inner Product|additivity in the second slot]] (part (d)), and substituting $\langle u, v \rangle = 0_{\mathbb{F}}$ together with step 1 produces:
$$
\begin{align}
\|u + v\|^2 &= \langle u + v, u + v \rangle \\[2mm]
&= \langle u, u + v \rangle + \langle v, u + v \rangle \\[2mm]
&= \langle u, u \rangle + \langle u, v \rangle + \langle v, u \rangle + \langle v, v \rangle \\[2mm]
&= \|u\|^2 + 0_{\mathbb{F}} + 0_{\mathbb{F}} + \|v\|^2 \\[2mm]
&= \|u\|^2 + \|v\|^2. \tag{2}
\end{align}
$$
Step 2 establishes the Pythagorean identity $\|u + v\|^2 = \|u\|^2 + \|v\|^2$.

---
### Remark on the Converse over $\mathbb{R}$ and $\mathbb{C}$
Before substituting $\langle u, v \rangle = 0_{\mathbb{F}}$, step 2 reads $\|u + v\|^2 = \|u\|^2 + \|v\|^2 + \langle u, v \rangle + \overline{\langle u, v \rangle}$. When $\mathbb{F} = \mathbb{R}$, $\overline{\langle u, v \rangle} = \langle u, v \rangle$, so $\|u + v\|^2 = \|u\|^2 + \|v\|^2$ holds if and only if $2\langle u, v \rangle = 0$, i.e., if and only if $u \perp v$. When $\mathbb{F} = \mathbb{C}$, [[Proof of Algebraic and Modulus Identities for Complex Conjugation|item 1 of the algebraic and modulus identities for complex conjugation]] gives $\langle u, v \rangle + \overline{\langle u, v \rangle} = 2\operatorname{Re}\langle u, v \rangle$, so $\|u + v\|^2 = \|u\|^2 + \|v\|^2$ is equivalent to $\operatorname{Re}\langle u, v \rangle = 0$ rather than orthogonality; for instance, in $V = \mathbb{C}$ with $u = 1$ and $v = i$, $\|1 + i\|^2 = 2 = \|1\|^2 + \|i\|^2$ even though $\langle 1, i \rangle = -i \neq 0_{\mathbb{C}}$.
$$\textbf{Q.E.D.}$$