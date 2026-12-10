---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be an arbitrary (not necessarily finite-dimensional) inner product space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$ and inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$ [[Chapter 1 - Inner Products and Norms|inducing the norm]] $\|\cdot\|$, and let $u, v \in V$ with $v \neq 0_V$. Taking [[Proof of Algebraic Properties of Fn|the coordinate space]] $V = \mathbb{F}^2$ over $\mathbb{F}$ with the [[Chapter 1 - Inner Products and Norms|Euclidean inner product]], $u = (1_{\mathbb{F}}, 1_{\mathbb{F}})$, and $v = (1_{\mathbb{F}}, 0_{\mathbb{F}}) \neq (0_{\mathbb{F}}, 0_{\mathbb{F}})$—where $\|v\|^2 = 1$, $c = \langle u, v \rangle / \|v\|^2 = 1_{\mathbb{F}}$, $w = u - cv = (0_{\mathbb{F}}, 1_{\mathbb{F}})$, and $\langle w, v \rangle = 0_{\mathbb{F}}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases
Because the hypothesis requires $v \neq 0_V$, the ambient space $V$ is necessarily nonzero; in the degenerate space $\{0_V\}$, the theorem holds vacuously. For any nonzero inner product space $V$ and fixed $v \in V \setminus \{0_V\}$, two boundary configurations for $u$ arise:
- If $u = 0_V$, then $\langle 0_V, v \rangle = 0_{\mathbb{F}}$ by [[Proof of Elementary Algebraic Properties of an Inner Product|part (b) of the inner product's algebraic properties]], so $c = 0_{\mathbb{F}}$ and $w = 0_V - 0_{\mathbb{F}}v = 0_V$ by [[Proof of Elementary Arithmetic Properties of Vector Spaces|scalar-zero multiplication]], yielding $0_V = 0_{\mathbb{F}}v + 0_V$ and [[Proof of Orthogonality Properties of the Zero Vector|orthogonality of the zero vector]] ($\langle 0_V, v \rangle = 0_{\mathbb{F}}$).
- If $u = \alpha v$ for some $\alpha \in \mathbb{F}$, then homogeneity in the first slot gives $\langle \alpha v, v \rangle = \alpha \langle v, v \rangle = \alpha \|v\|^2$, so $c = \alpha$ and $w = \alpha v - \alpha v = 0_V$, again yielding $u = cv + w$ with $\langle w, v \rangle = 0_{\mathbb{F}}$.

---
### Existence of the Orthogonal Decomposition
Because $v \neq 0_V$, [[Proof of Elementary Properties of the Induced Norm|positive-definiteness of the induced norm]] ensures $\|v\| > 0$, whence $\|v\|^2 = \langle v, v \rangle > 0$ (in particular, $\|v\|^2 \neq 0_{\mathbb{F}}$). Consequently, the scalar
$$
\begin{gather}
c := \frac{\langle u, v \rangle}{\|v\|^2} \in \mathbb{F} \tag{1}
\end{gather}
$$
is well-defined. Define the residual vector
$$
\begin{gather}
w := u - cv = u + (-c)v \in V, \tag{2}
\end{gather}
$$
where the identity $-(cv) = (-c)v$ holds by [[Proof of Elementary Arithmetic Properties of Vector Spaces|vector space arithmetic]].

1. **Additive Decomposition ($u = cv + w$):** Adding $cv$ on the left to step 2 and applying [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties|the vector space axioms]] (commutativity and associativity of addition, additive inverses, and additive identity) in $V$ yields:
$$
\begin{gather}
cv + w = cv + \big(u + (-(cv))\big) = u + \big(cv + (-(cv))\big) = u + 0_V = u. \tag{3}
\end{gather}
$$
2. **Orthogonality ($\langle w, v \rangle = 0_{\mathbb{F}}$):** Applying step 2, [[Chapter 1 - Inner Products and Norms|additivity and homogeneity in the first slot]] of the inner product, $\langle v, v \rangle = \|v\|^2$, and step 1 gives:
$$
\begin{align}
\langle w, v \rangle &= \langle u + (-c)v, v \rangle \\[2mm]
&= \langle u, v \rangle + (-c)\langle v, v \rangle \\[2mm]
&= \langle u, v \rangle - \frac{\langle u, v \rangle}{\|v\|^2}\,\|v\|^2 \\[2mm]
&= \langle u, v \rangle - \langle u, v \rangle = 0_{\mathbb{F}}. \tag{4}
\end{align}
$$
Steps 3 and 4 verify that $u = cv + w$ and $\langle w, v \rangle = 0_{\mathbb{F}}$.

---
### Uniqueness of $(c, w)$
Suppose $c' \in \mathbb{F}$ and $w' \in V$ also satisfy $u = c'v + w'$ and $\langle w', v \rangle = 0_{\mathbb{F}}$. Taking the inner product with $v$ in the second slot and applying [[Chapter 1 - Inner Products and Norms|additivity and homogeneity in the first slot]] yields:
$$
\begin{gather}
\langle u, v \rangle = \langle c'v + w', v \rangle = c'\langle v, v \rangle + \langle w', v \rangle = c'\|v\|^2 + 0_{\mathbb{F}} = c'\|v\|^2. \tag{5}
\end{gather}
$$
Because $\|v\|^2 \neq 0_{\mathbb{F}}$, dividing both sides of step 5 by $\|v\|^2$ forces $c' = \langle u, v \rangle / \|v\|^2 = c$. Substituting $c' = c$ into $u = c'v + w'$ gives $cv + w' = u$, and adding $-(cv)$ to both sides forces $w' = u - cv = w$ by [[Proof of Uniqueness of Additive Identity and Inverses|uniqueness of additive inverses]]. Therefore the pair $(c, w)$ satisfying $u = cv + w$ and $w \perp v$ is unique.
$$\textbf{Q.E.D.}$$