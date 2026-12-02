---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be an arbitrary (not necessarily finite-dimensional) inner product space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$ inducing the norm $\|\cdot\|$ ([[Chapter 1 - Inner Products and Norms]]), and let $u, v \in V$ with $v \neq 0_V$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with the Euclidean inner product ([[Chapter 1 - Inner Products and Norms]]), $u = (1_{\mathbb{F}}, 1_{\mathbb{F}})$, and $v = (1_{\mathbb{F}}, 0_{\mathbb{F}}) \neq (0_{\mathbb{F}}, 0_{\mathbb{F}})$—where $\|v\|^2 = 1$, $c = \langle u, v \rangle / \|v\|^2 = 1_{\mathbb{F}}$, $w = u - cv = (0_{\mathbb{F}}, 1_{\mathbb{F}})$, and $\langle w, v \rangle = 0_{\mathbb{F}}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases
Because the hypothesis requires $v \neq 0_V$, the ambient space $V$ is necessarily nonzero; in the degenerate space $\{0_V\}$, the theorem holds vacuously. For any nonzero inner product space $V$ and fixed $v \in V \setminus \{0_V\}$, two boundary configurations for $u$ arise:
- If $u = 0_V$, then $\langle 0_V, v \rangle = 0_{\mathbb{F}}$ by part (b) of [[Proof of Elementary Algebraic Properties of an Inner Product]], so $c = 0_{\mathbb{F}}$ and $w = 0_V - 0_{\mathbb{F}}v = 0_V$ (by Proposition 1 of [[Proof of Elementary Arithmetic Properties of Vector Spaces]]), yielding $0_V = 0_{\mathbb{F}}v + 0_V$ and $\langle 0_V, v \rangle = 0_{\mathbb{F}}$ ([[Proof of Orthogonality Properties of the Zero Vector]]).
- If $u = \alpha v$ for some $\alpha \in \mathbb{F}$, then homogeneity in the first slot gives $\langle \alpha v, v \rangle = \alpha \langle v, v \rangle = \alpha \|v\|^2$, so $c = \alpha$ and $w = \alpha v - \alpha v = 0_V$, again yielding $u = cv + w$ with $\langle w, v \rangle = 0_{\mathbb{F}}$.

---
### Existence of the Orthogonal Decomposition
Because $v \neq 0_V$, [[Proof of Elementary Properties of the Induced Norm]] ensures $\|v\| > 0$, whence $\|v\|^2 = \langle v, v \rangle > 0$ (in particular, $\|v\|^2 \neq 0_{\mathbb{F}}$). Consequently, the scalar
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
where the identity $-(cv) = (-c)v$ holds by Proposition 3 of [[Proof of Elementary Arithmetic Properties of Vector Spaces]].

1. **Additive Decomposition ($u = cv + w$):** Adding $cv$ on the left to step 2 and applying commutativity and associativity of addition, the additive inverse axiom, and the additive identity axiom in $V$ ([[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]]) yields:
$$
\begin{gather}
cv + w = cv + \big(u + (-(cv))\big) = u + \big(cv + (-(cv))\big) = u + 0_V = u. \tag{3}
\end{gather}
$$
2. **Orthogonality ($\langle w, v \rangle = 0_{\mathbb{F}}$):** Applying step 2, additivity and homogeneity in the first slot of the inner product ([[Chapter 1 - Inner Products and Norms]]), $\langle v, v \rangle = \|v\|^2$, and step 1 gives:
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
Suppose $c' \in \mathbb{F}$ and $w' \in V$ also satisfy $u = c'v + w'$ and $\langle w', v \rangle = 0_{\mathbb{F}}$. Taking the inner product with $v$ in the second slot and applying additivity and homogeneity in the first slot ([[Chapter 1 - Inner Products and Norms]]) yields:
$$
\begin{gather}
\langle u, v \rangle = \langle c'v + w', v \rangle = c'\langle v, v \rangle + \langle w', v \rangle = c'\|v\|^2 + 0_{\mathbb{F}} = c'\|v\|^2. \tag{5}
\end{gather}
$$
Because $\|v\|^2 \neq 0_{\mathbb{F}}$, dividing both sides of step 5 by $\|v\|^2$ forces $c' = \langle u, v \rangle / \|v\|^2 = c$. Substituting $c' = c$ into $u = c'v + w'$ gives $cv + w' = u$, and adding $-(cv)$ to both sides forces $w' = u - cv = w$ by uniqueness of additive inverses ([[Proof of Uniqueness of Additive Identity and Inverses]]). Therefore the pair $(c, w)$ satisfying $u = cv + w$ and $w \perp v$ is unique.
$$\textbf{Q.E.D.}$$