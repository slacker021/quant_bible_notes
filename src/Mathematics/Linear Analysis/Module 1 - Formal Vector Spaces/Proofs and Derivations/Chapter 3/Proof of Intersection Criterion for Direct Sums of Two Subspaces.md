---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with multiplicative identity $1_{\mathbb{F}}$, let $V$ be a vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $U$ and $W$ be subspaces of $V$. Taking $V = \mathbb{F}^2$ [[Proof of Algebraic Properties of Fn|over]] $\mathbb{F}$ with $U = \{(x, 0_{\mathbb{F}}) : x \in \mathbb{F}\}$ and $W = \{(0_{\mathbb{F}}, y) : y \in \mathbb{F}\}$ supplies a non-degenerate witness satisfying all hypotheses simultaneously.

---
# Forward Direction
Assume that $U + W$ is a direct sum. Because $U$ and $W$ [[Proof of the Subspace Criterion|are subspaces]] of $V$, $0_V \in U$ and $0_V \in W$, giving $\{0_V\} \subseteq U \cap W$.

Conversely, let $v \in U \cap W$ be arbitrary. Then $v \in U$ and $v \in W$. Because $W$ [[Proof of the Subspace Criterion|is a subspace of]] $V$, together with Proposition 3 of [[Proof of Elementary Arithmetic Properties of Vector Spaces|arithmetic properties of vector spaces]] yields $-v = (-1_{\mathbb{F}})v \in W$. Writing $0_V$ as the sum of $v \in U$ and $-v \in W$ gives:
$$
\begin{gather}
0_V = v + (-v) \tag{1}
\end{gather}
$$
Because $U + W$ is a direct sum, applying the [[Proof of Zero-Representation Criterion for Direct Sums|zero-representation criterion for direct sums]] to step 1 forces $v = 0_V$. Hence $U \cap W \subseteq \{0_V\}$, establishing $U \cap W = \{0_V\}$.

---
# Converse Direction
Conversely, assume that $U \cap W = \{0_V\}$. To apply [[Proof of Zero-Representation Criterion for Direct Sums|zero-representation criterion for direct sums]], let $u \in U$ and $w \in W$ satisfy:
$$
\begin{gather}
u + w = 0_V \tag{2}
\end{gather}
$$
Adding the unique additive inverse $-w \in V$ to both sides of step 2 yields:
$$
\begin{gather}
u = (u + w) + (-w) = 0_V + (-w) = -w \tag{3}
\end{gather}
$$
Because $W$ [[Proof of the Subspace Criterion|is a subspace]] of $V$ and $w \in W$,  together with Proposition 3 of [[Proof of Elementary Arithmetic Properties of Vector Spaces|vector space arithmetic properties]] implies $-w = (-1_{\mathbb{F}})w \in W$, so step 3 gives $u \in W$. Combining $u \in U$ with $u \in W$ yields $u \in U \cap W = \{0_V\}$, forcing $u = 0_V$. Substituting $u = 0_V$ back into step 2 yields $w = 0_V + w = 0_V$.

Because $u = w = 0_V$ is the unique representation of $0_V$ as a sum of an element of $U$ and an element of $W$, the [[Proof of Zero-Representation Criterion for Direct Sums|zero-representation criterion for direct sums]] establishes that $U + W$ is a direct sum.
$$\textbf{Q.E.D.}$$