---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be an arbitrary (not necessarily finite-dimensional) vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, let $U$ be a subspace of $V$, and let $v, w \in V$ be arbitrary vectors. Recall from [[Chapter 5 - Products and Quotients of Vector Spaces|the definition of translates]] that $v + U = \{v + u : u \in U\}$ and $w + U = \{w + u : u \in U\}$. Taking $V = \mathbb{F}^2$ as a [[Proof of Algebraic Properties of Fn|vector space]] over $\mathbb{F}$, $U = \{(x, (1_{\mathbb{F}} + 1_{\mathbb{F}})x) : x \in \mathbb{F}\}$ (a [[Proof of the Subspace Criterion|subspace]] of $V$), $v = (1_{\mathbb{F}}, 1_{\mathbb{F}} + 1_{\mathbb{F}})$, and $w = (0_{\mathbb{F}}, 0_{\mathbb{F}})$—where $v - w \in U$ and $v + U = w + U = U$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($U = \{0_V\}$ and $U = V$)
1. **Zero Subspace ($U = \{0_V\}$):** Here $v + \{0_V\} = \{v\}$ and $w + \{0_V\} = \{w\}$. Consequently, $v - w \in \{0_V\}$ holds if and only if $v = w$, which holds if and only if $\{v\} = \{w\}$, which holds if and only if $\{v\} \cap \{w\} \neq \emptyset$.
2. **Full Ambient Space ($U = V$):** Here $v - w \in V$ holds automatically; simultaneously, for any $y \in V$, $y = v + (y - v) \in v + V$ and $y = w + (y - w) \in w + V$, so $v + V = V = w + V$, and $(v + V) \cap (w + V) = V \neq \emptyset$ because $0_V \in V$.

---
### Cyclic Equivalence Proof
Establish the three-way equivalence via the cycle $(1) \implies (2) \implies (3) \implies (1)$, where:
$$
\begin{gather}
(1)\; v - w \in U, \qquad (2)\; v + U = w + U, \qquad (3)\; (v + U) \cap (w + U) \neq \emptyset \tag{1}
\end{gather}
$$

1. **Implication $(1) \implies (2)$:** Assume that $v - w \in U$. Let $z \in v + U$ be arbitrary, so $z = v + u$ for some $u \in U$. Because $U$ is a subspace of $V$ containing both $v - w$ and $u$, the [[Proof of the Subspace Criterion|subspace criterion]] gives $(v - w) + u \in U$. Applying associativity, commutativity, and the additive inverse and identity axioms in $V$ yields:
$$
\begin{gather}
z = v + u = (w + (v - w)) + u = w + ((v - w) + u) \in w + U \tag{2}
\end{gather}
$$
   Step 2 proves $v + U \subseteq w + U$. Next, because $(v - w) + (w - v) = 0_V$ and $v - w \in U$, [[Proof of Uniqueness of Additive Identity and Inverses|uniqueness of additive inverses]], [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties]], and [[Proof of the Subspace Criterion|scalar closure]] in $U$ give $w - v = -(v - w) = (-1_{\mathbb{F}})(v - w) \in U$. Interchanging the roles of $v$ and $w$ in step 2 therefore yields $w + U \subseteq v + U$, forcing $v + U = w + U$.
2. **Implication $(2) \implies (3)$:** Assume that $v + U = w + U$. Because $U$ is a subspace of $V$, the [[Proof of the Subspace Criterion|subspace criterion]] guarantees $0_V \in U$. Hence $v = v + 0_V \in v + U = w + U$, placing $v \in (v + U) \cap (w + U)$ and proving $(v + U) \cap (w + U) \neq \emptyset$.
3. **Implication $(3) \implies (1)$:** Assume that $(v + U) \cap (w + U) \neq \emptyset$, and choose a vector $z \in (v + U) \cap (w + U)$. By definition of $v + U$ and $w + U$, there exist $u_1, u_2 \in U$ such that:
$$
\begin{gather}
v + u_1 = z = w + u_2 \tag{3}
\end{gather}
$$
   Adding $-w$ and $-u_1$ to step 3 and applying associativity, commutativity, and the additive identity and inverse axioms in $V$ yields:
$$
\begin{gather}
v - w = (v + u_1) + (-w) + (-u_1) = (w + u_2) + (-w) + (-u_1) = u_2 + (-u_1) \tag{4}
\end{gather}
$$
   Because $u_1, u_2 \in U$ and $U$ is a subspace of $V$, [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties]] ($-u_1 = (-1_{\mathbb{F}})u_1$) and the [[Proof of the Subspace Criterion|subspace criterion]] guarantee $-u_1 \in U$ and hence $u_2 + (-u_1) \in U$. Step 4 therefore forces $v - w \in U$.

Combining the three implications closes the cycle for the conditions in step 1 and completes the proof.
$$\textbf{Q.E.D.}$$
