---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field, let $V$ be a vector space over $\mathbb{F}$ with unique [[Proof of Uniqueness of Additive Identity and Inverses|additive identity]] $0_V \in V$, let $I$ be a non-empty index set ($I \neq \emptyset$), and let $\{U_\alpha\}_{\alpha \in I}$ be an indexed family of subspaces of $V$. Define the intersection:
$$
\begin{gather}
U := \bigcap_{\alpha \in I} U_\alpha = \{v \in V : v \in U_\alpha \text{ for every } \alpha \in I\} \tag{1}
\end{gather}
$$
Taking $V = \mathbb{F}$ [[Proof of Algebraic Properties of Fn|over]] $\mathbb{F}$, $I = \{1, 2\}$, and $U_1 = U_2 = V$ yields $I \neq \emptyset$ and $U = V$, providing an explicit non-degenerate witness satisfying all hypotheses simultaneously.

$U$ is a subspace of $V$ [[Proof of the Subspace Criterion|if and only if]] it contains $0_V$ and is closed under addition and scalar multiplication: 
1. **Additive Identity:** For each $\alpha \in I$, $U_\alpha$ is a [[Proof of the Subspace Criterion|subspace]] of $V$, gives $0_V \in U_\alpha$. Because $I \neq \emptyset$, the condition $0_V \in U_\alpha$ holds non-vacuously for every $\alpha \in I$. By step 1, $0_V \in U$.
2. **Closure under Addition:** Let $u, w \in U$ be arbitrary. By step 1, both $u \in U_\alpha$ and $w \in U_\alpha$ hold for every $\alpha \in I$. Because each $U_\alpha$ is a [[Proof of the Subspace Criterion|subspace]] of $V$, implies $u + w \in U_\alpha$ for every $\alpha \in I$. By step 1, $u + w \in U$.
3. **Closure under Scalar Multiplication:** Let $a \in \mathbb{F}$ and $u \in U$ be arbitrary. By step 1, $u \in U_\alpha$ holds for every $\alpha \in I$. Because each $U_\alpha$ is a [[Proof of the Subspace Criterion|subspace]] of $V$, implies $au \in U_\alpha$ for every $\alpha \in I$. By step 1, $au \in U$.

Because $U$ satisfies all three conditions of [[Proof of the Subspace Criterion|the subspace criterion]], $U = \bigcap_{\alpha \in I} U_\alpha$ is a subspace of $V$.
$$\textbf{Q.E.D.}$$