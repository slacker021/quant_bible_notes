---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field, and let $V$ be a vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$. Let $U, W, V_1, V_2, V_3$ denote subspaces of $V$. Taking $V = \mathbb{F}$ [[Proof of Algebraic Properties of Fn|over]] $\mathbb{F}$ with subspaces equal to $\mathbb{F}$ or $\{0_{\mathbb{F}}\}$ confirms that the hypotheses of all five propositions are satisfied non-vacuously.

---
# Proposition 1
First let $v \in U + U$ be arbitrary. By definition of subspace addition, there exist $u_1, u_2 \in U$ such that $v = u_1 + u_2$. Because $U$ is a subspace of $V$, [[Proof of the Subspace Criterion|the subspace criterion]] guarantees closure under addition in $U$, so $v = u_1 + u_2 \in U$, proving $U + U \subseteq U$.

Conversely, let $u \in U$ be arbitrary. Because $U$ is a subspace of $V$, [[Proof of the Subspace Criterion|the subspace criterion]] yields $0_V \in U$. Writing $u = u + 0_V$ exhibits $u$ as a sum of two elements of $U$, so $u \in U + U$, proving $U \subseteq U + U$. Combining both inclusions establishes $U + U = U$.

---
# Proposition 2
Let $v \in U + W$ be arbitrary. By definition of subspace addition, there exist $u \in U$ and $w \in W$ such that $v = u + w$. By commutativity of vector addition in $V$:
$$
\begin{gather}
v = u + w = w + u \in W + U \tag{1}
\end{gather}
$$
Step 1 proves $U + W \subseteq W + U$. Exchanging the roles of $U$ and $W$ yields the reverse inclusion $W + U \subseteq U + W$, whence $U + W = W + U$.

---
# Proposition 3
Because the [[Proof that Sum of Subspaces is the Smallest Containing Subspace|sum of subspaces is the smallest containing subspace]], both $V_1 + V_2$ and $V_2 + V_3$ are subspaces of $V$, so $(V_1 + V_2) + V_3$ and $V_1 + (V_2 + V_3)$ are well-defined subspace sums.

Let $x \in (V_1 + V_2) + V_3$ be arbitrary. Then $x = y + v_3$ for some $y \in V_1 + V_2$ and $v_3 \in V_3$, where $y = v_1 + v_2$ for some $v_1 \in V_1$ and $v_2 \in V_2$. By associativity of vector addition in $V$:
$$
\begin{gather}
x = (v_1 + v_2) + v_3 = v_1 + (v_2 + v_3) \tag{2}
\end{gather}
$$
Because $v_1 \in V_1$ and $v_2 + v_3 \in V_2 + V_3$, step 2 gives $x \in V_1 + (V_2 + V_3)$, proving $(V_1 + V_2) + V_3 \subseteq V_1 + (V_2 + V_3)$.

Conversely, let $x \in V_1 + (V_2 + V_3)$ be arbitrary. Then $x = v_1 + z$ for some $v_1 \in V_1$ and $z = v_2 + v_3 \in V_2 + V_3$ with $v_2 \in V_2$ and $v_3 \in V_3$. By associativity of vector addition in $V$:
$$
\begin{gather}
x = v_1 + (v_2 + v_3) = (v_1 + v_2) + v_3 \tag{3}
\end{gather}
$$
Because $v_1 + v_2 \in V_1 + V_2$ and $v_3 \in V_3$, step 3 gives $x \in (V_1 + V_2) + V_3$, proving $V_1 + (V_2 + V_3) \subseteq (V_1 + V_2) + V_3$. Combining both inclusions establishes $(V_1 + V_2) + V_3 = V_1 + (V_2 + V_3)$.

---
# Proposition 4
The singleton $\{0_V\}$ is a [[Proof of the Subspace Criterion|subspace]] of $V$, because $0_V \in \{0_V\}$, $0_V + 0_V = 0_V \in \{0_V\}$, and Proposition 2 of [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]] yields $a 0_V = 0_V \in \{0_V\}$ for every $a \in \mathbb{F}$.

For any subspace $U$ of $V$, every element of $U + \{0_V\}$ has the form $u + 0_V = u \in U$ for some $u \in U$, giving $U + \{0_V\} \subseteq U$. Conversely, every $u \in U$ satisfies $u = u + 0_V \in U + \{0_V\}$, giving $U \subseteq U + \{0_V\}$. Thus $U + \{0_V\} = U$, and Proposition 2 yields $\{0_V\} + U = U + \{0_V\} = U$.

To prove uniqueness, suppose $Z$ is any subspace of $V$ satisfying $U + Z = U$ for every subspace $U$ of $V$. Applying this identity to $U = \{0_V\}$ and invoking the identity property of $\{0_V\}$ established above yields:
$$
\begin{gather}
Z = \{0_V\} + Z = \{0_V\} \tag{4}
\end{gather}
$$
Step 4 establishes that $\{0_V\}$ is the unique additive identity for subspace addition on $V$.

---
# Proposition 5
### Forward Direction
Assume that $U + W = \{0_V\}$. Because the [[Proof that Sum of Subspaces is the Smallest Containing Subspace|sum of subspaces is the smallest containing subspace]], $U \subseteq U + W = \{0_V\}$ and $W \subseteq U + W = \{0_V\}$. Because $U$ and $W$ [[Proof of the Subspace Criterion|are subspaces of]] $V$, gives $0_V \in U$ and $0_V \in W$, whence $\{0_V\} \subseteq U$ and $\{0_V\} \subseteq W$. Combining these inclusions yields $U = W = \{0_V\}$.

### Converse Direction
Conversely, assume that $U = W = \{0_V\}$. Applying Proposition 1 (or Proposition 4) gives:
$$
\begin{gather}
U + W = \{0_V\} + \{0_V\} = \{0_V\} \tag{5}
\end{gather}
$$
Together with Proposition 4, step 5 shows that $\{0_V\}$ is the sole subspace of $V$ possessing an additive inverse under subspace addition, and its unique inverse is $\{0_V\}$ itself.
$$\textbf{Q.E.D.}$$