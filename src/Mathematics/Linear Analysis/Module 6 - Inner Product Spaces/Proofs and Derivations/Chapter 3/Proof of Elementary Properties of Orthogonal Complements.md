---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), and let $V$ be an arbitrary (not necessarily finite-dimensional) inner product space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$ ([[Chapter 1 - Inner Products and Norms]]). For any subset $S \subseteq V$, the orthogonal complement of $S$ in $V$ is defined by $S^\perp := \{v \in V : \langle s, v \rangle = 0_{\mathbb{F}} \text{ for all } s \in S\}$ ([[Chapter 3 - Orthogonal Complements and Minimization Problems]]). Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with the Euclidean inner product ([[Chapter 1 - Inner Products and Norms]]), $U = G := \{(1_{\mathbb{F}}, 0_{\mathbb{F}})\}$, and $H := \{(1_{\mathbb{F}}, 0_{\mathbb{F}}), (0_{\mathbb{F}}, 1_{\mathbb{F}})\}$—where $U^\perp = \operatorname{span}((0_{\mathbb{F}}, 1_{\mathbb{F}}))$ is a subspace of $V$, $\{0_V\}^\perp = V$, $V^\perp = \{0_V\}$, $U \cap U^\perp = \emptyset \subseteq \{0_V\}$, $H^\perp = \{0_V\} \subseteq U^\perp = G^\perp$, and $\{(1_{\mathbb{F}}, 0_{\mathbb{F}})\}^\perp = (\operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}})))^\perp$—supplies an explicit **Non-Vacuity Witness** satisfying all six parts simultaneously.

---
### Part (a): $U^\perp$ Is a Subspace of $V$
Let $U$ be an arbitrary subset of $V$ (including the boundary cases $U = \emptyset$, $U = \{0_V\}$, or $V = \{0_V\}$). The three conditions of [[Proof of the Subspace Criterion]] are verified directly:

1. **Additive Identity ($0_V \in U^\perp$):** If $U = \emptyset$, then the defining condition "$\langle u, 0_V \rangle = 0_{\mathbb{F}}$ for all $u \in \emptyset$" holds vacuously, so $0_V \in \emptyset^\perp$ (indeed, every $v \in V$ satisfies the condition vacuously, so $\emptyset^\perp = V$). If $U \neq \emptyset$, then every $u \in U$ satisfies $\langle u, 0_V \rangle = 0_{\mathbb{F}}$ by part (c) of [[Proof of Elementary Algebraic Properties of an Inner Product]] (and [[Proof of Orthogonality Properties of the Zero Vector]]). In either case, $0_V \in U^\perp$.
2. **Closure Under Addition:** Let $v, w \in U^\perp$. For every $u \in U$ (vacuously if $U = \emptyset$), additivity in the second slot (part (d) of [[Proof of Elementary Algebraic Properties of an Inner Product]]) gives:
$$
\begin{gather}
\langle u, v + w \rangle = \langle u, v \rangle + \langle u, w \rangle = 0_{\mathbb{F}} + 0_{\mathbb{F}} = 0_{\mathbb{F}}. \tag{1}
\end{gather}
$$
   Step 1 shows that $v + w \in U^\perp$.
3. **Closure Under Scalar Multiplication:** Let $\lambda \in \mathbb{F}$ and $v \in U^\perp$. For every $u \in U$ (vacuously if $U = \emptyset$), conjugate homogeneity in the second slot (part (e) of [[Proof of Elementary Algebraic Properties of an Inner Product]]) gives:
$$
\begin{gather}
\langle u, \lambda v \rangle = \overline{\lambda}\langle u, v \rangle = \overline{\lambda} \cdot 0_{\mathbb{F}} = 0_{\mathbb{F}}. \tag{2}
\end{gather}
$$
   Step 2 shows that $\lambda v \in U^\perp$.

By [[Proof of the Subspace Criterion]], $U^\perp$ is a subspace of $V$.

---
### Part (b): Orthogonal Complement of $\{0_V\}$
By definition, $\{0_V\}^\perp \subseteq V$. Conversely, let $v \in V$ be arbitrary (covering $V = \{0_V\}$ as well). By part (b) of [[Proof of Elementary Algebraic Properties of an Inner Product]] (or part (a) of [[Proof of Orthogonality Properties of the Zero Vector]]):
$$
\begin{gather}
\langle 0_V, v \rangle = 0_{\mathbb{F}}. \tag{3}
\end{gather}
$$
Because $0_V$ is the sole element of $\{0_V\}$, step 3 shows that $v \in \{0_V\}^\perp$ for every $v \in V$. Hence $V \subseteq \{0_V\}^\perp$, establishing $\{0_V\}^\perp = V$.

---
### Part (c): Orthogonal Complement of $V$
By part (a) applied with $U = V$, $V^\perp$ is a subspace of $V$ and therefore contains $0_V$, giving $\{0_V\} \subseteq V^\perp$. Conversely, let $v \in V^\perp$. Because $v \in V$, applying the defining condition of $V^\perp$ at $u = v$ yields $\langle v, v \rangle = 0_{\mathbb{F}}$. By the definiteness axiom of an inner product ([[Chapter 1 - Inner Products and Norms]]) or part (b) of [[Proof of Orthogonality Properties of the Zero Vector]], $v = 0_V \in \{0_V\}$. Thus $V^\perp \subseteq \{0_V\}$, establishing $V^\perp = \{0_V\}$.

---
### Part (d): Intersection $U \cap U^\perp$
Let $U$ be an arbitrary subset of $V$. If $U = \emptyset$, then $U \cap U^\perp = \emptyset \subseteq \{0_V\}$ by [[Proof that the Empty Set is the Subset of Any Set]]. Suppose $U \neq \emptyset$ and let $u \in U \cap U^\perp$. Because $u \in U$ and $u \in U^\perp$, the defining property of $U^\perp$ evaluated at $u \in U$ gives $\langle u, u \rangle = 0_{\mathbb{F}}$. By definiteness of the inner product ([[Chapter 1 - Inner Products and Norms]]), $u = 0_V \in \{0_V\}$. Therefore $U \cap U^\perp \subseteq \{0_V\}$.

---
### Part (e): Order-Reversal Under Subset Inclusion
Let $G$ and $H$ be subsets of $V$ satisfying $G \subseteq H$, and let $v \in H^\perp$. For every $u \in G$ (vacuously if $G = \emptyset$), the inclusion $G \subseteq H$ implies $u \in H$, and hence $v \in H^\perp$ forces $\langle u, v \rangle = 0_{\mathbb{F}}$. Consequently, $v \in G^\perp$. Because $v \in H^\perp$ was arbitrary, $H^\perp \subseteq G^\perp$.

---
### Part (f): Orthogonal Complement of a Finite List and Its Span
Let $m \ge 0$ be a nonnegative integer and let $v_1, \dots, v_m \in V$.

- **Boundary Case ($m = 0$):** When $m = 0$, the list is the empty list $()$ with underlying set $\emptyset$, and [[Proof that Span is the Smallest Containing Subspace]] yields $\operatorname{span}(()) = \{0_V\}$. As verified in part (a), $\emptyset^\perp = V$, while part (b) yields $(\operatorname{span}(()))^\perp = \{0_V\}^\perp = V$. Hence $\emptyset^\perp = (\operatorname{span}(()))^\perp$.
- **General Case ($m \ge 1$):** Set $S := \{v_1, \dots, v_m\}$ and $W := \operatorname{span}(v_1, \dots, v_m)$. By [[Proof that Span is the Smallest Containing Subspace]], $S \subseteq W$, so part (e) yields $W^\perp \subseteq S^\perp$. Conversely, let $w \in S^\perp$, meaning $\langle v_k, w \rangle = 0_{\mathbb{F}}$ for every $k \in \{1, \dots, m\}$. Let $u \in W = \operatorname{span}(v_1, \dots, v_m)$ be arbitrary, and choose scalars $a_1, \dots, a_m \in \mathbb{F}$ such that $u = \sum_{k=1}^m a_k v_k$. Applying additivity and homogeneity in the first slot ([[Chapter 1 - Inner Products and Norms]], [[Proof of Elementary Algebraic Properties of an Inner Product]]) gives:
$$
\begin{gather}
\langle u, w \rangle = \left\langle \sum_{k=1}^m a_k v_k,\, w \right\rangle = \sum_{k=1}^m a_k \langle v_k, w \rangle = \sum_{k=1}^m a_k \cdot 0_{\mathbb{F}} = 0_{\mathbb{F}}. \tag{4}
\end{gather}
$$
  Step 4 holds for every $u \in W$, placing $w \in W^\perp$. Thus $S^\perp \subseteq W^\perp$, and combining both inclusions proves $\{v_1, \dots, v_m\}^\perp = (\operatorname{span}(v_1, \dots, v_m))^\perp$.
$$\textbf{Q.E.D.}$$