---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a vector space over $\mathbb{F}$ equipped with addition $+ : V \times V \to V$, scalar multiplication $\cdot : \mathbb{F} \times V \to V$, and [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $U \subseteq V$ be a subset. Both the trivial subset $U = \{0_V\}$ and the non-degenerate choice $U = V = \mathbb{F}$ [[Proof of Algebraic Properties of Fn|over]] $\mathbb{F}$ satisfy all hypotheses simultaneously, confirming non-vacuity.

---
# Forward Direction
Assume that $U$ is a subspace of $V$. By definition of a subspace, $U$ is a vector space over $\mathbb{F}$ equipped with the same additive identity $0_V$, the restricted addition $+|_{U \times U}$, and the restricted scalar multiplication $\cdot|_{\mathbb{F} \times U}$ as $V$: 
1. **Additive Identity:** Because $U$ is a vector space with additive identity $0_V$, the additive identity axiom requires $0_V \in U$.
2. **Closure under Addition:** Because $+|_{U \times U} : U \times U \to U$ is a well-defined addition mapping on $U$, every pair $u, w \in U$ satisfies $u + w \in U$.
3. **Closure under Scalar Multiplication:** Because $\cdot|_{\mathbb{F} \times U} : \mathbb{F} \times U \to U$ is a well-defined scalar multiplication mapping on $U$, every $a \in \mathbb{F}$ and $u \in U$ satisfy $au \in U$.

---
# Reverse Direction
Conversely, assume that $U \subseteq V$ satisfies the three subspace conditions:
$$
\begin{gather}
0_V \in U \tag{1} \\[2mm]
u, w \in U \implies u + w \in U \tag{2} \\[2mm]
a \in \mathbb{F},\; u \in U \implies au \in U \tag{3}
\end{gather}
$$

1. **Well-Defined Operations:** By step 2, every pair $(u, w) \in U \times U$ is assigned a unique element $u + w \in U$, so the restriction $+|_{U \times U} : U \times U \to U$ is a well-defined binary addition on $U$. By step 3, every pair $(a, u) \in \mathbb{F} \times U$ is assigned a unique element $au \in U$, so the restriction $\cdot|_{\mathbb{F} \times U} : \mathbb{F} \times U \to U$ is a well-defined scalar multiplication on $U$.
2. **Additive Identity:** Step 1 ensures $0_V \in U$. Because $v + 0_V = v$ holds for all $v \in V$ and $U \subseteq V$, it holds in particular for all $u \in U$, establishing $0_V$ as the additive identity of $U$.
3. **Additive Inverse:** Let $u \in U$ be arbitrary. Because $u \in V$, Proposition 3 of [[Proof of Elementary Arithmetic Properties of Vector Spaces|arithmetic properties of vector spaces]] yields $-u = (-1_{\mathbb{F}})u$ in $V$. Because $-1_{\mathbb{F}} \in \mathbb{F}$ and $u \in U$, step 3 implies $(-1_{\mathbb{F}})u \in U$. Hence $-u \in U$ satisfies $u + (-u) = 0_V$ in $U$.
4. **Remaining Vector Space Axioms by Restriction:** Because $U \subseteq V$ and the operations on $U$ are restrictions of those on $V$, every universally quantified identity holding across $V$ restricts to $U$. Specifically, for all $u, v, w \in U$ (hence $u, v, w \in V$) and all $a, b \in \mathbb{F}$:
$$
\begin{align}
u + v &= v + u && \text{(commutativity of addition)} \\[2mm]
(u + v) + w &= u + (v + w) && \text{(associativity of addition)} \\[2mm]
(ab)u &= a(bu) && \text{(scalar associativity)} \\[2mm]
1_{\mathbb{F}} u &= u && \text{(multiplicative identity)} \\[2mm]
a(u + v) &= au + av && \text{(vector distributivity)} \\[2mm]
(a + b)u &= au + bu && \text{(scalar distributivity)} \tag{4}
\end{align}
$$

By items 1 through 4 and step 4, $U$ satisfies all six vector space axioms under the same additive identity $0_V$, addition, and scalar multiplication as $V$. Therefore $U$ is a subspace of $V$.
$$\textbf{Q.E.D.}$$