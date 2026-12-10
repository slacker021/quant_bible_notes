---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $(V, +, \cdot)$ be a set $V$ equipped with an addition $+ : V \times V \to V$ and a scalar multiplication $\cdot : \mathbb{F} \times V \to V$ satisfying the shared axioms of the vector space definition: commutativity of addition, associativity of addition and scalar multiplication, existence of an additive identity $0_V \in V$ ($v + 0_V = v$ for all $v \in V$), the multiplicative identity law ($1_{\mathbb{F}} v = v$ for all $v \in V$), and both distributive properties. Both candidate axiom systems—the standard system appending the additive inverse axiom, and the modified system appending the condition $0_{\mathbb{F}} v = 0_V$ for all $v \in V$—are non-vacuous, as witnessed by the zero space $V = \{0_V\}$ and non-degenerately by $V = \mathbb{F}$ over $\mathbb{F}$. 

---
# Forward Direction
Assume that $(V, +, \cdot)$ satisfies the standard vector space axioms, including the additive inverse axiom: for every $v \in V$, there exists $w \in V$ such that $v + w = 0_V$. Because all standard vector space axioms hold, Proposition 1 of [[Proof of Elementary Arithmetic Properties of Vector Spaces|arithmetic properties of vector spaces]] applies directly to yield:
$$
\begin{gather}
0_{\mathbb{F}} v = 0_V \quad \forall v \in V \tag{1}
\end{gather}
$$
Thus $(V, +, \cdot)$ satisfies the modified axiom system.

---
# Converse Direction
Conversely, assume that $(V, +, \cdot)$ satisfies all shared axioms together with the replacement condition in step 1, where $0_V \in V$ is the additive identity. Note that Proposition 1 of [[Proof of Uniqueness of Additive Identity and Inverses|the uniqueness of the additive identity]] depends solely on commutativity of addition and the additive identity axiom, so $0_V$ is uniquely determined in $V$ without invoking the additive inverse axiom.

Fix an arbitrary vector $v \in V$, and set:
$$
\begin{gather}
w := (-1_{\mathbb{F}})v \tag{2}
\end{gather}
$$
Because $-1_{\mathbb{F}} \in \mathbb{F}$ and scalar multiplication maps $\mathbb{F} \times V$ into $V$, closure of scalar multiplication guarantees $w \in V$. Applying the multiplicative identity axiom $1_{\mathbb{F}} v = v$, step 2, scalar distributivity, the field inverse identity $1_{\mathbb{F}} + (-1_{\mathbb{F}}) = 0_{\mathbb{F}}$ in $\mathbb{F}$, and the replacement condition in step 1:
$$
\begin{align}
v + w &= 1_{\mathbb{F}} v + (-1_{\mathbb{F}})v \\[2mm]
&= (1_{\mathbb{F}} + (-1_{\mathbb{F}}))v \\[2mm]
&= 0_{\mathbb{F}} v \\[2mm]
&= 0_V \tag{3}
\end{align}
$$
Because $v \in V$ was arbitrary, step 3 demonstrates that every $v \in V$ possesses an element $w \in V$ satisfying $v + w = 0_V$, recovering the additive inverse axiom.

Consequently, the standard axiom system and the modified axiom system characterize the exact same class of algebraic structures $(V, +, \cdot)$.
$$\textbf{Q.E.D.}$$