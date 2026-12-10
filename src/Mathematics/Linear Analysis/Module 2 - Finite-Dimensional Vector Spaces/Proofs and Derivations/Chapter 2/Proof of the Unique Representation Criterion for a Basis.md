---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $v_1, \dots, v_n$ be a finite list of length $n \ge 0$ in $V$ (where $n = 0$ denotes the empty list $()$). Taking [[Proof of Algebraic Properties of Fn|$V = \mathbb{F}^2$ over $\mathbb{F}$]] with the basis $v_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, $v_2 = (0_{\mathbb{F}}, 1_{\mathbb{F}})$—for which every $(x_1, x_2) \in \mathbb{F}^2$ admits the unique representation $x_1 v_1 + x_2 v_2$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
First consider the boundary case $n = 0$, in which the list is the empty list $()$. By definition, $()$ is linearly independent, and since [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]], $\operatorname{span}(()) = \{0_V\}$. Consequently, $()$ is a basis of $V$ if and only if $V = \{0_V\}$. On the other hand, the empty list $()$ produces only the empty linear combination (carrying no scalar coefficients and evaluating by convention to $0_V$). Hence every vector $v \in V$ admits a unique representation as a linear combination of $()$ if and only if $V \subseteq \{0_V\}$, which—because [[Proof of Uniqueness of Additive Identity and Inverses|$0_V \in V$]]—holds if and only if $V = \{0_V\}$. Both sides of the equivalence therefore coincide with $V = \{0_V\}$ when $n = 0$.

Assume henceforth that $n \ge 1$.

---
# Forward Direction
Assume that $v_1, \dots, v_n$ is a basis of $V$. By definition of a basis, $v_1, \dots, v_n$ is linearly independent and spans $V$, so $\operatorname{span}(v_1, \dots, v_n) = V$. Let $v \in V$ be arbitrary. Because $v \in \operatorname{span}(v_1, \dots, v_n)$, there exist scalars $a_1, \dots, a_n \in \mathbb{F}$ such that:
$$
\begin{gather}
v = a_1 v_1 + \cdots + a_n v_n \tag{1}
\end{gather}
$$
To verify uniqueness, suppose scalars $b_1, \dots, b_n \in \mathbb{F}$ also satisfy $v = b_1 v_1 + \cdots + b_n v_n$. By [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]], vector distributivity, and commutativity and associativity of addition in $V$, subtracting $b_1 v_1 + \cdots + b_n v_n$ from step 1 yields:
$$
\begin{gather}
0_V = v - v = (a_1 - b_1)v_1 + \cdots + (a_n - b_n)v_n \tag{2}
\end{gather}
$$
Equivalently, applying the [[Proof of Elementary Characterizations of Linear Independence|zero-representation characterization of linear independence]] to the linearly independent list $v_1, \dots, v_n$ (or directly invoking linear independence in step 2) forces $a_k - b_k = 0_{\mathbb{F}}$, and hence $a_k = b_k$, for every $k \in \{1, \dots, n\}$. Therefore every vector $v \in V$ admits one and only one representation as a linear combination of $v_1, \dots, v_n$.

---
# Converse Direction
Conversely, assume that every vector $v \in V$ can be written in one and only one way as a linear combination $v = a_1 v_1 + \cdots + a_n v_n$ with $a_1, \dots, a_n \in \mathbb{F}$.

1. **Spanning Property:** For every $v \in V$, existence of scalars $a_1, \dots, a_n \in \mathbb{F}$ satisfying $v = a_1 v_1 + \cdots + a_n v_n$ places $v \in \operatorname{span}(v_1, \dots, v_n)$, giving $V \subseteq \operatorname{span}(v_1, \dots, v_n)$. Combined with [[Proof that Span is the Smallest Containing Subspace|$\operatorname{span}(v_1, \dots, v_n) \subseteq V$]], this yields:
$$
\begin{gather}
\operatorname{span}(v_1, \dots, v_n) = V \tag{3}
\end{gather}
$$
2. **Linear Independence:** By step 3, every vector in $\operatorname{span}(v_1, \dots, v_n) = V$ has a unique representation as a linear combination of $v_1, \dots, v_n$. In particular, the [[Proof of Elementary Arithmetic Properties of Vector Spaces|zero-scalar multiplication property]] together with the additive identity axiom yields:
$$
\begin{gather}
0_V = 0_{\mathbb{F}} v_1 + \cdots + 0_{\mathbb{F}} v_n \tag{4}
\end{gather}
$$
Applying the [[Proof of Elementary Characterizations of Linear Independence|unique zero-representation characterization of linear independence]] to step 3 and step 4—so that any tuple $a_1, \dots, a_n \in \mathbb{F}$ satisfying $a_1 v_1 + \cdots + a_n v_n = 0_V$ must coincide with the all-zero coefficients of step 4—proves that $v_1, \dots, v_n$ is linearly independent.

Because $v_1, \dots, v_n$ is both linearly independent and spans $V$, it is a basis of $V$.
$$\textbf{Q.E.D.}$$
