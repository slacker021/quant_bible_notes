---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a vector space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), let $\varphi \in \mathcal{L}(V, \mathbb{F})$ be a nonzero linear functional ([[Chapter 1 - Vector Space of Linear Maps]], where $\mathbb{F}$ is a vector space over itself by [[Proof of Algebraic Properties of Fn]] for $n = 1$), and let $u \in V \setminus \operatorname{null} \varphi$ be a vector not in the null space of $\varphi$ ([[Chapter 2 - Null Spaces and Ranges]]). Note that $\varphi \neq 0_{\mathcal{L}(V, \mathbb{F})}$ forces $V \neq \{0_V\}$ (otherwise Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] would force $\varphi(0_V) = 0_{\mathbb{F}}$ and hence $\varphi = 0_{\mathcal{L}(V, \mathbb{F})}$), and guarantees the existence of at least one vector $u \in V \setminus \operatorname{null} \varphi$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ with $\varphi(x_1, x_2) := x_1$ and $u = (1_{\mathbb{F}}, 0_{\mathbb{F}}) \notin \operatorname{null} \varphi$—where $\operatorname{null} \varphi = \{(0_{\mathbb{F}}, x_2) : x_2 \in \mathbb{F}\}$ and $\{au : a \in \mathbb{F}\} = \{(a, 0_{\mathbb{F}}) : a \in \mathbb{F}\}$ satisfy $\mathbb{F}^2 = \operatorname{null} \varphi \oplus \{au : a \in \mathbb{F}\}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Preliminary Subspace Structure and Boundary Case ($\dim V = 1$)
Define $U := \{au : a \in \mathbb{F}\} = \operatorname{span}(u) \subseteq V$. By [[Proof that Span is the Smallest Containing Subspace]], $U$ is a subspace of $V$, and by [[Proof that the Null Space Is a Subspace]], $\operatorname{null} \varphi$ is a subspace of $V$. Moreover, because $u \notin \operatorname{null} \varphi$, the definition of the null space ([[Chapter 2 - Null Spaces and Ranges]]) gives:
$$
\begin{gather}
\varphi(u) \neq 0_{\mathbb{F}} \tag{1}
\end{gather}
$$
Because $\varphi(u)$ is a nonzero element of the field $\mathbb{F}$, it possesses a unique multiplicative inverse $\varphi(u)^{-1} \in \mathbb{F}$ satisfying $\varphi(u)^{-1} \varphi(u) = 1_{\mathbb{F}}$.

In the boundary case $\dim V = 1$, step 1 implies $u \neq 0_V$ (Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]]), so Proposition 2 of [[Proof of Elementary Characterizations of Linear Independence]] and [[Proof that a Linearly Independent List of Full Dimension is a Basis]] ensure that $(u)$ is a basis of $V$, giving $U = \operatorname{span}(u) = V$; simultaneously, for any $v = au \in \operatorname{null} \varphi$, $0_{\mathbb{F}} = \varphi(au) = a\varphi(u)$ forces $a = 0_{\mathbb{F}}$ and $v = 0_V$, so $\operatorname{null} \varphi = \{0_V\}$, yielding $V = \{0_V\} \oplus V = \operatorname{null} \varphi \oplus U$.

---
### General Direct-Sum Verification
By [[Proof of Intersection Criterion for Direct Sums of Two Subspaces]], $V = \operatorname{null} \varphi \oplus U$ holds if and only if $V = \operatorname{null} \varphi + U$ and $\operatorname{null} \varphi \cap U = \{0_V\}$.

1. **Spanning Sum ($V = \operatorname{null} \varphi + U$):** Because $\operatorname{null} \varphi$ and $U$ are subspaces of $V$, [[Proof that Sum of Subspaces is the Smallest Containing Subspace]] gives $\operatorname{null} \varphi + U \subseteq V$. Conversely, let $v \in V$ be arbitrary. Using step 1, define the scalar $a := \varphi(v)\varphi(u)^{-1} \in \mathbb{F}$ and the vector $x := v - au \in V$, so that:
$$
\begin{gather}
v = x + au \tag{2}
\end{gather}
$$
Applying additivity and homogeneity of $\varphi$ ([[Chapter 1 - Vector Space of Linear Maps]]) together with Proposition 2 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] yields:
$$
\begin{gather}
\varphi(x) = \varphi(v - au) = \varphi(v) - \varphi(au) = \varphi(v) - a\varphi(u) = \varphi(v) - \big(\varphi(v)\varphi(u)^{-1}\big)\varphi(u) = \varphi(v) - \varphi(v) = 0_{\mathbb{F}} \tag{3}
\end{gather}
$$
Step 3 places $x \in \operatorname{null} \varphi$, while $au \in U$ by definition of $U$. Step 2 therefore places $v \in \operatorname{null} \varphi + U$, proving $V = \operatorname{null} \varphi + U$.
2. **Zero Intersection ($\operatorname{null} \varphi \cap U = \{0_V\}$):** Because $\operatorname{null} \varphi$ and $U$ are subspaces of $V$, [[Proof of the Subspace Criterion]] gives $0_V \in \operatorname{null} \varphi \cap U$, so $\{0_V\} \subseteq \operatorname{null} \varphi \cap U$. Conversely, let $w \in \operatorname{null} \varphi \cap U$ be arbitrary. Because $w \in U$, there exists $a \in \mathbb{F}$ such that $w = au$. Because $w \in \operatorname{null} \varphi$, homogeneity of $\varphi$ yields:
$$
\begin{gather}
0_{\mathbb{F}} = \varphi(w) = \varphi(au) = a\varphi(u) \tag{4}
\end{gather}
$$
Multiplying step 4 by $\varphi(u)^{-1}$ (from step 1) forces $a = 0_{\mathbb{F}}$. Applying Proposition 1 of [[Proof of Elementary Arithmetic Properties of Vector Spaces]] gives $w = 0_{\mathbb{F}} u = 0_V$. Thus $\operatorname{null} \varphi \cap U \subseteq \{0_V\}$, forcing $\operatorname{null} \varphi \cap U = \{0_V\}$.

Applying [[Proof of Intersection Criterion for Direct Sums of Two Subspaces]] establishes $V = \operatorname{null} \varphi \oplus \{au : a \in \mathbb{F}\}$.
$$\textbf{Q.E.D.}$$