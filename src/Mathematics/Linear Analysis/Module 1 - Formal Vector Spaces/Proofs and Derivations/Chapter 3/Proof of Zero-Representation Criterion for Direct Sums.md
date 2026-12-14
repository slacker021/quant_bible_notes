---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$,  let $m \in \mathbb{N}$, and let $V_1, \dots, V_m$ be subspaces of $V$. Taking $V = \mathbb{F}^2$ [[Proof of Algebraic Properties of Fn|over]] $\mathbb{F}$ with $m = 2$, $V_1 = \{(x, 0_{\mathbb{F}}) : x \in \mathbb{F}\}$, and $V_2 = \{(0_{\mathbb{F}}, y) : y \in \mathbb{F}\}$ provides an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
# Forward Direction
Assume that $V_1 + \cdots + V_m$ is a direct sum. By definition of a direct sum, every element of $V_1 + \cdots + V_m$ can be written in exactly one way as a sum $v_1 + \cdots + v_m$ with $v_k \in V_k$ for $k = 1, \dots, m$. Because each $V_k$ [[Proof of Subspace Criterion for Unions of Subspaces|is a subspace]] of $V$, it follows that $0_V \in V_k$ for every $k \in \{1, \dots, m\}$, so repeated application of the additive identity axiom yields the representation:
$$
\begin{gather}
0_V = 0_V + \cdots + 0_V \tag{1}
\end{gather}
$$
If $v_1 \in V_1, \dots, v_m \in V_m$ also satisfy $0_V = v_1 + \cdots + v_m$, uniqueness of the direct-sum representation together with step 1 forces $v_k = 0_V$ for every $k \in \{1, \dots, m\}$.

---
# Converse Direction
Conversely, assume that whenever $w_1 \in V_1, \dots, w_m \in V_m$ satisfy $w_1 + \cdots + w_m = 0_V$, one must have $w_1 = \cdots = w_m = 0_V$. Let $v \in V_1 + \cdots + V_m$ be arbitrary. By definition of subspace addition, $v$ admits at least one decomposition:
$$
\begin{gather}
v = v_1 + \cdots + v_m \quad \text{with } v_k \in V_k \text{ for } k = 1, \dots, m \tag{2}
\end{gather}
$$
To prove uniqueness, suppose $v$ also admits a decomposition:
$$
\begin{gather}
v = u_1 + \cdots + u_m \quad \text{with } u_k \in V_k \text{ for } k = 1, \dots, m \tag{3}
\end{gather}
$$
Every vector in $V$ has a [[Proof of Uniqueness of Additive Identity and Inverses|unique additive inverse]]. In particular, by commutativity and associativity of addition in $V$:
$$
\begin{gather}
(u_1 + \cdots + u_m) + \big((-u_1) + \cdots + (-u_m)\big) = (u_1 + (-u_1)) + \cdots + (u_m + (-u_m)) = 0_V \tag{4}
\end{gather}
$$
By [[Proof of Uniqueness of Additive Identity and Inverses|uniqueness of the additive inverse]], step 4 establishes $-(u_1 + \cdots + u_m) = (-u_1) + \cdots + (-u_m)$. Combining step 2 and step 3 by adding $-v = -(u_1 + \cdots + u_m)$ to step 2 and regrouping via commutativity and associativity of addition in $V$ yields:
$$
\begin{align}
0_V &= v + (-v) \\[2mm]
&= (v_1 + \cdots + v_m) + \big((-u_1) + \cdots + (-u_m)\big) \\[2mm]
&= (v_1 - u_1) + \cdots + (v_m - u_m) \tag{5}
\end{align}
$$
For each $k \in \{1, \dots, m\}$, because $V_k$ [[Proof of the Subspace Criterion|is a subspace of]] $V$ containing $u_k$ and Proposition 3 of [[Proof of Elementary Arithmetic Properties of Vector Spaces|vector space arithmetic properties]] give $-u_k = (-1_{\mathbb{F}})u_k \in V_k$, and additive closure in $V_k$ gives $v_k - u_k = v_k + (-u_k) \in V_k$. Applying the zero-representation hypothesis to step 5 forces $v_k - u_k = 0_V$ for every $k \in \{1, \dots, m\}$. Adding $u_k$ to both sides yields:
$$
\begin{gather}
v_k = (v_k - u_k) + u_k = 0_V + u_k = u_k \quad \text{for every } k \in \{1, \dots, m\} \tag{6}
\end{gather}
$$
Because $v \in V_1 + \cdots + V_m$ was arbitrary, step 6 establishes that every vector in $V_1 + \cdots + V_m$ has a unique representation as a sum of vectors from $V_1, \dots, V_m$. Therefore $V_1 + \cdots + V_m$ is a direct sum.
$$\textbf{Q.E.D.}$$