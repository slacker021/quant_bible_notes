---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be arbitrary (not necessarily finite-dimensional) vector spaces over $\mathbb{F}$ with unique additive identities $0_V \in V$ and $0_W \in W$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $T : V \to W$ be a function ([[Chapter 4 - Functions and Cardinality]]). Equip $V \times W$ with its product vector space structure over $\mathbb{F}$ ([[Chapter 5 - Products and Quotients of Vector Spaces]], [[Proof of Vector Space Structure of the Product of Vector Spaces]]), whose additive identity is $(0_V, 0_W)$, and denote the graph of $T$ by:
$$
\begin{gather}
G := \{(v, Tv) \in V \times W : v \in V\} \tag{1}
\end{gather}
$$
Taking $V = W = \mathbb{F}$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x) := x$—for which $T \in \mathcal{L}(\mathbb{F}, \mathbb{F})$ and $G = \{(x, x) : x \in \mathbb{F}\}$ is a subspace of $\mathbb{F} \times \mathbb{F}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($V = \{0_V\}$ or $W = \{0_W\}$)
1. **Zero Codomain ($W = \{0_W\}$):** Here $Tv = 0_W$ for every $v \in V$, so $T(u + v) = 0_W = T u + T v$ and $T(\lambda v) = 0_W = \lambda T v$ for all $u, v \in V$ and $\lambda \in \mathbb{F}$, making $T$ linear ([[Chapter 1 - Vector Space of Linear Maps]]). Simultaneously, $G = \{(v, 0_W) : v \in V\} = V \times \{0_W\}$, which contains $(0_V, 0_W)$ and is closed under componentwise addition and scalar multiplication, so $G$ is a subspace of $V \times W$ by [[Proof of the Subspace Criterion]].
2. **Zero Domain ($V = \{0_V\}$):** Here $G = \{(0_V, T(0_V))\}$. By Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] and direct evaluation at $0_V$, $T \in \mathcal{L}(\{0_V\}, W)$ if and only if $T(0_V) = 0_W$. By [[Proof of the Subspace Criterion]], the singleton $G = \{(0_V, T(0_V))\}$ is a subspace of $\{0_V\} \times W$ if and only if $(0_V, 0_W) \in G$, which holds if and only if $T(0_V) = 0_W$. Thus both conditions are equivalent when $V = \{0_V\}$.

---
### Forward Direction ($T \in \mathcal{L}(V, W) \implies G$ is a Subspace of $V \times W$)
Assume that $T \in \mathcal{L}(V, W)$ ([[Chapter 1 - Vector Space of Linear Maps]]). By [[Proof of the Subspace Criterion]], it suffices to verify that $G \subseteq V \times W$ contains $(0_V, 0_W)$ and is closed under addition and scalar multiplication in $V \times W$:

1. **Additive Identity:** By Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]], $T(0_V) = 0_W$. Setting $v = 0_V$ in step 1 therefore gives:
$$
\begin{gather}
0_{V \times W} = (0_V, 0_W) = (0_V, T(0_V)) \in G \tag{2}
\end{gather}
$$
2. **Closure under Addition:** Let $(u, Tu), (v, Tv) \in G$ be arbitrary (with $u, v \in V$). Using componentwise addition in $V \times W$ ([[Chapter 5 - Products and Quotients of Vector Spaces]]) and additivity of $T$ yields:
$$
\begin{gather}
(u, Tu) + (v, Tv) = (u + v, Tu + Tv) = (u + v, T(u + v)) \in G \tag{3}
\end{gather}
$$
3. **Closure under Scalar Multiplication:** Let $\lambda \in \mathbb{F}$ and $(v, Tv) \in G$ be arbitrary (with $v \in V$). Using componentwise scalar multiplication in $V \times W$ and homogeneity of $T$ yields:
$$
\begin{gather}
\lambda(v, Tv) = (\lambda v, \lambda Tv) = (\lambda v, T(\lambda v)) \in G \tag{4}
\end{gather}
$$

Steps 2, 3, and 4 establish via [[Proof of the Subspace Criterion]] that $G$ is a subspace of $V \times W$.

---
### Converse Direction ($G$ is a Subspace of $V \times W \implies T \in \mathcal{L}(V, W)$)
Assume conversely that $G$ is a subspace of $V \times W$. By [[Chapter 1 - Vector Space of Linear Maps]], it suffices to verify additivity and homogeneity of $T$:

1. **Additivity:** Let $u, v \in V$ be arbitrary. By step 1, both $(u, Tu) \in G$ and $(v, Tv) \in G$. Because $G$ is a subspace of $V \times W$, [[Proof of the Subspace Criterion]] ensures closure of $G$ under addition in $V \times W$:
$$
\begin{gather}
(u + v, Tu + Tv) = (u, Tu) + (v, Tv) \in G \tag{5}
\end{gather}
$$
   By step 1, membership in $G$ implies that there exists $x \in V$ such that $(u + v, Tu + Tv) = (x, Tx)$. Equating ordered pairs ([[Chapter 3 - Cartesian Products and Relations]]) forces $x = u + v$ and $Tu + Tv = Tx$, yielding:
$$
\begin{gather}
T(u + v) = Tu + Tv \tag{6}
\end{gather}
$$
2. **Homogeneity:** Let $\lambda \in \mathbb{F}$ and $v \in V$ be arbitrary. By step 1, $(v, Tv) \in G$. Because $G$ is a subspace of $V \times W$, [[Proof of the Subspace Criterion]] ensures closure of $G$ under scalar multiplication in $V \times W$:
$$
\begin{gather}
(\lambda v, \lambda Tv) = \lambda(v, Tv) \in G \tag{7}
\end{gather}
$$
   By step 1, there exists $y \in V$ such that $(\lambda v, \lambda Tv) = (y, Ty)$. Equating ordered pairs forces $y = \lambda v$ and $\lambda Tv = Ty$, yielding:
$$
\begin{gather}
T(\lambda v) = \lambda Tv \tag{8}
\end{gather}
$$

Step 6 and step 8 verify additivity and homogeneity of $T$, proving $T \in \mathcal{L}(V, W)$ ([[Chapter 1 - Vector Space of Linear Maps]]).
$$\textbf{Q.E.D.}$$
