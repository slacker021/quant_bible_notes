---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, let $v_1, \dots, v_n$ be a basis of $V$ ($n := \dim V \ge 0$), and let $\varphi_1, \dots, \varphi_n \in V' = \mathcal{L}(V, \mathbb{F})$ be the [[Chapter 6 - Duality|dual basis]] of $v_1, \dots, v_n$, where each $\varphi_j$ is well-defined by the [[Proof of the Linear Map Lemma|Linear Map Lemma]] and satisfies $\varphi_j(v_k) = 1_{\mathbb{F}}$ for $k = j$ and $\varphi_j(v_k) = 0_{\mathbb{F}}$ for $k \neq j$. Fix an arbitrary vector $v \in V$ in Proposition 1 and an arbitrary linear functional $\psi \in V'$ in Proposition 2. Taking $V = \mathbb{F}^2$ [[Proof of Algebraic Properties of Fn|over]] $\mathbb{F}$ with standard basis $e_1, e_2$, dual basis $\varphi_1, \varphi_2$ ($\varphi_j(x_1, x_2) = x_j$), $v = (3, -2) = \varphi_1(v)e_1 + \varphi_2(v)e_2$, and $\psi(x_1, x_2) := 4x_1 + 5x_2 = \psi(e_1)\varphi_1 + \psi(e_2)\varphi_2$ supplies an explicit non-degenerate witness satisfying the hypotheses of both propositions simultaneously.

---
# Proposition 1

### Boundary Case ($n = 0$)
Suppose $n = 0$, so $v_1, \dots, v_n$ is the empty basis $()$ of $V$. Because a basis spans $V$, $V = \operatorname{span}(()) = \{0_V\}$ by the [[Chapter 1 - Span and Linear Independence|definition of the empty span]], forcing $v = 0_V$. Meanwhile, the empty linear combination $\sum_{j=1}^0 \varphi_j(v)v_j$ equals $0_V$ by [[Chapter 1 - Span and Linear Independence|convention]]. Hence $v = 0_V = \sum_{j=1}^0 \varphi_j(v)v_j$.

### General Case ($n \ge 1$)
Suppose $n \ge 1$. Because $v_1, \dots, v_n$ is a basis of $V$, the [[Proof of the Unique Representation Criterion for a Basis|Unique Representation Criterion for a Basis]] yields (unique) scalars $c_1, \dots, c_n \in \mathbb{F}$ such that:
$$
\begin{gather}
v = c_1 v_1 + \cdots + c_n v_n = \sum_{k=1}^n c_k v_k \tag{1}
\end{gather}
$$
Fix an arbitrary index $j \in \{1, \dots, n\}$. Applying the linear functional $\varphi_j \in \mathcal{L}(V, \mathbb{F})$ to step 1, invoking [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of linear combinations]], and substituting $\varphi_j(v_k) = 1_{\mathbb{F}}$ for $k = j$ and $\varphi_j(v_k) = 0_{\mathbb{F}}$ for $k \neq j$ yields:
$$
\begin{gather}
\varphi_j(v) = \varphi_j\!\left(\sum_{k=1}^n c_k v_k\right) = \sum_{k=1}^n c_k \varphi_j(v_k) = c_j \cdot 1_{\mathbb{F}} + \sum_{\substack{1 \le k \le n \\ k \neq j}} c_k \cdot 0_{\mathbb{F}} = c_j \tag{2}
\end{gather}
$$
Because step 2 holds for every $j \in \{1, \dots, n\}$, substituting $c_j = \varphi_j(v)$ back into step 1 establishes:
$$
\begin{gather}
v = \varphi_1(v)v_1 + \cdots + \varphi_n(v)v_n \tag{3}
\end{gather}
$$

---
# Proposition 2

### Boundary Case ($n = 0$)
Suppose $n = 0$, so the empty basis $()$ spans $V$, giving $V = \operatorname{span}(()) = \{0_V\}$ by the [[Chapter 1 - Span and Linear Independence|definition of the empty span]]. By [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero]], $\psi(0_V) = 0_{\mathbb{F}}$, so $\psi = 0_{V'}$ by [[Chapter 4 - Functions and Cardinality|function equality]]. Meanwhile, the empty linear combination $\sum_{j=1}^0 \psi(v_j)\varphi_j$ in $V'$ equals $0_{V'}$, matching $\psi$.

### General Case ($n \ge 1$)
Suppose $n \ge 1$. Because $V'$ is a vector space over $\mathbb{F}$ under [[Chapter 1 - Vector Space of Linear Maps|pointwise]] [[Proof of Vector Space Structure of the Space of Linear Maps|operations]], the linear combination $\eta := \psi(v_1)\varphi_1 + \cdots + \psi(v_n)\varphi_n$ belongs to $V'$. Let $v \in V$ be arbitrary. By Proposition 1 (step 3), $v = \sum_{j=1}^n \varphi_j(v)v_j$. Applying linearity of $\psi$ via [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of linear combinations]] together with pointwise addition and scalar multiplication in $V'$ gives:
$$
\begin{align}
\psi(v) &= \psi\!\left(\sum_{j=1}^n \varphi_j(v) v_j\right) = \sum_{j=1}^n \varphi_j(v) \psi(v_j) \\[2mm]
&= \sum_{j=1}^n \psi(v_j)\varphi_j(v) = \big(\psi(v_1)\varphi_1 + \cdots + \psi(v_n)\varphi_n\big)(v) = \eta(v) \tag{4}
\end{align}
$$
Because step 4 holds for every $v \in V$, [[Chapter 4 - Functions and Cardinality|function equality]] yields $\psi = \psi(v_1)\varphi_1 + \cdots + \psi(v_n)\varphi_n$.
$$\textbf{Q.E.D.}$$