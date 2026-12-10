---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$ and dimension $n := \dim V \ge 1$ (well-defined by [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|the existence of a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]]). Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn|a standard vector space]] with $\dim V = 2$) with the $1$-dimensional subspaces $V_1 = \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}))$ and $V_2 = \operatorname{span}((0_{\mathbb{F}}, 1_{\mathbb{F}}))$ satisfying $\mathbb{F}^2 = V_1 \oplus V_2$ supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Construction of the $1$-Dimensional Subspaces
By [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|the existence of a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]], $V$ possesses a basis $v_1, \dots, v_n$ of length $n \ge 1$. For each $k \in \{1, \dots, n\}$, define:
$$
\begin{gather}
V_k := \operatorname{span}(v_k) \tag{1}
\end{gather}
$$
Each $V_k$ is [[Proof that Span is the Smallest Containing Subspace|a subspace of $V$]], and [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|every subspace of a finite-dimensional vector space is finite-dimensional]]. Because [[Proof of Elementary Characterizations of Linear Independence|every sublist of a linearly independent list is linearly independent]], the length-$1$ sublist $v_k$ of the linearly independent list $v_1, \dots, v_n$ is linearly independent in $V$, and hence linearly independent in $V_k$. Because $v_k$ also spans $V_k$ by step 1, $v_k$ is a basis of $V_k$ of length $1$, whence [[Proof of Invariance of Basis Length|invariance of basis length]] gives:
$$
\begin{gather}
\dim V_k = 1 \quad \forall k \in \{1, \dots, n\} \tag{2}
\end{gather}
$$

---
### Boundary Case ($n = 1$)
When $n = 1$, $v_1$ is a basis of $V$, so $V_1 = \operatorname{span}(v_1) = V$. Every vector $v \in V_1$ admits the unique $1$-term representation $v = u_1$ with $u_1 \in V_1$, so $V = V_1$ is a direct sum consisting of a single $1$-dimensional subspace.

---
### General Case ($n \ge 2$)
Assume henceforth that $n \ge 2$. First verify that $V = V_1 + \cdots + V_n$:
- Because $V_1, \dots, V_n$ are subspaces of $V$, [[Proof that Sum of Subspaces is the Smallest Containing Subspace|the sum of subspaces is a subspace of $V$]], yielding $V_1 + \cdots + V_n \subseteq V$.
- Conversely, [[Proof that Sum of Subspaces is the Smallest Containing Subspace|the sum $V_1 + \cdots + V_n$ is a subspace of $V$ containing $V_k$]] for every $k \in \{1, \dots, n\}$, while [[Proof that Span is the Smallest Containing Subspace|each span contains its generators]], placing $v_k \in \operatorname{span}(v_k) = V_k$ for each $k$. Thus $v_1, \dots, v_n \in V_1 + \cdots + V_n$, so [[Proof that Span is the Smallest Containing Subspace|minimality of the span]] gives $V = \operatorname{span}(v_1, \dots, v_n) \subseteq V_1 + \cdots + V_n$.

Combining both inclusions establishes:
$$
\begin{gather}
V = V_1 + \cdots + V_n \tag{3}
\end{gather}
$$
Because $V_1, \dots, V_n$ are finite-dimensional subspaces of $V$, step 2 and step 3 yield:
$$
\begin{gather}
\dim(V_1 + \cdots + V_n) = \dim V = n = \sum_{k=1}^n 1 = \sum_{k=1}^n \dim V_k \tag{4}
\end{gather}
$$
Applying [[Proof of Subadditivity of Dimension and Direct-Sum Equality Criterion|the dimension criterion for direct sums]] to step 4 (equivalently, applying [[Proof of Zero-Representation Criterion for Direct Sums|the zero-representation criterion for direct sums]] to any $u_1 + \cdots + u_n = 0_V$ with $u_k = a_k v_k \in V_k$, which forces $a_1 = \cdots = a_n = 0_{\mathbb{F}}$ by linear independence of $v_1, \dots, v_n$ and [[Proof of Elementary Arithmetic Properties of Vector Spaces|$u_k = 0_V$]]) proves that $V_1 + \cdots + V_n$ is a direct sum. Together with step 3, this establishes $V = V_1 \oplus \cdots \oplus V_n$.
$$\textbf{Q.E.D.}$$