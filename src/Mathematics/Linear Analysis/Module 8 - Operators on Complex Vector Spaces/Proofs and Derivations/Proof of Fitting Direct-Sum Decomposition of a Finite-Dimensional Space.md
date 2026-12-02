---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional vector space over $\mathbb{F}$ of dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]) with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = \mathbb{F}^2$ ($n = 2$) over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2) := (0_{\mathbb{F}}, x_2)$—where $\operatorname{null} T^2 = \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}))$, $\operatorname{range} T^2 = \operatorname{span}((0_{\mathbb{F}}, 1_{\mathbb{F}}))$, and $\mathbb{F}^2 = \operatorname{null} T^2 \oplus \operatorname{range} T^2$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

By [[Proof that the Null Space Is a Subspace]] and [[Proof that the Range Is a Subspace]], both $\operatorname{null} T^n$ and $\operatorname{range} T^n$ are subspaces of $V$, and by [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]], both are finite-dimensional.

First prove that $\operatorname{null} T^n \cap \operatorname{range} T^n = \{0_V\}$. Because $\operatorname{null} T^n \cap \operatorname{range} T^n$ is a subspace of $V$ ([[Chapter 3 - Subspaces, Sums, and Direct Sums]]), $0_V \in \operatorname{null} T^n \cap \operatorname{range} T^n$, so $\{0_V\} \subseteq \operatorname{null} T^n \cap \operatorname{range} T^n$. Conversely, let $v \in \operatorname{null} T^n \cap \operatorname{range} T^n$ be arbitrary. Because $v \in \operatorname{range} T^n$, there exists $u \in V$ such that $v = T^n u$ ([[Chapter 2 - Null Spaces and Ranges]]). Because $v \in \operatorname{null} T^n$, $T^n v = 0_V$. Combining these two relations with the exponent law $T^{2n} = T^n \circ T^n$ ([[Proof of Exponent Laws for Linear Operators]]) yields
$$
\begin{gather}
T^{2n} u = (T^n \circ T^n)(u) = T^n(T^n u) = T^n v = 0_V. \tag{1}
\end{gather}
$$
Step 1 places $u \in \operatorname{null} T^{2n}$. Because $2n \ge n$, [[Proof of Stabilization of Null Spaces at Ambient Dimension]] implies $\operatorname{null} T^{2n} = \operatorname{null} T^n$. Hence $u \in \operatorname{null} T^n$, which means $v = T^n u = 0_V$. Because $v \in \operatorname{null} T^n \cap \operatorname{range} T^n$ was arbitrary, $\operatorname{null} T^n \cap \operatorname{range} T^n \subseteq \{0_V\}$, establishing
$$
\begin{gather}
\operatorname{null} T^n \cap \operatorname{range} T^n = \{0_V\}. \tag{2}
\end{gather}
$$

Next prove that $\operatorname{null} T^n + \operatorname{range} T^n = V$. Because $\operatorname{null} T^n$ and $\operatorname{range} T^n$ are subspaces of $V$, their sum $\operatorname{null} T^n + \operatorname{range} T^n$ is a subspace of $V$ ([[Chapter 3 - Subspaces, Sums, and Direct Sums]]). Applying [[Proof of the Dimension Formula for the Sum of Two Subspaces]], [[Proof of the Fundamental Theorem of Linear Maps]] to $T^n \in \mathcal{L}(V)$, and step 2 (noting that $\dim \{0_V\} = 0$; [[Chapter 3 - Dimension]]) gives
$$
\begin{align}
\dim(\operatorname{null} T^n + \operatorname{range} T^n) &= \dim \operatorname{null} T^n + \dim \operatorname{range} T^n - \dim(\operatorname{null} T^n \cap \operatorname{range} T^n) \\[2mm]
&= \dim V - 0 = \dim V. \tag{3}
\end{align}
$$
Because $\operatorname{null} T^n + \operatorname{range} T^n$ is a subspace of the finite-dimensional space $V$ satisfying step 3, [[Proof that a Subspace of Full Dimension Equals the Ambient Space]] yields
$$
\begin{gather}
\operatorname{null} T^n + \operatorname{range} T^n = V. \tag{4}
\end{gather}
$$
Combining step 2 and step 4 via the two-subspace direct-sum criterion ([[Proof of Subadditivity of Dimension and Direct-Sum Equality Criterion]]; [[Chapter 3 - Subspaces, Sums, and Direct Sums]]) establishes the Fitting direct-sum decomposition
$$
\begin{gather}
V = \operatorname{null} T^n \oplus \operatorname{range} T^n. \tag{5}
\end{gather}
$$
(In the boundary case $n = 0$, $V = \{0_V\}$ and $T^0 = I_V$, so $\operatorname{null} T^0 = \{0_V\}$, $\operatorname{range} T^0 = \{0_V\}$, and $\{0_V\} = \{0_V\} \oplus \{0_V\}$ holds consistently with step 5.)
$$\textbf{Q.E.D.}$$