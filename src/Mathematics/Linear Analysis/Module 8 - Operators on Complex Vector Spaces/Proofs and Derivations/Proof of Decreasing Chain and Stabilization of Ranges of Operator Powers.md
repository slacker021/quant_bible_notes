---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a vector space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). For Part 3, assume in addition that $V$ is finite-dimensional with $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]). Taking $V = \mathbb{F}^3$ ($n = 3$) over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2, x_3) := (x_2, 0_{\mathbb{F}}, x_3)$—where $\operatorname{range} T^0 = \mathbb{F}^3 \supsetneq \operatorname{range} T^1 = \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}, 0_{\mathbb{F}}), (0_{\mathbb{F}}, 0_{\mathbb{F}}, 1_{\mathbb{F}})) \supsetneq \operatorname{range} T^2 = \operatorname{span}((0_{\mathbb{F}}, 0_{\mathbb{F}}, 1_{\mathbb{F}})) = \operatorname{range} T^k$ for all $k \ge 2$—supplies an explicit non-degenerate witness satisfying the hypotheses of all three parts simultaneously.

---
### Part 1 (Decreasing Chain of Ranges)
By definition of operator powers ([[Proof of Exponent Laws for Linear Operators]]), $T^0 = I_V$. Because $I_V v = v$ for every $v \in V$, it follows that $\operatorname{range} T^0 = \operatorname{range} I_V = V$ ([[Chapter 2 - Null Spaces and Ranges]]).

Now let $k \ge 0$ be an arbitrary nonnegative integer, and let $w \in \operatorname{range} T^{k+1}$ be arbitrary. By definition of the range ([[Chapter 2 - Null Spaces and Ranges]]), there exists $v \in V$ such that $w = T^{k+1} v$. Using the exponent law $T^{k+1} = T^k \circ T$ ([[Proof of Exponent Laws for Linear Operators]]) yields
$$
\begin{gather}
w = T^{k+1} v = (T^k \circ T)(v) = T^k(Tv). \tag{1}
\end{gather}
$$
Because $Tv \in V$, step 1 places $w \in \operatorname{range} T^k$. As $w \in \operatorname{range} T^{k+1}$ was arbitrary, $\operatorname{range} T^{k+1} \subseteq \operatorname{range} T^k$ holds for every integer $k \ge 0$, establishing the decreasing chain
$$
\begin{gather}
V = \operatorname{range} T^0 \supseteq \operatorname{range} T^1 \supseteq \operatorname{range} T^2 \supseteq \dots \supseteq \operatorname{range} T^k \supseteq \operatorname{range} T^{k+1} \supseteq \dots \tag{2}
\end{gather}
$$

---
### Part 2 (Stabilization Propagation in Arbitrary Dimension)
Suppose there exists a nonnegative integer $m \ge 0$ such that $\operatorname{range} T^m = \operatorname{range} T^{m+1}$. First, establish the one-step propagation property: for any integer $j \ge 0$, if $\operatorname{range} T^j = \operatorname{range} T^{j+1}$, then $\operatorname{range} T^{j+1} = \operatorname{range} T^{j+2}$. By step 2 of Part 1, $\operatorname{range} T^{j+2} \subseteq \operatorname{range} T^{j+1}$. Conversely, let $w \in \operatorname{range} T^{j+1}$ be arbitrary, so there exists $v \in V$ such that $w = T^{j+1} v = T(T^j v)$ ([[Proof of Exponent Laws for Linear Operators]]). Because $T^j v \in \operatorname{range} T^j$ and $\operatorname{range} T^j = \operatorname{range} T^{j+1}$, there exists $u \in V$ such that $T^j v = T^{j+1} u$. Applying $T$ and invoking [[Proof of Exponent Laws for Linear Operators]] gives
$$
\begin{gather}
w = T(T^j v) = T(T^{j+1} u) = T^{j+2} u \in \operatorname{range} T^{j+2}. \tag{3}
\end{gather}
$$
Because $w \in \operatorname{range} T^{j+1}$ was arbitrary, step 3 yields $\operatorname{range} T^{j+1} \subseteq \operatorname{range} T^{j+2}$, and hence $\operatorname{range} T^{j+1} = \operatorname{range} T^{j+2}$.

By mathematical induction on $k \ge m$—with base case $k = m$ given by $\operatorname{range} T^m = \operatorname{range} T^{m+1}$ and inductive step given by the one-step propagation property—it follows that $\operatorname{range} T^k = \operatorname{range} T^m$ for every integer $k \ge m$.

---
### Part 3 (Stabilization at Ambient Dimension in Finite-Dimensional Spaces)
Assume $V$ is finite-dimensional with $n := \dim V \ge 0$, and let $k \ge n$ be an arbitrary integer. By [[Proof of Stabilization of Null Spaces at Ambient Dimension]],
$$
\begin{gather}
\operatorname{null} T^k = \operatorname{null} T^n. \tag{4}
\end{gather}
$$
Because $T^k, T^n \in \mathcal{L}(V)$ ([[Proof of Exponent Laws for Linear Operators]]), [[Proof of the Fundamental Theorem of Linear Maps]] applies to both operators and, together with step 4, yields
$$
\begin{gather}
\dim \operatorname{range} T^k = \dim V - \dim \operatorname{null} T^k = \dim V - \dim \operatorname{null} T^n = \dim \operatorname{range} T^n. \tag{5}
\end{gather}
$$
By step 2 of Part 1, $\operatorname{range} T^k \subseteq \operatorname{range} T^n$ (since $k \ge n$). Moreover, $\operatorname{range} T^n$ is a subspace of $V$ ([[Proof that the Range Is a Subspace]]) and is therefore finite-dimensional ([[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]]), with $\operatorname{range} T^k$ as a subspace of $\operatorname{range} T^n$. Applying [[Proof that a Subspace of Full Dimension Equals the Ambient Space]] together with step 5 forces $\operatorname{range} T^k = \operatorname{range} T^n$ for every integer $k \ge n$, that is, $\operatorname{range} T^n = \operatorname{range} T^{n+1} = \operatorname{range} T^{n+2} = \dots$.
$$\textbf{Q.E.D.}$$