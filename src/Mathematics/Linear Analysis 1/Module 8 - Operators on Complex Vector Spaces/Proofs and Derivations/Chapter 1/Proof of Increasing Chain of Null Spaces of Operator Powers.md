---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be an arbitrary (not necessarily finite-dimensional) vector space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2) := (x_2, 0_{\mathbb{F}})$—where $\operatorname{null} T^0 = \{(0_{\mathbb{F}}, 0_{\mathbb{F}})\}$, $\operatorname{null} T^1 = \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}))$, and $\operatorname{null} T^2 = \mathbb{F}^2$, each a $T$-invariant subspace of $\mathbb{F}^2$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

By the definition of operator powers ([[Chapter 1 - Invariant Subspaces]]), $T^0 = I_V$. Moreover, [[Proof of Exponent Laws for Linear Operators|every power]] $T^k$ ($k \ge 0$) belongs to $\mathcal{L}(V)$, so by [[Proof that the Null Space Is a Subspace|the subspace property of the null space]], $\operatorname{null} T^k$ is a subspace of $V$ for every nonnegative integer $k \ge 0$. Because $\operatorname{null} I_V = \{v \in V : I_V v = 0_V\} = \{0_V\}$ ([[Chapter 2 - Null Spaces and Ranges]]), it follows that
$$
\begin{gather}
\{0_V\} = \operatorname{null} T^0. \tag{1}
\end{gather}
$$
Now let $k \ge 0$ be an arbitrary nonnegative integer, and let $v \in \operatorname{null} T^k$ be arbitrary. By definition of the null space ([[Chapter 2 - Null Spaces and Ranges]]),
$$
\begin{gather}
T^k v = 0_V. \tag{2}
\end{gather}
$$
Using the exponent identity $T^{k+1} = T T^k = T^k T$, which holds for every integer $k \ge 0$ by [[Proof of Exponent Laws for Linear Operators|the exponent laws for linear operators]], together with step 2 and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] applied to $T \in \mathcal{L}(V)$ yields
$$
\begin{gather}
T^{k+1} v = (T T^k)(v) = T(T^k v) = T(0_V) = 0_V. \tag{3}
\end{gather}
$$
Step 3 places $v \in \operatorname{null} T^{k+1}$. Using the same identity $T^k T = T^{k+1}$ and step 3 also yields
$$
\begin{gather}
T^k(Tv) = (T^k T)(v) = T^{k+1} v = 0_V, \tag{4}
\end{gather}
$$
which places $Tv \in \operatorname{null} T^k$. Because $v \in \operatorname{null} T^k$ was arbitrary, both the nested inclusion $\operatorname{null} T^k \subseteq \operatorname{null} T^{k+1}$ and the $T$-invariance of the subspace $\operatorname{null} T^k$ hold for every integer $k \ge 0$. Combining these inclusions with step 1 establishes the increasing chain of $T$-invariant subspaces
$$
\begin{gather}
\{0_V\} = \operatorname{null} T^0 \subseteq \operatorname{null} T^1 \subseteq \operatorname{null} T^2 \subseteq \cdots \subseteq \operatorname{null} T^k \subseteq \operatorname{null} T^{k+1} \subseteq \cdots
\end{gather}
$$
$$\textbf{Q.E.D.}$$