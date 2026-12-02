---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be an arbitrary (not necessarily finite-dimensional) vector space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2) := (x_2, 0_{\mathbb{F}})$—where $\operatorname{null} T^0 = \{(0_{\mathbb{F}}, 0_{\mathbb{F}})\}$, $\operatorname{null} T^1 = \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}))$, and $\operatorname{null} T^2 = \mathbb{F}^2$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

By definition of operator powers ([[Proof of Exponent Laws for Linear Operators]]), $T^0 = I_V$. Because $\operatorname{null} I_V = \{v \in V : I_V v = 0_V\} = \{0_V\}$ ([[Chapter 2 - Null Spaces and Ranges]]), it follows that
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
Using the recursive exponent identity $T^{k+1} = T \circ T^k$ ([[Proof of Exponent Laws for Linear Operators]]), step 2, and Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] applied to $T \in \mathcal{L}(V)$ yields
$$
\begin{gather}
T^{k+1} v = (T \circ T^k)(v) = T(T^k v) = T(0_V) = 0_V. \tag{3}
\end{gather}
$$
Step 3 places $v \in \operatorname{null} T^{k+1}$. Because $v \in \operatorname{null} T^k$ was arbitrary, $\operatorname{null} T^k \subseteq \operatorname{null} T^{k+1}$ holds for every integer $k \ge 0$. Combining this inclusion with step 1 establishes the increasing chain
$$
\begin{gather}
\{0_V\} = \operatorname{null} T^0 \subseteq \operatorname{null} T^1 \subseteq \operatorname{null} T^2 \subseteq \dots \subseteq \operatorname{null} T^k \subseteq \operatorname{null} T^{k+1} \subseteq \dots \tag{4}
\end{gather}
$$
$$\textbf{Q.E.D.}$$