---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be an arbitrary (not necessarily finite-dimensional) vector space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), and let $m \ge 0$ be a nonnegative integer such that $\operatorname{null} T^m = \operatorname{null} T^{m+1}$. Taking $V = \mathbb{F}^3$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2, x_3) := (x_2, 0_{\mathbb{F}}, x_3)$ and $m = 2$—where $\operatorname{null} T^0 = \{0_V\} \subsetneq \operatorname{null} T^1 = \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}, 0_{\mathbb{F}})) \subsetneq \operatorname{null} T^2 = \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}, 0_{\mathbb{F}}), (0_{\mathbb{F}}, 1_{\mathbb{F}}, 0_{\mathbb{F}})) = \operatorname{null} T^3$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

First, establish the one-step propagation property: for any nonnegative integer $j \ge 0$, if $\operatorname{null} T^j = \operatorname{null} T^{j+1}$, then $\operatorname{null} T^{j+1} = \operatorname{null} T^{j+2}$. By [[Proof of Increasing Chain of Null Spaces of Operator Powers]], the inclusion
$$
\begin{gather}
\operatorname{null} T^{j+1} \subseteq \operatorname{null} T^{j+2} \tag{1}
\end{gather}
$$
holds. For the reverse inclusion, let $v \in \operatorname{null} T^{j+2}$ be arbitrary, so $T^{j+2} v = 0_V$ ([[Chapter 2 - Null Spaces and Ranges]]). Applying the exponent laws $T^{j+2} = T^{j+1} \circ T = T^j \circ T$ with $T$ shifted across powers ([[Proof of Exponent Laws for Linear Operators]]) gives
$$
\begin{gather}
T^{j+1}(Tv) = (T^{j+1} \circ T)(v) = T^{j+2} v = 0_V. \tag{2}
\end{gather}
$$
Step 2 places $Tv \in \operatorname{null} T^{j+1}$. Using the assumption $\operatorname{null} T^{j+1} = \operatorname{null} T^j$ yields $Tv \in \operatorname{null} T^j$, whence [[Proof of Exponent Laws for Linear Operators]] gives
$$
\begin{gather}
T^{j+1} v = (T^j \circ T)(v) = T^j(Tv) = 0_V. \tag{3}
\end{gather}
$$
Step 3 places $v \in \operatorname{null} T^{j+1}$. Because $v \in \operatorname{null} T^{j+2}$ was arbitrary, $\operatorname{null} T^{j+2} \subseteq \operatorname{null} T^{j+1}$, which together with step 1 establishes $\operatorname{null} T^{j+1} = \operatorname{null} T^{j+2}$.

Now prove by induction on $k \ge m$ that $\operatorname{null} T^k = \operatorname{null} T^{k+1} = \operatorname{null} T^m$:
- *Base Case ($k = m$):* The equality $\operatorname{null} T^m = \operatorname{null} T^{m+1}$ holds by hypothesis, and $\operatorname{null} T^m = \operatorname{null} T^m$ holds by reflexivity of set equality.
- *Inductive Step:* Assume $\operatorname{null} T^k = \operatorname{null} T^{k+1} = \operatorname{null} T^m$ for a fixed integer $k \ge m$. Applying the one-step propagation property proved above with $j = k$ yields $\operatorname{null} T^{k+1} = \operatorname{null} T^{k+2}$. Combining this with the inductive hypothesis $\operatorname{null} T^{k+1} = \operatorname{null} T^m$ gives $\operatorname{null} T^{k+1} = \operatorname{null} T^{k+2} = \operatorname{null} T^m$.

By mathematical induction, $\operatorname{null} T^m = \operatorname{null} T^{m+1} = \operatorname{null} T^{m+2} = \dots$, so $\operatorname{null} T^k = \operatorname{null} T^m$ for every integer $k \ge m$.

Finally, by contraposition together with [[Proof of Increasing Chain of Null Spaces of Operator Powers]], if $\operatorname{null} T^k \subsetneq \operatorname{null} T^{k+1}$ for some integer $k \ge 1$, then $\operatorname{null} T^j \subsetneq \operatorname{null} T^{j+1}$ for every integer $j$ satisfying $0 \le j < k$: indeed, if equality $\operatorname{null} T^j = \operatorname{null} T^{j+1}$ held for some $0 \le j < k$, the stabilization result just proved with $m = j$ would force $\operatorname{null} T^k = \operatorname{null} T^{k+1}$, contradicting the strict inclusion at index $k$.
$$\textbf{Q.E.D.}$$