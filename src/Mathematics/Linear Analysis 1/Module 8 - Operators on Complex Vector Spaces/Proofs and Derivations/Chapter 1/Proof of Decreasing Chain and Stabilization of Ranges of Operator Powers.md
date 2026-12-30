---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$. For Part 3, assume in addition that $V$ is finite-dimensional with $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]). Taking $V = \mathbb{F}^3$ ($n = 3$) over $\mathbb{F}$ (by the [[Proof of Algebraic Properties of Fn|algebraic properties of coordinate spaces]]) with $T(x_1, x_2, x_3) := (x_2, 0_{\mathbb{F}}, x_3)$—where $\operatorname{range} T^0 = \mathbb{F}^3 \supsetneq \operatorname{range} T^1 = \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}, 0_{\mathbb{F}}), (0_{\mathbb{F}}, 0_{\mathbb{F}}, 1_{\mathbb{F}})) \supsetneq \operatorname{range} T^2 = \operatorname{span}((0_{\mathbb{F}}, 0_{\mathbb{F}}, 1_{\mathbb{F}})) = \operatorname{range} T^k$ for all $k \ge 2$, matching $\operatorname{null} T^0 = \{0_V\} \subsetneq \operatorname{null} T^1 = \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}, 0_{\mathbb{F}})) \subsetneq \operatorname{null} T^2 = \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}, 0_{\mathbb{F}}), (0_{\mathbb{F}}, 1_{\mathbb{F}}, 0_{\mathbb{F}})) = \operatorname{null} T^k$ for all $k \ge 2$—supplies an explicit non-degenerate witness satisfying the hypotheses of all three parts simultaneously.

---
# Proposition 1
By the [[Proof of Exponent Laws for Linear Operators|exponent laws for linear operators]], every nonnegative power $T^k$ ($k \ge 0$) belongs to $\mathcal{L}(V)$ and satisfies $T^0 = I_V$ as well as $T T^k = T^k T = T^{k+1}$. Consequently, because [[Proof that the Range Is a Subspace|the range is a subspace]], $\operatorname{range} T^k$ is a subspace of $V$ for every integer $k \ge 0$. Moreover, since $I_V v = v$ for every $v \in V$, the definition of [[Chapter 2 - Null Spaces and Ranges|the range]] yields $\operatorname{range} T^0 = \operatorname{range} I_V = V$.

Now let $k \ge 0$ be an arbitrary nonnegative integer. To verify $T$-invariance of $\operatorname{range} T^k$, let $u \in \operatorname{range} T^k$ be arbitrary, so there exists $v \in V$ such that $u = T^k v$. Using $T T^k = T^{k+1} = T^k T$ gives
$$
\begin{gather}
Tu = T(T^k v) = T^{k+1} v = T^k(Tv). \tag{1}
\end{gather}
$$
Because $Tv \in V$, step 1 places $Tu \in \operatorname{range} T^k$, proving that $\operatorname{range} T^k$ is a $T$-invariant subspace of $V$ (consistent with the [[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials|invariance of ranges under operator polynomials]] applied to $p(z) = z^k$ and $q(z) = z$).

Next, let $w \in \operatorname{range} T^{k+1}$ be arbitrary, so there exists $v \in V$ such that $w = T^{k+1} v$. Using $T^{k+1} = T^k T$ yields
$$
\begin{gather}
w = T^{k+1} v = (T^k T)(v) = T^k(Tv). \tag{2}
\end{gather}
$$
Because $Tv \in V$, step 2 places $w \in \operatorname{range} T^k$. As $w \in \operatorname{range} T^{k+1}$ was arbitrary, $\operatorname{range} T^{k+1} \subseteq \operatorname{range} T^k$ holds for every integer $k \ge 0$, establishing the decreasing chain of $T$-invariant subspaces
$$
\begin{gather}
V = \operatorname{range} T^0 \supseteq \operatorname{range} T^1 \supseteq \operatorname{range} T^2 \supseteq \dots \supseteq \operatorname{range} T^k \supseteq \operatorname{range} T^{k+1} \supseteq \dots. \tag{3}
\end{gather}
$$
In addition, by induction on $r - k \ge 0$ using transitivity of set inclusion and the one-step inclusion in step 3, $\operatorname{range} T^r \subseteq \operatorname{range} T^k$ holds for all integers $r \ge k \ge 0$.

---
# Proposition 2
Suppose there exists a nonnegative integer $m \ge 0$ such that $\operatorname{range} T^m = \operatorname{range} T^{m+1}$. First, establish the one-step propagation property: for any integer $j \ge 0$, if $\operatorname{range} T^j = \operatorname{range} T^{j+1}$, then $\operatorname{range} T^{j+1} = \operatorname{range} T^{j+2}$. By step 3 of Proposition 1, $\operatorname{range} T^{j+2} \subseteq \operatorname{range} T^{j+1}$. Conversely, let $w \in \operatorname{range} T^{j+1}$ be arbitrary, so there exists $v \in V$ such that $w = T^{j+1} v = T(T^j v)$ by the [[Proof of Exponent Laws for Linear Operators|exponent laws for linear operators]]. Because $T^j v \in \operatorname{range} T^j$ and $\operatorname{range} T^j = \operatorname{range} T^{j+1}$, there exists $u \in V$ such that $T^j v = T^{j+1} u$. Applying $T$ and invoking $T T^{j+1} = T^{j+2}$ gives
$$
\begin{gather}
w = T(T^j v) = T(T^{j+1} u) = T^{j+2} u \in \operatorname{range} T^{j+2}. \tag{4}
\end{gather}
$$
Because $w \in \operatorname{range} T^{j+1}$ was arbitrary, step 4 yields $\operatorname{range} T^{j+1} \subseteq \operatorname{range} T^{j+2}$, and hence $\operatorname{range} T^{j+1} = \operatorname{range} T^{j+2}$.

It is now proved by induction on $k \ge m$ that $\operatorname{range} T^k = \operatorname{range} T^{k+1} = \operatorname{range} T^m$ for every integer $k \ge m$. For the base case $k = m$, $\operatorname{range} T^m = \operatorname{range} T^{m+1}$ holds by hypothesis and $\operatorname{range} T^m = \operatorname{range} T^m$ holds identically. For the inductive step, fix an integer $k \ge m$ and assume that $\operatorname{range} T^k = \operatorname{range} T^{k+1} = \operatorname{range} T^m$. Applying the one-step propagation property with $j = k$ to $\operatorname{range} T^k = \operatorname{range} T^{k+1}$ gives $\operatorname{range} T^{k+1} = \operatorname{range} T^{k+2}$; combining this with $\operatorname{range} T^{k+1} = \operatorname{range} T^m$ yields $\operatorname{range} T^{k+1} = \operatorname{range} T^{k+2} = \operatorname{range} T^m$. Induction therefore concludes that $\operatorname{range} T^k = \operatorname{range} T^m$ for every integer $k \ge m$.

---
# Proposition 3
Assume that $V$ is finite-dimensional with $n := \dim V \ge 0$, and let $k \ge 0$ be an arbitrary nonnegative integer. Because $T^k, T^{k+1} \in \mathcal{L}(V)$ (by the [[Proof of Exponent Laws for Linear Operators|exponent laws for linear operators]]) and $V$ is finite-dimensional, the [[Proof of the Fundamental Theorem of Linear Maps|Fundamental Theorem of Linear Maps]] guarantees that $\operatorname{null} T^k$, $\operatorname{range} T^k$, $\operatorname{null} T^{k+1}$, and $\operatorname{range} T^{k+1}$ are finite-dimensional subspaces of $V$ satisfying
$$
\begin{gather}
\dim \operatorname{null} T^k + \dim \operatorname{range} T^k = \dim V = \dim \operatorname{null} T^{k+1} + \dim \operatorname{range} T^{k+1}. \tag{5}
\end{gather}
$$
Rearranging step 5 yields the numerical equivalence
$$
\begin{gather}
\dim \operatorname{null} T^k = \dim \operatorname{null} T^{k+1} \iff \dim \operatorname{range} T^k = \dim \operatorname{range} T^{k+1}. \tag{6}
\end{gather}
$$
By the [[Proof of Increasing Chain of Null Spaces of Operator Powers|increasing chain of null spaces of operator powers]] and the fact that [[Proof that the Null Space Is a Subspace|the null space is a subspace]], $\operatorname{null} T^k$ is a subspace of the finite-dimensional space $\operatorname{null} T^{k+1}$ (since both inherit their vector-space operations from $V$). Therefore, equality $\operatorname{null} T^k = \operatorname{null} T^{k+1}$ implies $\dim \operatorname{null} T^k = \dim \operatorname{null} T^{k+1}$, and conversely $\dim \operatorname{null} T^k = \dim \operatorname{null} T^{k+1}$ forces $\operatorname{null} T^k = \operatorname{null} T^{k+1}$ because a [[Proof that a Subspace of Full Dimension Equals the Ambient Space|subspace of full dimension equals the ambient space]]. Dually, by Proposition 1, $\operatorname{range} T^{k+1}$ is a subspace of the finite-dimensional space $\operatorname{range} T^k$, so $\operatorname{range} T^k = \operatorname{range} T^{k+1}$ holds if and only if $\dim \operatorname{range} T^k = \dim \operatorname{range} T^{k+1}$ (again using equality of a subspace of full dimension with its ambient space for the converse). Combining these two equivalences with step 6 establishes that for every integer $k \ge 0$,
$$
\begin{gather}
\operatorname{null} T^k = \operatorname{null} T^{k+1} \iff \operatorname{range} T^k = \operatorname{range} T^{k+1}. \tag{7}
\end{gather}
$$

Define the index sets $S_{\mathrm{null}} := \{k \in \mathbb{Z}_{\ge 0} : \operatorname{null} T^k = \operatorname{null} T^{k+1}\}$ and $S_{\mathrm{range}} := \{k \in \mathbb{Z}_{\ge 0} : \operatorname{range} T^k = \operatorname{range} T^{k+1}\}$. By step 7, $S_{\mathrm{range}} = S_{\mathrm{null}}$. By the [[Proof of Stabilization of Null Spaces at Ambient Dimension|stabilization of null spaces at ambient dimension]], $n \in S_{\mathrm{null}}$, so $S_{\mathrm{null}}$ is a nonempty set of nonnegative integers containing $n$. By the well-ordering principle, $S_{\mathrm{null}}$ possesses a unique smallest element $m \in \{0, 1, \dots, n\}$ (the ascent of $T$). Because $S_{\mathrm{range}} = S_{\mathrm{null}}$, the set $S_{\mathrm{range}}$ has the exact same minimal element $m \in \{0, 1, \dots, n\}$: for every integer $j$ with $0 \le j < m$, $j \notin S_{\mathrm{range}}$ and step 3 of Proposition 1 yield $\operatorname{range} T^j \supsetneq \operatorname{range} T^{j+1}$, whereas $\operatorname{range} T^m = \operatorname{range} T^{m+1}$.

Applying Proposition 2 at this index $m$ gives $\operatorname{range} T^k = \operatorname{range} T^m$ for every integer $k \ge m$. In particular, because $m \le n$, every integer $k \ge n$ satisfies $k \ge m$ and hence $\operatorname{range} T^k = \operatorname{range} T^m = \operatorname{range} T^n$:
$$
\begin{gather}
\operatorname{range} T^n = \operatorname{range} T^{n+1} = \operatorname{range} T^{n+2} = \dots = \operatorname{range} T^k \qquad \text{for all } k \ge n. \tag{8}
\end{gather}
$$
Step 8 completes the proof.
$$\textbf{Q.E.D.}$$