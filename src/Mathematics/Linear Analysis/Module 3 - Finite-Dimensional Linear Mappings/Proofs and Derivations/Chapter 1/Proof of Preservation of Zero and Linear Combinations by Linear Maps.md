---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$, and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. Taking $V = \mathbb{F}^2$ and $W = \mathbb{F}$ as [[Proof of Algebraic Properties of Fn|vector spaces over $\mathbb{F}$]] with the projection $T(x_1, x_2) := x_1$—which satisfies $T((x_1, x_2) + (y_1, y_2)) = x_1 + y_1 = T(x_1, x_2) + T(y_1, y_2)$ and $T(\lambda(x_1, x_2)) = \lambda x_1 = \lambda T(x_1, x_2)$—together with $v = (1_{\mathbb{F}}, 0_{\mathbb{F}}) \in V$ ($T v = 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$) supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
# Proposition 1
By the additive identity axiom in $V$, $0_V + 0_V = 0_V$. Applying the [[Chapter 1 - Vector Space of Linear Maps|additivity property]] of $T$ yields:
$$
\begin{gather}
T(0_V) = T(0_V + 0_V) = T(0_V) + T(0_V) \tag{1}
\end{gather}
$$
Because $T(0_V) \in W$, [[Proof of Uniqueness of Additive Identity and Inverses|uniqueness of additive inverses]] guarantees the existence of a unique additive inverse $-(T(0_V)) \in W$. Adding $-(T(0_V))$ to both sides of step 1 and applying associativity of addition and the additive identity axiom in $W$ produces:
$$
\begin{align}
0_W &= T(0_V) + (-(T(0_V))) \\[2mm]
&= (T(0_V) + T(0_V)) + (-(T(0_V))) \\[2mm]
&= T(0_V) + (T(0_V) + (-(T(0_V)))) \\[2mm]
&= T(0_V) + 0_W \\[2mm]
&= T(0_V) \tag{2}
\end{align}
$$
Step 2 establishes that $T(0_V) = 0_W$.

---
# Proposition 2
Let $v \in V$ be arbitrary, and let $-v \in V$ denote its [[Proof of Uniqueness of Additive Identity and Inverses|unique additive inverse]] in $V$. Applying the defining additive inverse identity $v + (-v) = 0_V$, [[Chapter 1 - Vector Space of Linear Maps|additivity]] of $T$, and Proposition 1 yields:
$$
\begin{gather}
T(v) + T(-v) = T(v + (-v)) = T(0_V) = 0_W \tag{3}
\end{gather}
$$
Step 3 shows that $T(-v) \in W$ satisfies the defining equation for an additive inverse of $T(v)$ in $W$. By [[Proof of Uniqueness of Additive Identity and Inverses|uniqueness of additive inverses]], the additive inverse of $T(v)$ in $W$ is unique, forcing $T(-v) = -T(v)$ for every $v \in V$.

---
# Proposition 3
First consider the boundary case $m = 0$. By convention, the empty linear combination $\sum_{k=1}^0 c_k v_k$ in $V$ evaluates to $0_V$, and the empty linear combination $\sum_{k=1}^0 c_k T(v_k)$ in $W$ evaluates to $0_W$. Proposition 1 gives:
$$
\begin{gather}
T\left(\sum_{k=1}^0 c_k v_k\right) = T(0_V) = 0_W = \sum_{k=1}^0 c_k T(v_k) \tag{4}
\end{gather}
$$
Step 4 establishes the claim for $m = 0$.

Now define $E \subseteq \mathbb{N}$ to be the set of all positive integers $m \in \mathbb{N}$ such that for every choice of scalars $c_1, \dots, c_m \in \mathbb{F}$ and vectors $v_1, \dots, v_m \in V$,
$$
\begin{gather}
T\left(\sum_{k=1}^m c_k v_k\right) = \sum_{k=1}^m c_k T(v_k) \tag{5}
\end{gather}
$$

- **Base Case ($m = 1$):** For any $c_1 \in \mathbb{F}$ and $v_1 \in V$, [[Chapter 1 - Vector Space of Linear Maps|homogeneity]] of $T$ yields $T(c_1 v_1) = c_1 T(v_1)$, placing $1 \in E$.
- **Inductive Step:** Fix $m \in E$, and let $c_1, \dots, c_{m+1} \in \mathbb{F}$ and $v_1, \dots, v_{m+1} \in V$ be arbitrary. Applying associativity of addition in $V$, additivity of $T$, step 5 (because $m \in E$), and homogeneity of $T$ yields:
$$
\begin{align}
T\left(\sum_{k=1}^{m+1} c_k v_k\right) &= T\left(\left(\sum_{k=1}^m c_k v_k\right) + c_{m+1} v_{m+1}\right) \\[2mm]
&= T\left(\sum_{k=1}^m c_k v_k\right) + T(c_{m+1} v_{m+1}) \\[2mm]
&= \sum_{k=1}^m c_k T(v_k) + c_{m+1} T(v_{m+1}) \\[2mm]
&= \sum_{k=1}^{m+1} c_k T(v_k) \tag{6}
\end{align}
$$
Step 6 places $m + 1 \in E$.

By [[Proof that Induction Works|mathematical induction]], $E = \mathbb{N}$. Combining this with step 4 proves that $T(\sum_{k=1}^m c_k v_k) = \sum_{k=1}^m c_k T(v_k)$ for every integer $m \ge 0$, all scalars $c_1, \dots, c_m \in \mathbb{F}$, and all vectors $v_1, \dots, v_m \in V$.
$$\textbf{Q.E.D.}$$
