---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ and $W$ be arbitrary (not necessarily finite-dimensional) vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$. Taking $V = \mathbb{F}^2$ and $W = \mathbb{F}$ over $\mathbb{F}$ as [[Proof of Algebraic Properties of Fn|standard coordinate spaces]] with $T(x_1, x_2) := x_1$, $U_1 = \{(0_{\mathbb{F}}, y) : y \in \mathbb{F}\}$, $U_2 = \{(x, 0_{\mathbb{F}}) : x \in \mathbb{F}\}$, $v = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, and $w = (0_{\mathbb{F}}, 1_{\mathbb{F}})$—where $\{x \in V : Tx = 1_{\mathbb{F}}\} = v + U_1$ and $(v + U_1) \cap (w + U_2) = \{(1_{\mathbb{F}}, 1_{\mathbb{F}})\} + \{0_V\}$—supplies an explicit non-degenerate witness satisfying the hypotheses of all four propositions simultaneously.

---
# Proposition 1

Suppose that $v, x \in V$ and that $U$ and $W$ are subspaces of $V$ satisfying:
$$
\begin{gather}
v + U = x + W \tag{1}
\end{gather}
$$
In the boundary cases $U = \{0_V\}$ or $V = \{0_V\}$: if $V = \{0_V\}$, then $U = \{0_V\} = W$; if $U = \{0_V\}$, then $\{v\} = x + W$, forcing $x + w = v$ for every $w \in W$, so every $w \in W$ equals $v - x$ (and since $0_V \in W$, $v - x = 0_V$, forcing $W = \{0_V\} = U$).

In general, because $U$ is a subspace of $V$, [[Proof of the Subspace Criterion|the subspace criterion]] ensures $0_V \in U$. Thus $v = v + 0_V \in v + U$. By step 1, $v \in x + W$, so there exists $w_0 \in W$ such that $v = x + w_0$, yielding:
$$
\begin{gather}
v - x = w_0 \in W \tag{2}
\end{gather}
$$
Applying [[Proof of Equality and Disjointness Criterion for Translates|the equality and disjointness criterion for translates]] to step 2 gives $v + W = x + W$. Combining this with step 1 yields:
$$
\begin{gather}
v + U = v + W \tag{3}
\end{gather}
$$
Let $u \in U$ be arbitrary. Then $v + u \in v + U = v + W$ by step 3, so there exists $w \in W$ such that $v + u = v + w$. Adding $-v$ to both sides using [[Proof of Uniqueness of Additive Identity and Inverses|uniqueness of additive inverses]] forces $u = w \in W$, proving $U \subseteq W$. By symmetry—interchanging $U$ and $W$ (with $v$ and $x$ interchanged) in step 3—every $w \in W$ satisfies $w \in U$, proving $W \subseteq U$. Therefore $U = W$.

---
# Proposition 2

### Part (a): Solution Set of $Tx = c$
Let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]] and $c \in W$, and define the solution set:
$$
\begin{gather}
S := \{x \in V : Tx = c\} \tag{4}
\end{gather}
$$
In the boundary cases $T = 0_{\mathcal{L}(V, W)}$ or $c = 0_W$: if $T = 0_{\mathcal{L}(V, W)}$ and $c \neq 0_W$, then $S = \emptyset$; if $T = 0_{\mathcal{L}(V, W)}$ and $c = 0_W$, then $S = V = 0_V + V = 0_V + \operatorname{null} T$; and if $c = 0_W$ for arbitrary $T$, then $S = \operatorname{null} T = 0_V + \operatorname{null} T$.

In general, under the law of excluded middle, either $S = \emptyset$ or $S \neq \emptyset$. If $S = \emptyset$, the claim holds immediately. Assume henceforth that $S \neq \emptyset$, and fix a vector $x_0 \in S$, so that $T x_0 = c$. By [[Proof that the Null Space Is a Subspace|the fact that the null space is a subspace]], $\operatorname{null} T$ is a subspace of $V$. Verify that $S = x_0 + \operatorname{null} T$ by double inclusion:
1. **Inclusion $S \subseteq x_0 + \operatorname{null} T$:** Let $x \in S$ be arbitrary, so $Tx = c = T x_0$. Applying additivity of $T$ and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of linear combinations by linear maps]] yields:
$$
\begin{gather}
T(x - x_0) = Tx - T x_0 = c - c = 0_W \tag{5}
\end{gather}
$$
   Step 5 places $u := x - x_0 \in \operatorname{null} T$, whence $x = x_0 + (x - x_0) = x_0 + u \in x_0 + \operatorname{null} T$.
2. **Inclusion $x_0 + \operatorname{null} T \subseteq S$:** Let $x \in x_0 + \operatorname{null} T$ be arbitrary, so $x = x_0 + u$ for some $u \in \operatorname{null} T$ (meaning $Tu = 0_W$). Applying additivity of $T$ gives:
$$
\begin{gather}
Tx = T(x_0 + u) = T x_0 + Tu = c + 0_W = c \tag{6}
\end{gather}
$$
   Step 6 places $x \in S$ by step 4.

Hence $S = x_0 + \operatorname{null} T$ is a translate of the subspace $\operatorname{null} T$ whenever $S \neq \emptyset$.

### Part (b): Solution Set of a System of Linear Equations
Let $m, n \in \mathbb{N}$ be positive integers, let $A_{j, k} \in \mathbb{F}$ ($1 \le j \le m$, $1 \le k \le n$), and let $c_1, \dots, c_m \in \mathbb{F}$. Consider the system of $m$ linear equations in $n$ unknowns $(x_1, \dots, x_n) \in \mathbb{F}^n$:
$$
\begin{gather}
\sum_{k=1}^n A_{1, k} x_k = c_1, \quad \dots, \quad \sum_{k=1}^n A_{m, k} x_k = c_m \tag{7}
\end{gather}
$$
Define $T : \mathbb{F}^n \to \mathbb{F}^m$ and $c \in \mathbb{F}^m$ by:
$$
\begin{gather}
T(x_1, \dots, x_n) := \left(\sum_{k=1}^n A_{1, k} x_k, \dots, \sum_{k=1}^n A_{m, k} x_k\right), \qquad c := (c_1, \dots, c_m) \tag{8}
\end{gather}
$$
By distributivity, commutativity, and associativity in the field $\mathbb{F}$, for all $x = (x_1, \dots, x_n), y = (y_1, \dots, y_n) \in \mathbb{F}^n$ and $\lambda \in \mathbb{F}$, the $j$-th coordinate of $T(x + y)$ is $\sum_{k=1}^n A_{j,k}(x_k + y_k) = \sum_{k=1}^n A_{j,k} x_k + \sum_{k=1}^n A_{j,k} y_k$, and the $j$-th coordinate of $T(\lambda x)$ is $\sum_{k=1}^n A_{j,k}(\lambda x_k) = \lambda \sum_{k=1}^n A_{j,k} x_k$. Thus $T \in \mathcal{L}(\mathbb{F}^n, \mathbb{F}^m)$ is a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. By step 7 and step 8, a tuple $x \in \mathbb{F}^n$ solves the system in step 7 if and only if $Tx = c$. Applying Part (a) to $T \in \mathcal{L}(\mathbb{F}^n, \mathbb{F}^m)$ and $c \in \mathbb{F}^m$ shows that the solution set $\{x \in \mathbb{F}^n : Tx = c\}$ is either the empty set or a translate of the subspace $\operatorname{null} T \subseteq \mathbb{F}^n$.

---
# Proposition 3

Let $A \subseteq V$ be a nonempty subset ($A \neq \emptyset$). In the boundary case where $A = \{a\}$ is a singleton, $A = a + \{0_V\}$ is a translate of the zero subspace $\{0_V\}$, and for $v = w = a$ and every $\lambda \in \mathbb{F}$, $\lambda a + (1_{\mathbb{F}} - \lambda)a = (\lambda + 1_{\mathbb{F}} - \lambda)a = 1_{\mathbb{F}} a = a \in A$.

### Forward Direction ($A$ is a Translate $\implies \lambda v + (1_{\mathbb{F}} - \lambda)w \in A$)
Assume that $A = a + U$ for some $a \in V$ and some subspace $U$ of $V$. Let $v, w \in A$ and $\lambda \in \mathbb{F}$ be arbitrary. Then there exist $u_1, u_2 \in U$ such that $v = a + u_1$ and $w = a + u_2$. Using vector distributivity, scalar distributivity, commutativity, associativity, and the multiplicative identity axiom in $V$ gives:
$$
\begin{align}
\lambda v + (1_{\mathbb{F}} - \lambda)w &= \lambda(a + u_1) + (1_{\mathbb{F}} - \lambda)(a + u_2) \\[2mm]
&= \big(\lambda a + (1_{\mathbb{F}} - \lambda)a\big) + \big(\lambda u_1 + (1_{\mathbb{F}} - \lambda)u_2\big) \\[2mm]
&= (\lambda + 1_{\mathbb{F}} - \lambda)a + \big(\lambda u_1 + (1_{\mathbb{F}} - \lambda)u_2\big) \\[2mm]
&= a + \big(\lambda u_1 + (1_{\mathbb{F}} - \lambda)u_2\big) \tag{9}
\end{align}
$$
Because $U$ is a subspace of $V$ containing $u_1$ and $u_2$, [[Proof of the Subspace Criterion|the subspace criterion]] gives $\lambda u_1 + (1_{\mathbb{F}} - \lambda)u_2 \in U$. Step 9 therefore places $\lambda v + (1_{\mathbb{F}} - \lambda)w \in a + U = A$.

### Converse Direction ($\lambda v + (1_{\mathbb{F}} - \lambda)w \in A \implies A$ is a Translate)
Assume conversely that $\lambda v + (1_{\mathbb{F}} - \lambda)w \in A$ for all $v, w \in A$ and all $\lambda \in \mathbb{F}$. Because $A \neq \emptyset$, fix an element $a \in A$, and define:
$$
\begin{gather}
U := \{x - a : x \in A\} \subseteq V \tag{10}
\end{gather}
$$
For every $x \in A$, $x = a + (x - a) \in a + U$, and for every $a + (x - a) \in a + U$ (with $x \in A$), $a + (x - a) = x \in A$; hence $A = a + U$. It remains to verify that $U$ is a subspace of $V$ via [[Proof of the Subspace Criterion|the subspace criterion]]:

1. **Additive Identity:** Because $a \in A$, step 10 gives $0_V = a - a \in U$.
2. **Closure under Scalar Multiplication:** Let $\lambda \in \mathbb{F}$ and $u \in U$ be arbitrary. By step 10, $u = x - a$ for some $x \in A$. Applying the hypothesis to $v = x \in A$, $w = a \in A$, and $\lambda \in \mathbb{F}$ yields $\lambda x + (1_{\mathbb{F}} - \lambda)a \in A$. Subtracting $a$ gives:
$$
\begin{gather}
\lambda u = \lambda(x - a) = \lambda x - \lambda a = \big(\lambda x + (1_{\mathbb{F}} - \lambda)a\big) - a \in U \tag{11}
\end{gather}
$$
3. **Closure under Addition:** Let $u_1, u_2 \in U$ be arbitrary, and write $u_1 = x_1 - a$ and $u_2 = x_2 - a$ with $x_1, x_2 \in A$. Because $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$, the scalar $2_{\mathbb{F}} := 1_{\mathbb{F}} + 1_{\mathbb{F}} \in \mathbb{F}$ is nonzero and possesses a multiplicative inverse $\frac{1}{2} := 2_{\mathbb{F}}^{-1} \in \mathbb{F}$ satisfying $1_{\mathbb{F}} - \frac{1}{2} = \frac{1}{2}$. Applying the hypothesis first to $v = x_1 \in A$, $w = x_2 \in A$, and $\lambda = \frac{1}{2}$ places:
$$
\begin{gather}
m := \frac{1}{2} x_1 + \left(1_{\mathbb{F}} - \frac{1}{2}\right) x_2 = \frac{1}{2}(x_1 + x_2) \in A \tag{12}
\end{gather}
$$
   Applying the hypothesis a second time to $v = m \in A$, $w = a \in A$, and $\lambda = 2_{\mathbb{F}}$ (with $1_{\mathbb{F}} - 2_{\mathbb{F}} = -1_{\mathbb{F}}$ and [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]]) places:
$$
\begin{gather}
2_{\mathbb{F}} m + (1_{\mathbb{F}} - 2_{\mathbb{F}})a = 2_{\mathbb{F}}\!\left(\frac{1}{2}(x_1 + x_2)\right) - a = (x_1 + x_2) - a \in A \tag{13}
\end{gather}
$$
   Using step 13 in step 10 gives:
$$
\begin{gather}
u_1 + u_2 = (x_1 - a) + (x_2 - a) = \big((x_1 + x_2) - a\big) - a \in U \tag{14}
\end{gather}
$$

By step 11, step 14, and $0_V \in U$, [[Proof of the Subspace Criterion|the subspace criterion]] establishes that $U$ is a subspace of $V$. Therefore $A = a + U$ is a translate of the subspace $U$.

---
# Proposition 4

Suppose that $A_1 = v + U_1$ and $A_2 = w + U_2$ for vectors $v, w \in V$ and subspaces $U_1, U_2$ of $V$. In the boundary case $V = \{0_V\}$, $U_1 = U_2 = \{0_V\}$, $v = w = 0_V$, and $A_1 \cap A_2 = 0_V + \{0_V\}$.

In general, under the law of excluded middle, either $A_1 \cap A_2 = \emptyset$ or $A_1 \cap A_2 \neq \emptyset$. If $A_1 \cap A_2 = \emptyset$, the disjunction holds immediately. Assume henceforth that $A_1 \cap A_2 \neq \emptyset$, and fix a vector $z \in A_1 \cap A_2$.

Because $z \in A_1 = v + U_1$ and $z = z + 0_V \in z + U_1$ by [[Proof of the Subspace Criterion|the subspace criterion]], $z \in (z + U_1) \cap (v + U_1)$, so $(z + U_1) \cap (v + U_1) \neq \emptyset$. Applying [[Proof of Equality and Disjointness Criterion for Translates|the equality and disjointness criterion for translates]] forces $v + U_1 = z + U_1$. By the same reasoning for $U_2$, $z \in (z + U_2) \cap (w + U_2)$ forces $w + U_2 = z + U_2$. Therefore:
$$
\begin{gather}
A_1 \cap A_2 = (z + U_1) \cap (z + U_2) \tag{15}
\end{gather}
$$
By [[Proof of Arbitrary Intersections of Subspaces|the fact that arbitrary intersections of subspaces are subspaces]] (with the nonempty index set $I = \{1, 2\}$), $U_1 \cap U_2$ is a subspace of $V$. For any vector $y \in V$:
$$
\begin{align}
y \in A_1 \cap A_2 &\iff (y \in z + U_1) \land (y \in z + U_2) \\[2mm]
&\iff (y - z \in U_1) \land (y - z \in U_2) \\[2mm]
&\iff y - z \in U_1 \cap U_2 \\[2mm]
&\iff y \in z + (U_1 \cap U_2) \tag{16}
\end{align}
$$
(where the second and fourth equivalences hold by definition of translates, since $y \in z + U \iff \exists u \in U, y = z + u \iff y - z \in U$). Step 15 and step 16 establish $A_1 \cap A_2 = z + (U_1 \cap U_2)$, proving that $A_1 \cap A_2$ is a translate of the subspace $U_1 \cap U_2$ whenever $A_1 \cap A_2 \neq \emptyset$.
$$\textbf{Q.E.D.}$$
