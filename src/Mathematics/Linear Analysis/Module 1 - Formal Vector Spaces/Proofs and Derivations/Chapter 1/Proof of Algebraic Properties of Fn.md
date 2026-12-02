---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote a scalar field satisfying the field axioms established for $\mathbb{R}$ in [[Chapter 1 - Basic Properties of Real Numbers]] and for $\mathbb{C}$ in [[Proof of Algebraic and Metric Completeness of C]], with scalar additive identity $0_{\mathbb{F}}$ and scalar multiplicative identity $1_{\mathbb{F}}$. Fix a positive integer $n \in \mathbb{N}$ ($n \ge 1$), and let $\mathbb{F}^n := \{ (x_1, \dots, x_n) : x_k \in \mathbb{F} \text{ for } k = 1, \dots, n \}$ denote the coordinate space of $n$-tuples over $\mathbb{F}$. Because $n \ge 1$ and $0_{\mathbb{F}}, 1_{\mathbb{F}} \in \mathbb{F}$, the set $\mathbb{F}^n$ is non-empty, as witnessed by $0_{\mathbb{F}^n} := (0_{\mathbb{F}}, \dots, 0_{\mathbb{F}}) \in \mathbb{F}^n$ and $(1_{\mathbb{F}}, \dots, 1_{\mathbb{F}}) \in \mathbb{F}^n$; in particular, at the minimal boundary $n = 1$, $\mathbb{F}^1 = \{ (x_1) : x_1 \in \mathbb{F} \} \neq \emptyset$.

Let $x = (x_1, \dots, x_n)$, $y = (y_1, \dots, y_n)$, and $z = (z_1, \dots, z_n)$ be arbitrary vectors in $\mathbb{F}^n$, and let $a, b, \lambda \in \mathbb{F}$ be arbitrary scalars. Vector addition and scalar multiplication on $\mathbb{F}^n$ are defined coordinatewise by:
$$
\begin{gather}
(x_1, \dots, x_n) + (y_1, \dots, y_n) := (x_1 + y_1, \dots, x_n + y_n) \tag{1} \\[2mm]
\lambda(x_1, \dots, x_n) := (\lambda x_1, \dots, \lambda x_n) \tag{2}
\end{gather}
$$
By definition of list equality, two elements of $\mathbb{F}^n$ are equal if and only if their $k$-th coordinates are equal in $\mathbb{F}$ for every $k \in \{1, \dots, n\}$.

---
# Proposition 1
Applying the definition of vector addition in step 1 and the commutativity of scalar addition in $\mathbb{F}$ at each coordinate $k \in \{1, \dots, n\}$:
$$
\begin{align}
x + y &= (x_1, \dots, x_n) + (y_1, \dots, y_n) \\[2mm]
&= (x_1 + y_1, \dots, x_n + y_n) \\[2mm]
&= (y_1 + x_1, \dots, y_n + x_n) \\[2mm]
&= (y_1, \dots, y_n) + (x_1, \dots, x_n) \\[2mm]
&= y + x \tag{3}
\end{align}
$$
Because $x, y \in \mathbb{F}^n$ are arbitrary, addition in $\mathbb{F}^n$ is commutative.

---
# Proposition 2
Applying step 1 twice and invoking the associativity of scalar addition in $\mathbb{F}$ at each coordinate $k \in \{1, \dots, n\}$:
$$
\begin{align}
(x + y) + z &= (x_1 + y_1, \dots, x_n + y_n) + (z_1, \dots, z_n) \\[2mm]
&= ((x_1 + y_1) + z_1, \dots, (x_n + y_n) + z_n) \\[2mm]
&= (x_1 + (y_1 + z_1), \dots, x_n + (y_n + z_n)) \\[2mm]
&= (x_1, \dots, x_n) + (y_1 + z_1, \dots, y_n + z_n) \\[2mm]
&= x + (y + z) \tag{4}
\end{align}
$$
Because $x, y, z \in \mathbb{F}^n$ are arbitrary, addition in $\mathbb{F}^n$ is associative.

---
# Proposition 3
Let $0_{\mathbb{F}^n} := (0_{\mathbb{F}}, \dots, 0_{\mathbb{F}}) \in \mathbb{F}^n$ denote the zero vector of length $n$. The vector $0_{\mathbb{F}^n} \in \mathbb{F}^n$ is strictly distinct from the scalar $0_{\mathbb{F}} \in \mathbb{F}$: addition between a vector in $\mathbb{F}^n$ and a scalar in $\mathbb{F}$ is undefined, whereas step 1 defines addition on $\mathbb{F}^n \times \mathbb{F}^n$. Applying step 1 and the additive identity property $x_k + 0_{\mathbb{F}} = x_k$ in $\mathbb{F}$ for every $k \in \{1, \dots, n\}$:
$$
\begin{align}
x + 0_{\mathbb{F}^n} &= (x_1, \dots, x_n) + (0_{\mathbb{F}}, \dots, 0_{\mathbb{F}}) \\[2mm]
&= (x_1 + 0_{\mathbb{F}}, \dots, x_n + 0_{\mathbb{F}}) \\[2mm]
&= (x_1, \dots, x_n) \\[2mm]
&= x \tag{5}
\end{align}
$$
By Proposition 1, $0_{\mathbb{F}^n} + x = x + 0_{\mathbb{F}^n} = x$ as well, confirming $0_{\mathbb{F}^n}$ as an additive identity for $\mathbb{F}^n$.

---
# Proposition 4
For $x = (x_1, \dots, x_n) \in \mathbb{F}^n$, each coordinate $x_k \in \mathbb{F}$ possesses a unique scalar additive inverse $-x_k \in \mathbb{F}$, so $-x := (-x_1, \dots, -x_n)$ is a well-defined element of $\mathbb{F}^n$. Applying step 1 and the scalar inverse property $x_k + (-x_k) = 0_{\mathbb{F}}$ for every $k \in \{1, \dots, n\}$:
$$
\begin{align}
x + (-x) &= (x_1, \dots, x_n) + (-x_1, \dots, -x_n) \\[2mm]
&= (x_1 + (-x_1), \dots, x_n + (-x_n)) \\[2mm]
&= (0_{\mathbb{F}}, \dots, 0_{\mathbb{F}}) \\[2mm]
&= 0_{\mathbb{F}^n} \tag{6}
\end{align}
$$
By Proposition 1, $(-x) + x = 0_{\mathbb{F}^n}$ as well. Furthermore, if any $w = (w_1, \dots, w_n) \in \mathbb{F}^n$ satisfies $x + w = 0_{\mathbb{F}^n}$, then coordinatewise equality forces $x_k + w_k = 0_{\mathbb{F}}$ for all $k \in \{1, \dots, n\}$, whence uniqueness of the additive inverse in $\mathbb{F}$ gives $w_k = -x_k$ for all $k \in \{1, \dots, n\}$, and thus $w = -x$. Therefore, $-x$ is the unique additive inverse of $x$ in $\mathbb{F}^n$.

---
# Proposition 5
Applying the definition of scalar multiplication in step 2 twice and invoking the associativity of multiplication in $\mathbb{F}$ at each coordinate $k \in \{1, \dots, n\}$:
$$
\begin{align}
(ab)x &= (ab)(x_1, \dots, x_n) \\[2mm]
&= ((ab)x_1, \dots, (ab)x_n) \\[2mm]
&= (a(bx_1), \dots, a(bx_n)) \\[2mm]
&= a(bx_1, \dots, bx_n) \\[2mm]
&= a(bx) \tag{7}
\end{align}
$$
Because $a, b \in \mathbb{F}$ and $x \in \mathbb{F}^n$ are arbitrary, scalar multiplication on $\mathbb{F}^n$ is associative.

---
# Proposition 6
Here $1_{\mathbb{F}} \in \mathbb{F}$ denotes the scalar multiplicative identity of the field $\mathbb{F}$; no multiplicative identity element exists in $\mathbb{F}^n$ because scalar multiplication is an external action $\mathbb{F} \times \mathbb{F}^n \to \mathbb{F}^n$ rather than an internal binary operation on $\mathbb{F}^n$. Applying step 2 and the scalar multiplicative identity property $1_{\mathbb{F}} x_k = x_k$ in $\mathbb{F}$ for every $k \in \{1, \dots, n\}$:
$$
\begin{align}
1_{\mathbb{F}} x &= 1_{\mathbb{F}}(x_1, \dots, x_n) \\[2mm]
&= (1_{\mathbb{F}} x_1, \dots, 1_{\mathbb{F}} x_n) \\[2mm]
&= (x_1, \dots, x_n) \\[2mm]
&= x \tag{8}
\end{align}
$$
Thus $1_{\mathbb{F}} x = x$ for every $x \in \mathbb{F}^n$.

---
# Proposition 7
Applying step 1, step 2, and the distributive property of multiplication over addition in $\mathbb{F}$ at each coordinate $k \in \{1, \dots, n\}$:
$$
\begin{align}
\lambda(x + y) &= \lambda(x_1 + y_1, \dots, x_n + y_n) \\[2mm]
&= (\lambda(x_1 + y_1), \dots, \lambda(x_n + y_n)) \\[2mm]
&= (\lambda x_1 + \lambda y_1, \dots, \lambda x_n + \lambda y_n) \\[2mm]
&= (\lambda x_1, \dots, \lambda x_n) + (\lambda y_1, \dots, \lambda y_n) \\[2mm]
&= \lambda x + \lambda y \tag{9}
\end{align}
$$
Because $\lambda \in \mathbb{F}$ and $x, y \in \mathbb{F}^n$ are arbitrary, scalar multiplication distributes over vector addition in $\mathbb{F}^n$.

---
# Proposition 8
Applying step 2, step 1, and right-distributivity in $\mathbb{F}$ (which holds by commutativity and distributivity in $\mathbb{F}$) at each coordinate $k \in \{1, \dots, n\}$:
$$
\begin{align}
(a + b)x &= (a + b)(x_1, \dots, x_n) \\[2mm]
&= ((a + b)x_1, \dots, (a + b)x_n) \\[2mm]
&= (ax_1 + bx_1, \dots, ax_n + bx_n) \\[2mm]
&= (ax_1, \dots, ax_n) + (bx_1, \dots, bx_n) \\[2mm]
&= ax + bx \tag{10}
\end{align}
$$
Because $a, b \in \mathbb{F}$ and $x \in \mathbb{F}^n$ are arbitrary, scalar multiplication on $\mathbb{F}^n$ distributes over scalar addition in $\mathbb{F}$.
$$
\textbf{Q.E.D.}
$$
