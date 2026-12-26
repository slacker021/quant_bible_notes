---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $v_1, \dots, v_m$ be a finite list of length $m \ge 0$ in $V$ (where $m = 0$ denotes the empty list $()$, which is linearly independent by definition). Taking $V = \mathbb{F}^2$ [[Proof of Algebraic Properties of Fn|over]] $\mathbb{F}$ with $v_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, $v_2 = (0_{\mathbb{F}}, 1_{\mathbb{F}})$, $w = (1_{\mathbb{F}}, 1_{\mathbb{F}})$, and nonzero scalars $\lambda_1 = 1_{\mathbb{F}} + 1_{\mathbb{F}}$ and $\lambda_2 = -1_{\mathbb{F}}$ in $\mathbb{F} \setminus \{0_{\mathbb{F}}\}$ confirms that the hypotheses of all five propositions are satisfied non-vacuously.

---
# Proposition 1
First consider the boundary case $m = 0$. The empty list $()$ is linearly independent by definition, and since [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]], $\operatorname{span}(()) = \{0_V\}$, whose sole element $0_V$ admits only the empty linear-combination representation (having no scalar coefficients to vary). Hence both sides of the equivalence hold simultaneously when $m = 0$.

Assume henceforth that $m \ge 1$.

### Forward Direction
Assume that $v_1, \dots, v_m$ is linearly independent, and let $v \in \operatorname{span}(v_1, \dots, v_m)$ be arbitrary. Existence of a representation $v = a_1 v_1 + \cdots + a_m v_m$ holds by definition of span. Suppose $v$ admits two representations:
$$
\begin{gather}
v = a_1 v_1 + \cdots + a_m v_m = b_1 v_1 + \cdots + b_m v_m \tag{1}
\end{gather}
$$
for scalars $a_1, \dots, a_m, b_1, \dots, b_m \in \mathbb{F}$. By [[Proof of Elementary Arithmetic Properties of Vector Spaces|the elementary arithmetic properties of vector spaces]], vector distributivity, and commutativity and associativity of addition in $V$, the additive inverse of $b_1 v_1 + \cdots + b_m v_m$ satisfies $-(b_1 v_1 + \cdots + b_m v_m) = (-b_1)v_1 + \cdots + (-b_m)v_m$. Adding this inverse to step 1 and applying scalar distributivity yields:
$$
\begin{gather}
0_V = v - v = (a_1 - b_1)v_1 + \cdots + (a_m - b_m)v_m \tag{2}
\end{gather}
$$
Because $v_1, \dots, v_m$ is linearly independent, step 2 forces $a_k - b_k = 0_{\mathbb{F}}$ for every $k \in \{1, \dots, m\}$, whence $a_k = b_k$ for all $k \in \{1, \dots, m\}$. Thus the representation of $v$ is unique.

### Converse Direction
Conversely, assume that every vector in $\operatorname{span}(v_1, \dots, v_m)$ admits a unique representation as a linear combination of $v_1, \dots, v_m$. Since [[Proof that Span is the Smallest Containing Subspace|the span is a subspace]], $0_V \in \operatorname{span}(v_1, \dots, v_m)$, and [[Proof of Elementary Arithmetic Properties of Vector Spaces|the elementary arithmetic properties of vector spaces]] provide the representation:
$$
\begin{gather}
0_V = 0_{\mathbb{F}} v_1 + \cdots + 0_{\mathbb{F}} v_m \tag{3}
\end{gather}
$$
If scalars $a_1, \dots, a_m \in \mathbb{F}$ satisfy $a_1 v_1 + \cdots + a_m v_m = 0_V$, uniqueness of the representation of $0_V$ together with step 3 forces $a_k = 0_{\mathbb{F}}$ for every $k \in \{1, \dots, m\}$. Therefore $v_1, \dots, v_m$ is linearly independent.

---
# Proposition 2
### Length-One List ($v_1$)
Assume first that the length-$1$ list $v_1$ is linearly independent. If $v_1 = 0_V$, [[Proof of Elementary Arithmetic Properties of Vector Spaces|the elementary arithmetic properties of vector spaces]] yield $1_{\mathbb{F}} v_1 = 1_{\mathbb{F}} 0_V = 0_V$ with $1_{\mathbb{F}} \neq 0_{\mathbb{F}}$, contradicting linear independence of $v_1$. Hence $v_1 \neq 0_V$.

Conversely, assume that $v_1 \neq 0_V$, and suppose $a_1 \in \mathbb{F}$ satisfies $a_1 v_1 = 0_V$. By [[Proof of Elementary Arithmetic Properties of Vector Spaces|the elementary arithmetic properties of vector spaces]], either $a_1 = 0_{\mathbb{F}}$ or $v_1 = 0_V$. Since $v_1 \neq 0_V$, necessarily $a_1 = 0_{\mathbb{F}}$, proving that $v_1$ is linearly independent.

### Length-Two List ($v_1, v_2$)
It suffices to prove the equivalent contrapositive statement: $v_1, v_2$ is linearly dependent if and only if at least one of $v_1, v_2$ is a scalar multiple of the other.

Suppose first that $v_1, v_2$ is linearly dependent. Then there exist scalars $a_1, a_2 \in \mathbb{F}$, not both $0_{\mathbb{F}}$, such that:
$$
\begin{gather}
a_1 v_1 + a_2 v_2 = 0_V \tag{4}
\end{gather}
$$
- If $a_1 \neq 0_{\mathbb{F}}$, adding $-(a_2 v_2) = (-a_2) v_2$ via [[Proof of Elementary Arithmetic Properties of Vector Spaces|the elementary arithmetic properties of vector spaces]] to step 4 and multiplying by $a_1^{-1} \in \mathbb{F}$ gives $v_1 = (-a_1^{-1} a_2) v_2$.
- If $a_1 = 0_{\mathbb{F}}$, then $a_2 \neq 0_{\mathbb{F}}$, and adding $-(a_1 v_1) = (-a_1) v_1$ to step 4 followed by multiplying by $a_2^{-1} \in \mathbb{F}$ gives $v_2 = (-a_2^{-1} a_1) v_1 = 0_V = 0_{\mathbb{F}} v_1$.

In both cases, one of $v_1, v_2$ is a scalar multiple of the other.

Conversely, suppose one of $v_1, v_2$ is a scalar multiple of the other. Without loss of generality (swapping the roles of $v_1$ and $v_2$ if needed), assume $v_1 = c v_2$ for some $c \in \mathbb{F}$. Adding $(-1_{\mathbb{F}})v_1 = -v_1$ via [[Proof of Elementary Arithmetic Properties of Vector Spaces|the elementary arithmetic properties of vector spaces]] yields:
$$
\begin{gather}
(-1_{\mathbb{F}}) v_1 + c v_2 = 0_V \tag{5}
\end{gather}
$$
Because $-1_{\mathbb{F}} \neq 0_{\mathbb{F}}$, step 5 shows that $v_1, v_2$ is linearly dependent.

---
# Proposition 3
Assume that $v_1, \dots, v_m$ ($m \ge 0$) is linearly independent, and let $u_1, \dots, u_r$ ($0 \le r \le m$) be a sublist obtained by removing $m - r$ vectors from $v_1, \dots, v_m$.

- **Boundary Case $r = 0$ (All Vectors Removed, or $m = 0$):** Removing all vectors produces the empty list $()$, which is linearly independent by definition.
- **Case $r \ge 1$ (Hence $m \ge r \ge 1$):** There exist strictly increasing indices $1 \le i_1 < i_2 < \cdots < i_r \le m$ such that $u_j = v_{i_j}$ for $1 \le j \le r$. Suppose scalars $c_1, \dots, c_r \in \mathbb{F}$ satisfy:
$$
\begin{gather}
c_1 u_1 + \cdots + c_r u_r = 0_V \tag{6}
\end{gather}
$$
Define $a_1, \dots, a_m \in \mathbb{F}$ by $a_{i_j} := c_j$ for $j \in \{1, \dots, r\}$ and $a_k := 0_{\mathbb{F}}$ for all $k \in \{1, \dots, m\} \setminus \{i_1, \dots, i_r\}$. Using [[Proof of Elementary Arithmetic Properties of Vector Spaces|the identity]] $0_{\mathbb{F}} v_k = 0_V$, commutativity and associativity of addition in $V$, and step 6:
$$
\begin{gather}
a_1 v_1 + \cdots + a_m v_m = c_1 v_{i_1} + \cdots + c_r v_{i_r} = c_1 u_1 + \cdots + c_r u_r = 0_V \tag{7}
\end{gather}
$$
Because $v_1, \dots, v_m$ is linearly independent, step 7 forces $a_k = 0_{\mathbb{F}}$ for all $k \in \{1, \dots, m\}$. In particular, $c_j = a_{i_j} = 0_{\mathbb{F}}$ for every $j \in \{1, \dots, r\}$. Therefore $u_1, \dots, u_r$ is linearly independent.

For the two consequences, let $w_1, \dots, w_m$ be any list in $V$. If $w_1, \dots, w_m$ contains $0_V$, so $w_p = 0_V$ for some $p \in \{1, \dots, m\}$, then removing all entries other than $w_p$ produces the length-$1$ sublist $w_p = 0_V$, which is linearly dependent by Proposition 2; by the contrapositive of sublist heredity, $w_1, \dots, w_m$ is linearly dependent. Similarly, if $w_1, \dots, w_m$ contains a repeated vector, so $w_p = w_q$ for some $1 \le p < q \le m$, then removing all entries other than $w_p$ and $w_q$ produces the length-$2$ sublist $w_p, w_q$; since $w_p = 1_{\mathbb{F}} w_q$, Proposition 2 implies that $w_p, w_q$ is linearly dependent, and the contrapositive of sublist heredity again implies that $w_1, \dots, w_m$ is linearly dependent.

---
# Proposition 4
Let $\lambda_1, \dots, \lambda_m \in \mathbb{F} \setminus \{0_{\mathbb{F}}\}$ be nonzero scalars. When $m = 0$, both $v_1, \dots, v_m$ and $\lambda_1 v_1, \dots, \lambda_m v_m$ equal the empty list $()$, which is linearly independent by definition, so the equivalence holds immediately.

Assume henceforth that $m \ge 1$.

### Forward Direction
Assume that $v_1, \dots, v_m$ is linearly independent, and suppose scalars $a_1, \dots, a_m \in \mathbb{F}$ satisfy:
$$
\begin{gather}
a_1 (\lambda_1 v_1) + \cdots + a_m (\lambda_m v_m) = 0_V \tag{8}
\end{gather}
$$
By scalar associativity in $V$, step 8 rewrites as:
$$
\begin{gather}
(a_1 \lambda_1) v_1 + \cdots + (a_m \lambda_m) v_m = 0_V \tag{9}
\end{gather}
$$
Linear independence of $v_1, \dots, v_m$ applied to step 9 forces $a_k \lambda_k = 0_{\mathbb{F}}$ for every $k \in \{1, \dots, m\}$. Because each $\lambda_k \neq 0_{\mathbb{F}}$, multiplying by $\lambda_k^{-1} \in \mathbb{F}$ yields $a_k = 0_{\mathbb{F}}$ for all $k \in \{1, \dots, m\}$. Hence $\lambda_1 v_1, \dots, \lambda_m v_m$ is linearly independent.

### Converse Direction
Conversely, assume that $\lambda_1 v_1, \dots, \lambda_m v_m$ is linearly independent. Because each $\lambda_k \neq 0_{\mathbb{F}}$, its multiplicative inverse $\lambda_k^{-1}$ belongs to $\mathbb{F} \setminus \{0_{\mathbb{F}}\}$, and the multiplicative identity and scalar associativity axioms yield $v_k = (\lambda_k^{-1} \lambda_k) v_k = \lambda_k^{-1} (\lambda_k v_k)$ for every $k \in \{1, \dots, m\}$. Applying the Forward Direction to the linearly independent list $\lambda_1 v_1, \dots, \lambda_m v_m$ with nonzero scalars $\lambda_1^{-1}, \dots, \lambda_m^{-1}$ proves that $v_1, \dots, v_m$ is linearly independent.

---
# Proposition 5
Assume that $v_1, \dots, v_m$ ($m \ge 0$) is linearly independent, and let $w \in V$ be arbitrary.

In the boundary case $m = 0$, the list $v_1, \dots, v_m$ is empty, so $\operatorname{span}(()) = \{0_V\}$, while the extended list is the length-$1$ list $w$. By Proposition 2, $w$ is linearly independent if and only if $w \neq 0_V$, which holds if and only if $w \notin \{0_V\} = \operatorname{span}(())$.

Assume henceforth that $m \ge 1$.

### Forward Direction
Assume that $v_1, \dots, v_m, w$ is linearly independent. Suppose for contradiction that $w \in \operatorname{span}(v_1, \dots, v_m)$, so there exist scalars $a_1, \dots, a_m \in \mathbb{F}$ satisfying $w = a_1 v_1 + \cdots + a_m v_m$. Adding $(-1_{\mathbb{F}})w = -w$ via [[Proof of Elementary Arithmetic Properties of Vector Spaces|the elementary arithmetic properties of vector spaces]] to both sides yields:
$$
\begin{gather}
a_1 v_1 + \cdots + a_m v_m + (-1_{\mathbb{F}})w = 0_V \tag{10}
\end{gather}
$$
Because $-1_{\mathbb{F}} \neq 0_{\mathbb{F}}$, step 10 contradicts the linear independence of $v_1, \dots, v_m, w$. Therefore $w \notin \operatorname{span}(v_1, \dots, v_m)$.

### Converse Direction
Conversely, assume that $w \notin \operatorname{span}(v_1, \dots, v_m)$, and suppose scalars $a_1, \dots, a_m, b \in \mathbb{F}$ satisfy:
$$
\begin{gather}
a_1 v_1 + \cdots + a_m v_m + b w = 0_V \tag{11}
\end{gather}
$$
If $b \neq 0_{\mathbb{F}}$, adding $-(a_1 v_1 + \cdots + a_m v_m) = (-a_1)v_1 + \cdots + (-a_m)v_m$ to step 11 and multiplying by $b^{-1} \in \mathbb{F}$ via vector distributivity and scalar associativity produces:
$$
\begin{gather}
w = (-b^{-1} a_1) v_1 + \cdots + (-b^{-1} a_m) v_m \in \operatorname{span}(v_1, \dots, v_m) \tag{12}
\end{gather}
$$
Step 12 directly contradicts $w \notin \operatorname{span}(v_1, \dots, v_m)$. Consequently, $b = 0_{\mathbb{F}}$. By [[Proof of Elementary Arithmetic Properties of Vector Spaces|the elementary arithmetic properties of vector spaces]], $bw = 0_{\mathbb{F}} w = 0_V$, so step 11 reduces to:
$$
\begin{gather}
a_1 v_1 + \cdots + a_m v_m = 0_V \tag{13}
\end{gather}
$$
Because $v_1, \dots, v_m$ is linearly independent, step 13 forces $a_1 = \cdots = a_m = 0_{\mathbb{F}}$ as well. Therefore $v_1, \dots, v_m, w$ is linearly independent.
$$\textbf{Q.E.D.}$$