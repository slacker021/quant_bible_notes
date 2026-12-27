---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$, let $v_1, \dots, v_n$ be a basis of $V$ of length $n \ge 0$ (where $n = 0$ denotes the empty basis $()$), and let $w_1, \dots, w_n \in W$ be arbitrary vectors in $W$. Taking $V = \mathbb{F}^2$ and $W = \mathbb{F}$ [[Proof of Algebraic Properties of Fn|over the scalar field]] $\mathbb{F}$ with the [[Chapter 2 - Bases|standard basis]] $v_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, $v_2 = (0_{\mathbb{F}}, 1_{\mathbb{F}})$ and target vectors $w_1 = 1_{\mathbb{F}}$, $w_2 = 1_{\mathbb{F}} + 1_{\mathbb{F}}$—uniquely realized by $T(x_1, x_2) := x_1 + (1_{\mathbb{F}} + 1_{\mathbb{F}}) x_2$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($n = 0$)
When $n = 0$, the basis of $V$ is the empty list $()$, so [[Proof that Span is the Smallest Containing Subspace|the span of the empty list]] yields $V = \operatorname{span}(()) = \{0_V\}$, and the condition $T v_k = w_k$ for $1 \le k \le 0$ is vacuously satisfied by every function $T : V \to W$.

- **Existence:** Define $T : \{0_V\} \to W$ by $T(0_V) := 0_W$. By the additive identity axiom in $V$ and $W$ together with [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]], every $u, v \in \{0_V\}$ (necessitating $u = v = 0_V$) and every $\lambda \in \mathbb{F}$ satisfy:
$$
\begin{gather}
T(0_V + 0_V) = T(0_V) = 0_W = 0_W + 0_W = T(0_V) + T(0_V) \tag{1} \\[2mm]
T(\lambda 0_V) = T(0_V) = 0_W = \lambda 0_W = \lambda T(0_V) \tag{2}
\end{gather}
$$
Step 1 and step 2 confirm that $T$ is a [[Chapter 1 - Vector Space of Linear Maps|linear map]], i.e., $T \in \mathcal{L}(V, W)$.
- **Uniqueness:** Let $S \in \mathcal{L}(V, W)$ be any linear map. Because $V = \{0_V\}$, [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] forces $S(0_V) = 0_W = T(0_V)$. By the [[Chapter 4 - Functions and Cardinality|criterion for function equality]], $S = T$.

Assume henceforth that $n \ge 1$.

---
### Existence ($n \ge 1$)
Because $v_1, \dots, v_n$ is a basis of $V$, the [[Proof of the Unique Representation Criterion for a Basis|unique representation criterion for a basis]] guarantees that every vector $v \in V$ admits a unique ordered tuple $(c_1, \dots, c_n) \in \mathbb{F}^n$ satisfying:
$$
\begin{gather}
v = c_1 v_1 + \cdots + c_n v_n \tag{3}
\end{gather}
$$
Define a function $T : V \to W$ by assigning to each $v \in V$ with unique representation in step 3 the vector:
$$
\begin{gather}
T(c_1 v_1 + \cdots + c_n v_n) := c_1 w_1 + \cdots + c_n w_n \tag{4}
\end{gather}
$$
Because the scalar coefficients $c_1, \dots, c_n \in \mathbb{F}$ in step 3 are uniquely determined by $v$, step 4 assigns a single, unambiguous element of $W$ to every $v \in V$, so $T : V \to W$ is well-defined.

1. **Preservation of Target Values:** Fix $k \in \{1, \dots, n\}$, and set $c_k := 1_{\mathbb{F}}$ and $c_j := 0_{\mathbb{F}}$ for every $j \in \{1, \dots, n\} \setminus \{k\}$. By [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]], the multiplicative identity axiom, and the additive identity axiom in $V$ and $W$, $\sum_{j=1}^n c_j v_j = v_k$ and $\sum_{j=1}^n c_j w_j = w_k$. Step 4 therefore gives:
$$
\begin{gather}
T v_k = T(c_1 v_1 + \cdots + c_n v_n) = c_1 w_1 + \cdots + c_n w_n = w_k \tag{5}
\end{gather}
$$
2. **Additivity:** Let $u, v \in V$ be arbitrary, with unique representations $u = a_1 v_1 + \cdots + a_n v_n$ and $v = c_1 v_1 + \cdots + c_n v_n$ ($a_k, c_k \in \mathbb{F}$). By commutativity and associativity of addition and scalar distributivity in $V$ and $W$, together with step 4:
$$
\begin{align}
T(u + v) &= T((a_1 + c_1)v_1 + \cdots + (a_n + c_n)v_n) \\[2mm]
&= (a_1 + c_1)w_1 + \cdots + (a_n + c_n)w_n \\[2mm]
&= (a_1 w_1 + \cdots + a_n w_n) + (c_1 w_1 + \cdots + c_n w_n) \\[2mm]
&= T u + T v \tag{6}
\end{align}
$$
3. **Homogeneity:** Let $\lambda \in \mathbb{F}$ and $v = c_1 v_1 + \cdots + c_n v_n \in V$ be arbitrary. By vector distributivity and scalar associativity in $V$ and $W$, together with step 4:
$$
\begin{align}
T(\lambda v) &= T((\lambda c_1)v_1 + \cdots + (\lambda c_n)v_n) \\[2mm]
&= (\lambda c_1)w_1 + \cdots + (\lambda c_n)w_n \\[2mm]
&= \lambda(c_1 w_1 + \cdots + c_n w_n) \\[2mm]
&= \lambda (T v) \tag{7}
\end{align}
$$

By step 5, step 6, and step 7, $T \in \mathcal{L}(V, W)$ satisfies $T v_k = w_k$ for every $k \in \{1, \dots, n\}$.

---
### Uniqueness ($n \ge 1$)
Suppose that $T_1, T_2 \in \mathcal{L}(V, W)$ both satisfy $T_1 v_k = w_k$ and $T_2 v_k = w_k$ for every $k \in \{1, \dots, n\}$. Let $v \in V$ be arbitrary. By the [[Proof of the Unique Representation Criterion for a Basis|unique representation criterion for a basis]], there exist scalars $c_1, \dots, c_n \in \mathbb{F}$ such that $v = \sum_{k=1}^n c_k v_k$. Applying [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of linear combinations by linear maps]] to both $T_1$ and $T_2$ yields:
$$
\begin{align}
T_1(v) &= T_1\left(\sum_{k=1}^n c_k v_k\right) \\[2mm]
&= \sum_{k=1}^n c_k T_1(v_k) \\[2mm]
&= \sum_{k=1}^n c_k w_k \\[2mm]
&= \sum_{k=1}^n c_k T_2(v_k) \\[2mm]
&= T_2\left(\sum_{k=1}^n c_k v_k\right) = T_2(v) \tag{8}
\end{align}
$$
Because step 8 holds for every $v \in V$, the [[Chapter 4 - Functions and Cardinality|criterion for function equality]] forces $T_1 = T_2$, proving uniqueness.
$$\textbf{Q.E.D.}$$
