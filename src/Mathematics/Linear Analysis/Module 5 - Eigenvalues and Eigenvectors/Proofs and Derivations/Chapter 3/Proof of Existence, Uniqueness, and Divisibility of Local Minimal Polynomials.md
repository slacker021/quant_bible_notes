---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with $n := \dim V \ge 0$ and additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]) with minimal polynomial $p_T \in \mathcal{P}(\mathbb{F})$ ([[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial]]), and let $v \in V$. Taking $V = \mathbb{F}^3$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2, x_3) := (2x_1, 3x_2 + x_3, 3x_3)$ and $v = e_1$—where $p_{e_1}(z) = z - 2$ is unique, $\deg p_{e_1} = 1 \le 3$, and $p_{e_1}$ divides $p_T(z) = (z - 2)(z - 3)^2$—supplies an explicit non-degenerate witness satisfying all three parts simultaneously.

---
### Boundary Case ($v = 0_V$, Including $\dim V = 0$)
If $v = 0_V$ (which holds automatically whenever $n = \dim V = 0$), then the degree-$0$ monic polynomial $1_{\mathbb{F}} \in \mathcal{P}(\mathbb{F})$ satisfies $1_{\mathbb{F}}(T) 0_V = I_V(0_V) = 0_V$. Because every monic polynomial has degree at least $0$ and $1_{\mathbb{F}}$ is the unique monic polynomial of degree $0$ ([[Chapter 1 - Polynomials and Factorization]], [[Chapter 2 - The Minimal Polynomial]]), $p_{0_V} = 1_{\mathbb{F}}$ is the unique monic polynomial of smallest degree annihilating $0_V$ at $T$, and $\deg p_{0_V} = 0 \le n$. Moreover, every $q \in \mathcal{P}(\mathbb{F})$ satisfies $q(T)0_V = 0_V$ (Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]]) and is divisible by $1_{\mathbb{F}}$ ($q = q \cdot 1_{\mathbb{F}}$); in particular, $p_{0_V} = 1_{\mathbb{F}}$ divides $p_T$ in $\mathcal{P}(\mathbb{F})$. Assume henceforth that $n \ge 1$ and $v \in V \setminus \{0_V\}$.

---
### Part 1 (Existence, Degree Bound, and Uniqueness)
Consider the $(n + 1)$-element list $v, Tv, T^2 v, \dots, T^n v$ in $V$. Because $\dim V = n < n + 1$, *Theorem: Length of a Linearly Independent List Bounds the Length of a Spanning List* in [[Chapter 1 - Span and Linear Independence]] implies that this list is linearly dependent in $V$. Hence there exist scalars $a_0, a_1, \dots, a_n \in \mathbb{F}$, not all equal to $0_{\mathbb{F}}$, such that:
$$
\begin{gather}
a_0 v + a_1 Tv + \cdots + a_n T^n v = 0_V. \tag{1}
\end{gather}
Let $d := \max\{k \in \{0, 1, \dots, n\} : a_k \neq 0_{\mathbb{F}}\}$. Because $v \neq 0_V$, $a_0 v = 0_V$ would force $a_0 = 0_{\mathbb{F}}$, so $d \ge 1$. Dividing step 1 by $a_d \neq 0_{\mathbb{F}}$ yields a monic polynomial $q \in \mathcal{P}(\mathbb{F})$ of degree $d \in \{1, \dots, n\}$ defined by:
$$
\begin{gather}
q(z) := \sum_{k=0}^{d-1} \frac{a_k}{a_d} z^k + z^d, \qquad \text{satisfying } q(T)v = 0_V. \tag{2}
\end{gather}
Therefore the set $S_v := \{\deg r : r \in \mathcal{P}(\mathbb{F}) \text{ is monic and } r(T)v = 0_V\}$ of nonnegative integers is nonempty (as $d \in S_v$) and bounded below by $1$ (since $1_{\mathbb{F}}(T)v = v \neq 0_V$). By the well-ordering principle on the positive integers, $S_v$ attains a minimum $m := \min S_v \in \{1, \dots, d\} \subseteq \{1, \dots, n\}$, realized by at least one monic polynomial $p_v \in \mathcal{P}(\mathbb{F})$ with $\deg p_v = m \le n$ and $p_v(T)v = 0_V$.

To establish uniqueness (after Part 2 below is verified independently of uniqueness, using only the minimal-degree choice $p_v$): if $\widetilde{p}_v \in \mathcal{P}(\mathbb{F})$ is any monic polynomial of degree $m$ satisfying $\widetilde{p}_v(T)v = 0_V$, then the divisibility property proved in Part 2 shows that $p_v$ divides $\widetilde{p}_v$, so $\widetilde{p}_v = c\, p_v$ for some $c \in \mathcal{P}(\mathbb{F})$. By [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials]], $m = \deg \widetilde{p}_v = \deg c + \deg p_v = \deg c + m$, so $\deg c = 0$ (i.e., $c \in \mathbb{F} \setminus \{0_{\mathbb{F}}\}$); comparing leading coefficients gives $1_{\mathbb{F}} = c \cdot 1_{\mathbb{F}} = c$, forcing $\widetilde{p}_v = p_v$.

---
### Part 2 (Divisibility Characterization of Local Annihilators)
Let $q \in \mathcal{P}(\mathbb{F})$ be arbitrary.

- **($\Longleftarrow$):** If $p_v$ divides $q$, then $q = s\, p_v$ for some $s \in \mathcal{P}(\mathbb{F})$. By part 2 of [[Proof of Algebraic Properties of Operator Polynomial Evaluation]] and Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]]:
$$
\begin{gather}
q(T)v = (s\, p_v)(T)v = s(T)\big(p_v(T)v\big) = s(T)(0_V) = 0_V. \tag{3}
\end{gather}
- **($\implies$):** Conversely, assume $q(T)v = 0_V$. By [[Proof of the Division Algorithm for Polynomials]], there exist unique polynomials $s, r \in \mathcal{P}(\mathbb{F})$ such that:
$$
\begin{gather}
q = s\, p_v + r, \qquad \text{with either } r = 0_{\mathcal{P}(\mathbb{F})} \text{ or } \deg r < \deg p_v = m. \tag{4}
\end{gather}
  Using parts 1 and 2 of [[Proof of Algebraic Properties of Operator Polynomial Evaluation]], step 4 yields:
$$
\begin{gather}
r(T)v = \big(q(T) - s(T)p_v(T)\big)v = q(T)v - s(T)\big(p_v(T)v\big) = 0_V - s(T)(0_V) = 0_V. \tag{5}
\end{gather}
  If $r \neq 0_{\mathcal{P}(\mathbb{F})}$, let $c \in \mathbb{F} \setminus \{0_{\mathbb{F}}\}$ be the leading coefficient of $r$. Then $\widetilde{r} := c^{-1} r$ is a monic polynomial of degree $\deg \widetilde{r} = \deg r < m$ satisfying $\widetilde{r}(T)v = c^{-1}(r(T)v) = 0_V$ by step 5, contradicting the minimality of $m = \deg p_v$. Hence $r = 0_{\mathcal{P}(\mathbb{F})}$, so step 4 reduces to $q = s\, p_v$, proving that $p_v$ divides $q$ in $\mathcal{P}(\mathbb{F})$.

---
### Part 3 (Divisibility into $p_T$)
Because $p_T(T) = 0_{\mathcal{L}(V)}$ ([[Chapter 2 - The Minimal Polynomial]]), evaluating at $v$ gives $p_T(T)v = 0_{\mathcal{L}(V)}v = 0_V$. Applying Part 2 with $q = p_T$ proves that $p_v$ divides $p_T$ in $\mathcal{P}(\mathbb{F})$.
$$\textbf{Q.E.D.}$$