---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, let $m \in \mathbb{N}$ be a positive integer ($m \ge 1$), and let $v_1, \dots, v_m \in V$. Define the partial-sum vectors $w_1, \dots, w_m \in V$ recursively by $w_1 := v_1$ and $w_k := w_{k-1} + v_k = v_1 + \cdots + v_k$ for $2 \le k \le m$ (when $m \ge 2$). Taking $V = \mathbb{F}^2$ (which is a vector space over $\mathbb{F}$ by the [[Proof of Algebraic Properties of Fn|algebraic properties of $\mathbb{F}^n$]]) with $m = 2$, $v_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, and $v_2 = (0_{\mathbb{F}}, 1_{\mathbb{F}})$ gives $w_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}})$ and $w_2 = (1_{\mathbb{F}}, 1_{\mathbb{F}})$, providing a non-degenerate witness satisfying all hypotheses simultaneously.

---
# Proposition 1
In the boundary case $m = 1$, $w_1 = v_1$ identically, so $\operatorname{span}(v_1) = \operatorname{span}(w_1)$ holds immediately.

Assume now that $m \ge 2$. First, fix any $k \in \{1, \dots, m\}$. Because [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]], $\operatorname{span}(v_1, \dots, v_m)$ is a subspace of $V$ containing each vector $v_1, \dots, v_k$. An [[Proof that Induction Works|inductive]] application of the [[Proof of the Subspace Criterion|subspace criterion]] ensures that every finite sum of elements of $\operatorname{span}(v_1, \dots, v_m)$ remains in $\operatorname{span}(v_1, \dots, v_m)$, whence:
$$
\begin{gather}
w_k = v_1 + \cdots + v_k \in \operatorname{span}(v_1, \dots, v_m) \quad \forall k \in \{1, \dots, m\} \tag{1}
\end{gather}
$$
Because $\operatorname{span}(w_1, \dots, w_m)$ is the [[Proof that Span is the Smallest Containing Subspace|smallest subspace]] of $V$ containing $w_1, \dots, w_m$, step 1 implies:
$$
\begin{gather}
\operatorname{span}(w_1, \dots, w_m) \subseteq \operatorname{span}(v_1, \dots, v_m) \tag{2}
\end{gather}
$$

Conversely, because [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]], $\operatorname{span}(w_1, \dots, w_m)$ is a subspace of $V$ containing $w_1, \dots, w_m$. In particular, $v_1 = w_1 \in \operatorname{span}(w_1, \dots, w_m)$. Moreover, for every $k \in \{2, \dots, m\}$, associativity of addition in $V$ gives $w_k = w_{k-1} + v_k$, so adding $-w_{k-1} = (-1_{\mathbb{F}})w_{k-1}$ by [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]] yields:
$$
\begin{gather}
v_k = w_k + (-1_{\mathbb{F}})w_{k-1} \in \operatorname{span}(w_1, \dots, w_m) \quad \forall k \in \{2, \dots, m\} \tag{3}
\end{gather}
$$
because the [[Proof of the Subspace Criterion|subspace criterion]] guarantees closure of $\operatorname{span}(w_1, \dots, w_m)$ under scalar multiplication and addition. Since [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]], step 3 yields:
$$
\begin{gather}
\operatorname{span}(v_1, \dots, v_m) \subseteq \operatorname{span}(w_1, \dots, w_m) \tag{4}
\end{gather}
$$
Combining step 2 and step 4 establishes $\operatorname{span}(v_1, \dots, v_m) = \operatorname{span}(w_1, \dots, w_m)$.

---
# Proposition 2
In the boundary case $m = 1$, $w_1 = v_1$, so the two lists coincide identically and $v_1$ is linearly independent if and only if $w_1$ is linearly independent.

Assume henceforth that $m \ge 2$.

##### Forward Direction
Assume that $v_1, \dots, v_m$ is linearly independent, and suppose scalars $a_1, \dots, a_m \in \mathbb{F}$ satisfy:
$$
\begin{gather}
a_1 w_1 + a_2 w_2 + \cdots + a_m w_m = 0_V \tag{5}
\end{gather}
$$
To rewrite step 5 in terms of $v_1, \dots, v_m$, consider the subset $E_1 \subseteq \mathbb{N}$ of integers $r \in \mathbb{N}$ such that either $r > m$, or $r \le m$ and:
$$
\begin{gather}
\sum_{k=1}^r a_k w_k = \sum_{j=1}^r \left(\sum_{k=j}^r a_k\right) v_j \tag{6}
\end{gather}
$$
- **Base Case ($r = 1$):** Because $w_1 = v_1$, $\sum_{k=1}^1 a_k w_k = a_1 v_1$, so $1 \in E_1$.
- **Inductive Step:** Fix $r \in E_1$. If $r + 1 > m$, then $r + 1 \in E_1$ immediately. Suppose $r + 1 \le m$, so $r < m$ and step 6 holds for $r$. Expanding $a_{r+1} w_{r+1} = a_{r+1}(v_1 + \cdots + v_{r+1})$ via vector distributivity and regrouping like terms via commutativity, associativity, and scalar distributivity gives:
$$
\begin{align}
\sum_{k=1}^{r+1} a_k w_k &= \sum_{j=1}^r \left(\sum_{k=j}^r a_k\right) v_j + \sum_{j=1}^{r+1} a_{r+1} v_j \\[2mm]
&= \sum_{j=1}^r \left(\sum_{k=j}^{r+1} a_k\right) v_j + a_{r+1} v_{r+1} \\[2mm]
&= \sum_{j=1}^{r+1} \left(\sum_{k=j}^{r+1} a_k\right) v_j \tag{7}
\end{align}
$$
Step 7 places $r + 1 \in E_1$. By [[Proof that Induction Works|mathematical induction]], $E_1 = \mathbb{N}$. Specializing step 6 to $r = m$ and substituting into step 5 yields:
$$
\begin{gather}
\sum_{j=1}^m c_j v_j = 0_V, \qquad \text{where } c_j := \sum_{k=j}^m a_k \quad (1 \le j \le m) \tag{8}
\end{gather}
$$
Because $v_1, \dots, v_m$ is linearly independent, step 8 forces $c_j = 0_{\mathbb{F}}$ for every $j \in \{1, \dots, m\}$. Back-substitution now recovers every $a_j$: first $a_m = c_m = 0_{\mathbb{F}}$, and for every $j \in \{1, \dots, m - 1\}$, subtracting $c_{j+1}$ from $c_j$ gives:
$$
\begin{gather}
a_j = \sum_{k=j}^m a_k - \sum_{k=j+1}^m a_k = c_j - c_{j+1} = 0_{\mathbb{F}} - 0_{\mathbb{F}} = 0_{\mathbb{F}} \tag{9}
\end{gather}
$$
Thus $a_1 = \cdots = a_m = 0_{\mathbb{F}}$, proving that $w_1, \dots, w_m$ is linearly independent.

##### Converse Direction
Conversely, assume that $w_1, \dots, w_m$ is linearly independent, and suppose scalars $b_1, \dots, b_m \in \mathbb{F}$ satisfy:
$$
\begin{gather}
b_1 v_1 + b_2 v_2 + \cdots + b_m v_m = 0_V \tag{10}
\end{gather}
$$
Define the subset $E_2 \subseteq \mathbb{N}$ of integers $r \in \mathbb{N}$ such that either $r > m$, or $r \le m$ and (taking an empty sum when $r = 1$):
$$
\begin{gather}
\sum_{k=1}^r b_k v_k = \sum_{k=1}^{r-1} (b_k - b_{k+1}) w_k + b_r w_r \tag{11}
\end{gather}
$$
- **Base Case ($r = 1$):** Since $v_1 = w_1$, $\sum_{k=1}^1 b_k v_k = b_1 w_1$, placing $1 \in E_2$.
- **Inductive Step:** Fix $r \in E_2$. If $r + 1 > m$, then $r + 1 \in E_2$ immediately. Suppose $r + 1 \le m$; then $r < m$ and step 11 holds for $r$. Substituting $v_{r+1} = w_{r+1} - w_r = w_{r+1} + (-1_{\mathbb{F}})w_r$ (step 3) and applying vector distributivity, scalar distributivity, and associativity gives:
$$
\begin{align}
\sum_{k=1}^{r+1} b_k v_k &= \sum_{k=1}^{r-1} (b_k - b_{k+1}) w_k + b_r w_r + b_{r+1}(w_{r+1} - w_r) \\[2mm]
&= \sum_{k=1}^{r-1} (b_k - b_{k+1}) w_k + (b_r - b_{r+1}) w_r + b_{r+1} w_{r+1} \\[2mm]
&= \sum_{k=1}^r (b_k - b_{k+1}) w_k + b_{r+1} w_{r+1} \tag{12}
\end{align}
$$
Step 12 places $r + 1 \in E_2$. By [[Proof that Induction Works|mathematical induction]], $E_2 = \mathbb{N}$. Specializing step 11 to $r = m$ and substituting into step 10 yields:
$$
\begin{gather}
(b_1 - b_2) w_1 + (b_2 - b_3) w_2 + \cdots + (b_{m-1} - b_m) w_{m-1} + b_m w_m = 0_V \tag{13}
\end{gather}
$$
Because $w_1, \dots, w_m$ is linearly independent, step 13 forces $b_m = 0_{\mathbb{F}}$ and $b_k - b_{k+1} = 0_{\mathbb{F}}$ (so $b_k = b_{k+1}$) for every $k \in \{1, \dots, m - 1\}$. To formalize downward back-substitution, define $E_3 \subseteq \mathbb{N}$ by $s \in E_3$ if and only if either $s > m$, or $s \le m$ and $b_{m + 1 - s} = 0_{\mathbb{F}}$. At $s = 1$, $b_m = 0_{\mathbb{F}}$ gives $1 \in E_3$; if $s \in E_3$ with $s + 1 \le m$, then $1 \le m - s \le m - 1$, so $b_{m - s} = b_{m - s + 1} = 0_{\mathbb{F}}$ places $s + 1 \in E_3$. By [[Proof that Induction Works|mathematical induction]], $E_3 = \mathbb{N}$, whence $b_k = 0_{\mathbb{F}}$ for all $k \in \{1, \dots, m\}$. Therefore $v_1, \dots, v_m$ is linearly independent.
$$\textbf{Q.E.D.}$$