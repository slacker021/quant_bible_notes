---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be an arbitrary vector space over $\mathbb{F}$ (not assumed finite-dimensional) with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, let $m \in \mathbb{N}$ ($m \ge 1$), let $v_1, \dots, v_m$ be a linearly independent list in $V$, let $w \in V$, and define $U := \operatorname{span}(v_1 + w, \dots, v_m + w)$. Since [[Proof that Span is the Smallest Containing Subspace|the span is the smallest containing subspace]], $U$ is a subspace of $V$ spanned by the finite list $v_1 + w, \dots, v_m + w$ of length $m$; consequently, $U$ is finite-dimensional, and the [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] together with [[Proof of Invariance of Basis Length|invariance of basis length]] ensures that $\dim U$ is a well-defined nonnegative integer. Taking $V = \mathbb{F}^2$ [[Proof of Algebraic Properties of Fn|over $\mathbb{F}$]], $m = 2$, $v_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, $v_2 = (0_{\mathbb{F}}, 1_{\mathbb{F}})$, and $w = (-1_{\mathbb{F}}, 0_{\mathbb{F}})$ yields $U = \operatorname{span}((0_{\mathbb{F}}, 0_{\mathbb{F}}), (-1_{\mathbb{F}}, 1_{\mathbb{F}}))$ with $\dim U = 1 = m - 1$, providing a non-degenerate witness confirming that the lower bound is attained.

---
### Boundary Case ($m = 1$)
When $m = 1$, $U = \operatorname{span}(v_1 + w)$ is a finite-dimensional vector space over $\mathbb{F}$, so $\dim U$ is the [[Proof of Invariance of Basis Length|well-defined]] length of any [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|basis of $U$]], which is a nonnegative integer. Hence $\dim U \ge 0 = 1 - 1 = m - 1$ holds immediately.

---
### General Case ($m \ge 2$)
Assume henceforth that $m \ge 2$. For each $k \in \{1, \dots, m - 1\}$, define the difference vector:
$$
\begin{gather}
u_k := (v_k + w) - (v_m + w) \tag{1}
\end{gather}
$$

1. **Membership in $U$:** Since [[Proof that Span is the Smallest Containing Subspace|the span is the smallest containing subspace]], $U = \operatorname{span}(v_1 + w, \dots, v_m + w)$ is a subspace of $V$ containing $v_j + w$ for every $j \in \{1, \dots, m\}$. By the [[Proof of the Subspace Criterion|subspace criterion]] and [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]], $-(v_m + w) = (-1_{\mathbb{F}})(v_m + w) \in U$, whence additive closure in $U$ places $u_k = (v_k + w) + (-(v_m + w)) \in U$ for every $k \in \{1, \dots, m - 1\}$.
2. **Cancellation of the Common Perturbation:** By [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]], vector distributivity, and commutativity and associativity of addition in $V$, $-(v_m + w) = (-1_{\mathbb{F}})(v_m + w) = (-v_m) + (-w)$, simplifying step 1 to:
$$
\begin{gather}
u_k = (v_k + w) + ((-v_m) + (-w)) = (v_k - v_m) + (w - w) = v_k - v_m \tag{2}
\end{gather}
$$
for every $k \in \{1, \dots, m - 1\}$.
3. **Linear Independence of $u_1, \dots, u_{m-1}$:** Suppose scalars $c_1, \dots, c_{m-1} \in \mathbb{F}$ satisfy:
$$
\begin{gather}
c_1 u_1 + \cdots + c_{m-1} u_{m-1} = 0_V \tag{3}
\end{gather}
$$
Substituting step 2 into step 3 and applying vector distributivity, scalar distributivity, [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]], and commutativity and associativity of addition in $V$ yields:
$$
\begin{gather}
c_1 v_1 + \cdots + c_{m-1} v_{m-1} + \left(-\sum_{k=1}^{m-1} c_k\right) v_m = 0_V \tag{4}
\end{gather}
$$
Because $v_1, \dots, v_m$ is linearly independent in $V$, step 4 forces $c_1 = \cdots = c_{m-1} = 0_{\mathbb{F}}$ (along with $-\sum_{k=1}^{m-1} c_k = 0_{\mathbb{F}}$). Hence $u_1, \dots, u_{m-1}$ is linearly independent in $V$; because $U$ is a subspace of $V$ containing $u_1, \dots, u_{m-1}$, its operations and additive identity $0_V$ coincide with the restrictions from $V$, so $u_1, \dots, u_{m-1}$ is linearly independent in $U$.

Finally, by the [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]], $U$ possesses a basis $B$ of length $\dim U$, which spans $U$. Since the [[Proof that Length of Linearly Independent List is at Most Length of Spanning List|length of a linearly independent list is at most the length of any spanning list]], applying this in the finite-dimensional space $U$ to $u_1, \dots, u_{m-1}$ (length $m - 1$) and the spanning basis $B$ (length $\dim U$) yields:
$$
\begin{gather}
m - 1 \le \dim U \tag{5}
\end{gather}
$$
Step 5 establishes $\dim U \ge m - 1$.
$$\textbf{Q.E.D.}$$