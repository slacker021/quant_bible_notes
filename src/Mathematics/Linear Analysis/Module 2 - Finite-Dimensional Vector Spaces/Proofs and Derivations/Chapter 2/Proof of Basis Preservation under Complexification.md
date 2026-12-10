---
dg-publish: true
---
Let $V$ be a real vector space over $\mathbb{R}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, real scalar additive identity $0 \in \mathbb{R}$, and real scalar multiplicative identity $1 \in \mathbb{R}$. Let $V_{\mathbb{C}}$ denote the complexification of $V$ over $\mathbb{C}$ (with [[Chapter 5 - Complex Numbers and Elementary Functions|complex scalar identities]] $0_{\mathbb{C}} = 0 + 0i$ and $1_{\mathbb{C}} = 1 + 0i$), equipped with the [[Proof of Complex Vector Space Structure of Complexification|complex vector space structure]] and additive identity $0_{V_{\mathbb{C}}} = 0_V + i0_V$. Recall from the [[Proof of Complex Vector Space Structure of Complexification|complexification structure]] and the [[Proof of the Fundamental Contract of Ordered Coordinates|ordered-pair equality criterion]] that $u_1 + iv_1 = u_2 + iv_2$ in $V_{\mathbb{C}}$ if and only if $u_1 = u_2$ and $v_1 = v_2$ in $V$. Let $v_1, \dots, v_n$ ($n \ge 0$) be a basis of $V$ over $\mathbb{R}$ (where $n = 0$ denotes the empty list $()$). Taking $V = \mathbb{R}^2$ as a [[Proof of Algebraic Properties of Fn|vector space over $\mathbb{R}$]] with the basis $v_1 = (1, 0), v_2 = (0, 1)$ gives $(1, 0) + i(0, 0), (0, 1) + i(0, 0)$ as a basis of $(\mathbb{R}^2)_{\mathbb{C}}$ over $\mathbb{C}$, supplying an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case: The Zero Space ($n = 0$)
When $n = 0$, the basis of $V$ is the empty list $()$, so the [[Proof that Span is the Smallest Containing Subspace|smallest-subspace characterization of span]] yields $V = \operatorname{span}_{\mathbb{R}}(()) = \{0_V\}$. Consequently, every element $u + iv \in V_{\mathbb{C}} = V \times V$ satisfies $u = 0_V$ and $v = 0_V$, giving $V_{\mathbb{C}} = \{0_V + i0_V\} = \{0_{V_{\mathbb{C}}}\}$. In this boundary case, the corresponding list in $V_{\mathbb{C}}$ is the empty list $()$, which is linearly independent over $\mathbb{C}$ by definition and satisfies $\operatorname{span}_{\mathbb{C}}(()) = \{0_{V_{\mathbb{C}}}\} = V_{\mathbb{C}}$ by the [[Proof that Span is the Smallest Containing Subspace|smallest-subspace characterization of span]]. Therefore $()$ is a basis of $V_{\mathbb{C}}$ over $\mathbb{C}$.

---
### General Case ($n \ge 1$)
Assume henceforth that $n \ge 1$, and consider the list $v_1 + i0_V, \dots, v_n + i0_V$ of length $n$ in $V_{\mathbb{C}}$.

First compute an arbitrary $\mathbb{C}$-linear combination of $v_1 + i0_V, \dots, v_n + i0_V$. Let $\lambda_1, \dots, \lambda_n \in \mathbb{C}$ be arbitrary complex scalars, written in [[Chapter 5 - Complex Numbers and Elementary Functions|Cartesian form]] $\lambda_k = a_k + b_k i$ with unique real parts $a_k, b_k \in \mathbb{R}$. For each $k \in \{1, \dots, n\}$, applying the [[Proof of Complex Vector Space Structure of Complexification|complex scalar multiplication definition]], [[Proof of Elementary Arithmetic Properties of Vector Spaces|scaling of the zero vector]] in $V$ ($a_k 0_V = 0_V$ and $b_k 0_V = 0_V$), the [[Proof of Uniqueness of Additive Identity and Inverses|self-negation of the additive identity]] ($-0_V = 0_V$), and the additive identity axiom in $V$ yields:
$$
\begin{align}
\lambda_k(v_k + i0_V) &= (a_k + b_k i)(v_k + i0_V) \\[2mm]
&= (a_k v_k - b_k 0_V) + i(a_k 0_V + b_k v_k) \\[2mm]
&= (a_k v_k - 0_V) + i(0_V + b_k v_k) \\[2mm]
&= a_k v_k + i(b_k v_k) \tag{1}
\end{align}
$$
To sum step 1 across $k = 1, \dots, n$, define $E \subseteq \mathbb{N}$ as the set of integers $r \in \mathbb{N}$ such that either $r > n$, or $r \le n$ and $\sum_{k=1}^r \lambda_k(v_k + i0_V) = \left(\sum_{k=1}^r a_k v_k\right) + i\left(\sum_{k=1}^r b_k v_k\right)$. At $r = 1$, step 1 places $1 \in E$; fixing $r \in E$ with $r + 1 \le n$, adding step 1 at $k = r + 1$ via the [[Proof of Complex Vector Space Structure of Complexification|complexification addition formula]] yields $r + 1 \in E$. By [[Proof that Induction Works|mathematical induction]], $E = \mathbb{N}$, so specializing to $r = n$ produces:
$$
\begin{gather}
\sum_{k=1}^n \lambda_k(v_k + i0_V) = \left(\sum_{k=1}^n a_k v_k\right) + i\left(\sum_{k=1}^n b_k v_k\right) \tag{2}
\end{gather}
$$

1. **$\mathbb{C}$-Spanning Property:** Because $v_k + i0_V \in V_{\mathbb{C}}$ for all $k \in \{1, \dots, n\}$, the [[Proof that Span is the Smallest Containing Subspace|smallest-subspace characterization of span]] yields $\operatorname{span}_{\mathbb{C}}(v_1 + i0_V, \dots, v_n + i0_V) \subseteq V_{\mathbb{C}}$. Conversely, let $z = u + iv \in V_{\mathbb{C}}$ be arbitrary, with $u, v \in V$. Because $v_1, \dots, v_n$ spans $V$ over $\mathbb{R}$, there exist real scalars $a_1, \dots, a_n \in \mathbb{R}$ and $b_1, \dots, b_n \in \mathbb{R}$ such that:
$$
\begin{gather}
u = \sum_{k=1}^n a_k v_k \quad \text{and} \quad v = \sum_{k=1}^n b_k v_k \tag{3}
\end{gather}
$$
Setting $\lambda_k := a_k + b_k i \in \mathbb{C}$ for each $k \in \{1, \dots, n\}$ and substituting step 3 into step 2 gives:
$$
\begin{gather}
z = u + iv = \left(\sum_{k=1}^n a_k v_k\right) + i\left(\sum_{k=1}^n b_k v_k\right) = \sum_{k=1}^n \lambda_k(v_k + i0_V) \in \operatorname{span}_{\mathbb{C}}(v_1 + i0_V, \dots, v_n + i0_V) \tag{4}
\end{gather}
$$
Because $z \in V_{\mathbb{C}}$ was arbitrary, step 4 gives $V_{\mathbb{C}} \subseteq \operatorname{span}_{\mathbb{C}}(v_1 + i0_V, \dots, v_n + i0_V)$, establishing $\operatorname{span}_{\mathbb{C}}(v_1 + i0_V, \dots, v_n + i0_V) = V_{\mathbb{C}}$.

2. **$\mathbb{C}$-Linear Independence:** Suppose complex scalars $\lambda_1, \dots, \lambda_n \in \mathbb{C}$ satisfy:
$$
\begin{gather}
\sum_{k=1}^n \lambda_k(v_k + i0_V) = 0_{V_{\mathbb{C}}} = 0_V + i0_V \tag{5}
\end{gather}
$$
Writing $\lambda_k = a_k + b_k i$ in [[Chapter 5 - Complex Numbers and Elementary Functions|Cartesian form]] with $a_k, b_k \in \mathbb{R}$ for each $k \in \{1, \dots, n\}$ and substituting step 2 into step 5 yields:
$$
\begin{gather}
\left(\sum_{k=1}^n a_k v_k\right) + i\left(\sum_{k=1}^n b_k v_k\right) = 0_V + i0_V \tag{6}
\end{gather}
$$
By the [[Proof of Complex Vector Space Structure of Complexification|complexification]] [[Proof of the Fundamental Contract of Ordered Coordinates|ordered-pair equality criterion]], step 6 forces both components in $V$ to vanish:
$$
\begin{gather}
\sum_{k=1}^n a_k v_k = 0_V \quad \text{and} \quad \sum_{k=1}^n b_k v_k = 0_V \tag{7}
\end{gather}
$$
Because $v_1, \dots, v_n$ is linearly independent in $V$ over $\mathbb{R}$ and $a_k, b_k \in \mathbb{R}$, step 7 forces $a_k = 0$ and $b_k = 0$ for every $k \in \{1, \dots, n\}$. Consequently, $\lambda_k = 0 + 0i = 0_{\mathbb{C}}$ for every $k \in \{1, \dots, n\}$, proving that $v_1 + i0_V, \dots, v_n + i0_V$ is linearly independent over $\mathbb{C}$.

Because $v_1 + i0_V, \dots, v_n + i0_V$ spans $V_{\mathbb{C}}$ over $\mathbb{C}$ and is linearly independent over $\mathbb{C}$, it is a basis of $V_{\mathbb{C}}$.
$$\textbf{Q.E.D.}$$
