---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, let $m \in \mathbb{N}$ be a positive integer ($m \ge 1$), let $v_1, \dots, v_m \in V$ be a linearly independent list, and let $w \in V$ be a vector such that the perturbed list $v_1 + w, \dots, v_m + w$ is linearly dependent. Taking [[Proof of Algebraic Properties of Fn|the vector space]] $V = \mathbb{F}^2$ over $\mathbb{F}$ with $m = 2$, $v_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, $v_2 = (0_{\mathbb{F}}, 1_{\mathbb{F}})$, and $w = (-1_{\mathbb{F}}, 0_{\mathbb{F}})$ makes $v_1, v_2$ linearly independent and $v_1 + w = (0_{\mathbb{F}}, 0_{\mathbb{F}})$, $v_2 + w = (-1_{\mathbb{F}}, 1_{\mathbb{F}})$ linearly dependent, supplying an explicit non-degenerate witness satisfying all hypotheses simultaneously.

Because $v_1 + w, \dots, v_m + w$ is linearly dependent, there exist scalars $a_1, \dots, a_m \in \mathbb{F}$, not all equal to $0_{\mathbb{F}}$, such that:
$$
\begin{gather}
a_1(v_1 + w) + \cdots + a_m(v_m + w) = 0_V \tag{1}
\end{gather}
$$
Applying vector distributivity, commutativity and associativity of vector addition, and scalar distributivity in $V$ transforms step 1 into:
$$
\begin{gather}
(a_1 v_1 + \cdots + a_m v_m) + (a_1 + \cdots + a_m)w = 0_V \tag{2}
\end{gather}
$$
Set $S := a_1 + \cdots + a_m \in \mathbb{F}$. Assume for contradiction that $S = 0_{\mathbb{F}}$. By [[Proof of Elementary Arithmetic Properties of Vector Spaces|the zero-scalar multiplication property]], $Sw = 0_{\mathbb{F}} w = 0_V$, so step 2 reduces to:
$$
\begin{gather}
a_1 v_1 + \cdots + a_m v_m = 0_V \tag{3}
\end{gather}
$$
Because $v_1, \dots, v_m$ is linearly independent, step 3 forces $a_1 = \cdots = a_m = 0_{\mathbb{F}}$, contradicting the fact that not all scalars $a_1, \dots, a_m$ vanish. Therefore $S \neq 0_{\mathbb{F}}$.

By [[Proof of Elementary Arithmetic Properties of Vector Spaces|negation via scalar multiplication]], vector distributivity, and commutativity and associativity of addition in $V$, adding $-(a_1 v_1 + \cdots + a_m v_m) = (-a_1)v_1 + \cdots + (-a_m)v_m$ to both sides of step 2 yields:
$$
\begin{gather}
S w = (-a_1) v_1 + \cdots + (-a_m) v_m \tag{4}
\end{gather}
$$
Because $S \neq 0_{\mathbb{F}}$, its multiplicative inverse $S^{-1} \in \mathbb{F}$ exists. Multiplying both sides of step 4 by $S^{-1}$ and applying scalar associativity and vector distributivity in $V$ produces:
$$
\begin{gather}
w = \left(-\frac{a_1}{S}\right) v_1 + \cdots + \left(-\frac{a_m}{S}\right) v_m \tag{5}
\end{gather}
$$
Because $-a_k / S \in \mathbb{F}$ for every $k \in \{1, \dots, m\}$, step 5 establishes that $w \in \operatorname{span}(v_1, \dots, v_m)$.
$$\textbf{Q.E.D.}$$