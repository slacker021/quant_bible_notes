---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $B_1$ and $B_2$ be two arbitrary bases of $V$ of lengths $m \ge 0$ and $n \ge 0$, respectively (note that [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]] guarantees the existence of at least one basis of $V$). Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with the basis $B_1$ consisting of $(1_{\mathbb{F}}, 0_{\mathbb{F}}), (0_{\mathbb{F}}, 1_{\mathbb{F}})$ and the basis $B_2$ consisting of $(1_{\mathbb{F}}, 0_{\mathbb{F}}), (1_{\mathbb{F}}, 1_{\mathbb{F}})$—both of length $2$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case: The Zero Space ($V = \{0_V\}$)
Suppose first that $V = \{0_V\}$. By [[Proof of Uniqueness of Basis Classification]], the empty list $()$ of length $0$ is the unique basis of $V$. Consequently, $B_1 = ()$ and $B_2 = ()$, forcing $m = 0 = n$.

---
### General Case ($V \neq \{0_V\}$)
Assume henceforth that $V \neq \{0_V\}$. Because $\operatorname{span}(()) = \{0_V\} \neq V$ by [[Proof that Span is the Smallest Containing Subspace]], neither $B_1$ nor $B_2$ can be the empty list $()$, forcing $m \ge 1$ and $n \ge 1$. Write $B_1$ as $u_1, \dots, u_m$ and $B_2$ as $w_1, \dots, w_n$.

1. Because $B_1$ is a basis of $V$, $u_1, \dots, u_m$ is linearly independent in $V$; because $B_2$ is a basis of $V$, $w_1, \dots, w_n$ spans $V$. Because $V$ is finite-dimensional, [[Proof that Length of Linearly Independent List is at Most Length of Spanning List]] applies directly to $B_1$ and $B_2$, yielding:
$$
\begin{gather}
m \le n \tag{1}
\end{gather}
$$
2. Symmetrically, because $B_2$ is a basis of $V$, $w_1, \dots, w_n$ is linearly independent in $V$; because $B_1$ is a basis of $V$, $u_1, \dots, u_m$ spans $V$. Applying [[Proof that Length of Linearly Independent List is at Most Length of Spanning List]] with the roles of $B_1$ and $B_2$ interchanged yields:
$$
\begin{gather}
n \le m \tag{2}
\end{gather}
$$

Combining step 1 and step 2 establishes $m = n$, proving that any two bases of $V$ have identical length.
$$\textbf{Q.E.D.}$$