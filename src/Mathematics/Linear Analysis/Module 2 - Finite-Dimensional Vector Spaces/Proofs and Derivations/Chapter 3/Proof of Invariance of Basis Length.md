---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $B_1$ and $B_2$ be two arbitrary bases of $V$ of lengths $m \ge 0$ and $n \ge 0$, respectively (where [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|at least one basis of $V$ exists]]). Taking $V = \mathbb{F}^2$ as a [[Proof of Algebraic Properties of Fn|vector space over $\mathbb{F}$]] with the basis $B_1$ consisting of $(1_{\mathbb{F}}, 0_{\mathbb{F}}), (0_{\mathbb{F}}, 1_{\mathbb{F}})$ and the basis $B_2$ consisting of $(1_{\mathbb{F}}, 0_{\mathbb{F}}), (1_{\mathbb{F}}, 1_{\mathbb{F}})$—both of length $2$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case: The Zero Space ($V = \{0_V\}$)
Suppose first that $V = \{0_V\}$. By [[Proof of Uniqueness of Basis Classification|uniqueness of basis classification]], the empty list $()$ of length $0$ is the unique basis of $V$. Consequently, $B_1 = ()$ and $B_2 = ()$, forcing $m = 0 = n$.

---
### General Case ($V \neq \{0_V\}$)
Assume henceforth that $V \neq \{0_V\}$. Because $\operatorname{span}(()) = \{0_V\} \neq V$ since the [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]], neither $B_1$ nor $B_2$ can be the empty list $()$, forcing $m \ge 1$ and $n \ge 1$. Write $B_1$ as $u_1, \dots, u_m$ and $B_2$ as $w_1, \dots, w_n$.

1. Because $B_1$ is a basis of $V$, $u_1, \dots, u_m$ is linearly independent in $V$; because $B_2$ is a basis of $V$, $w_1, \dots, w_n$ spans $V$. Because $V$ is finite-dimensional, the [[Proof that Length of Linearly Independent List is at Most Length of Spanning List|length of a linearly independent list is at most the length of a spanning list]] applies directly to $B_1$ and $B_2$, yielding:
$$
\begin{gather}
m \le n \tag{1}
\end{gather}
$$
2. Symmetrically, because $B_2$ is a basis of $V$, $w_1, \dots, w_n$ is linearly independent in $V$; because $B_1$ is a basis of $V$, $u_1, \dots, u_m$ spans $V$. Applying the [[Proof that Length of Linearly Independent List is at Most Length of Spanning List|same length bound]] with the roles of $B_1$ and $B_2$ interchanged yields:
$$
\begin{gather}
n \le m \tag{2}
\end{gather}
$$

Combining step 1 and step 2 establishes $m = n$, proving that any two bases of $V$ have identical length.
$$\textbf{Q.E.D.}$$