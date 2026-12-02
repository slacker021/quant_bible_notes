---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be an arbitrary (not necessarily finite-dimensional) inner product space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$ inducing the norm $\|w\| := \sqrt{\langle w, w \rangle}$ ([[Chapter 1 - Inner Products and Norms]]), and let $e_1, \dots, e_m$ be an orthonormal list of length $m \ge 0$ in $V$ ([[Chapter 2 - Orthonormal Bases]]). Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with the Euclidean inner product ([[Chapter 1 - Inner Products and Norms]]), $e_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, and $e_2 = (0_{\mathbb{F}}, 1_{\mathbb{F}})$—an orthonormal list in $\mathbb{F}^2$ for which $a_1 e_1 + a_2 e_2 = (a_1, a_2) = (0_{\mathbb{F}}, 0_{\mathbb{F}})$ forces $a_1 = a_2 = 0_{\mathbb{F}}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($m = 0$ and $V = \{0_V\}$)
Consider first the empty list $m = 0$, denoted $()$. By definition ([[Chapter 1 - Span and Linear Independence]]), the empty list $()$ is linearly independent. Moreover, when $V = \{0_V\}$, every vector in $V$ equals $0_V$ and has norm $0 \neq 1$ ([[Proof of Elementary Properties of the Induced Norm]]), so the only orthonormal list in $\{0_V\}$ is the empty list $()$, which is linearly independent. Assume henceforth that $m \ge 1$.

---
### Proof of Linear Independence
Suppose $a_1, \dots, a_m \in \mathbb{F}$ are scalars satisfying:
$$
\begin{gather}
a_1 e_1 + \cdots + a_m e_m = 0_V. \tag{1}
\end{gather}
$$
By [[Proof of Elementary Properties of the Induced Norm]], $\|0_V\| = 0$. Taking the squared norm of both sides of step 1 and applying [[Proof of Norm Characterization of Orthonormal Lists]] to the orthonormal list $e_1, \dots, e_m$ yields:
$$
\begin{gather}
|a_1|^2 + \cdots + |a_m|^2 = \|a_1 e_1 + \cdots + a_m e_m\|^2 = \|0_V\|^2 = 0. \tag{2}
\end{gather}
$$
For every $k \in \{1, \dots, m\}$, the absolute value satisfies $|a_k| \ge 0$ ([[Proof of Algebraic and Modulus Identities for Complex Conjugation]] when $\mathbb{F} = \mathbb{C}$, and by definition of absolute value when $\mathbb{F} = \mathbb{R}$), whence $|a_k|^2 \ge 0$. Combining this nonnegativity with step 2 gives:
$$
\begin{gather}
0 \le |a_k|^2 \le \sum_{j=1}^m |a_j|^2 = 0 \qquad \text{for every } k \in \{1, \dots, m\}. \tag{3}
\end{gather}
$$
Step 3 forces $|a_k|^2 = 0$, hence $|a_k| = 0$, and therefore $a_k = 0_{\mathbb{F}}$ for all $k \in \{1, \dots, m\}$. By definition ([[Chapter 1 - Span and Linear Independence]]), $e_1, \dots, e_m$ is linearly independent.
$$\textbf{Q.E.D.}$$