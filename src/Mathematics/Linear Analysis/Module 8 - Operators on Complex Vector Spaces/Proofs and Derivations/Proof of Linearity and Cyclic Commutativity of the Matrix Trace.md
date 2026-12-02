---
dg-publish: true
---
Let $\mathbb{F}$ denote either the real field $\mathbb{R}$ or the complex field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_{\mathbb{F}} \in \mathbb{F}$, and let $m, n \ge 0$ be non-negative integers. For any square matrix $X = (x_{j,k}) \in \mathbb{F}^{n, n}$ ([[Chapter 3 - Matrices]]), the *matrix trace* of $X$ is defined by
$$
\begin{gather}
\operatorname{tr}(X) := \sum_{j=1}^n x_{j,j}, \tag{1}
\end{gather}
$$
where the empty sum ($n = 0$) is $0_{\mathbb{F}}$. Taking $\mathbb{F} = \mathbb{C}$, $m = n = 2$, $\alpha = 2$, $A = \begin{pmatrix} 1 & 2 \\ 0 & 3 \end{pmatrix}$, and $B = \begin{pmatrix} 4 & 1 \\ 5 & 2 \end{pmatrix}$—for which $\operatorname{tr}(A + B) = 10 = 4 + 6 = \operatorname{tr}(A) + \operatorname{tr}(B)$, $\operatorname{tr}(\alpha A) = 8 = 2 \cdot 4 = \alpha \operatorname{tr}(A)$, and $\operatorname{tr}(AB) = \operatorname{tr}\!\begin{pmatrix} 14 & 5 \\ 15 & 6 \end{pmatrix} = 20 = \operatorname{tr}\!\begin{pmatrix} 4 & 11 \\ 5 & 16 \end{pmatrix} = \operatorname{tr}(BA)$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Part 1 (Linearity)
Let $A = (a_{j,k}) \in \mathbb{F}^{n, n}$, $B = (b_{j,k}) \in \mathbb{F}^{n, n}$, and $\alpha \in \mathbb{F}$ be arbitrary.

If $n = 0$, then $\mathbb{F}^{0, 0}$ contains only the empty matrix $0_{0, 0}$ ([[Chapter 3 - Matrices]]), so step 1 yields $\operatorname{tr}(A + B) = 0_{\mathbb{F}} = 0_{\mathbb{F}} + 0_{\mathbb{F}} = \operatorname{tr}(A) + \operatorname{tr}(B)$ and $\operatorname{tr}(\alpha A) = 0_{\mathbb{F}} = \alpha \cdot 0_{\mathbb{F}} = \alpha \operatorname{tr}(A)$.

Assume now that $n \ge 1$. By the definitions of matrix addition and scalar multiplication in $\mathbb{F}^{n, n}$ ([[Chapter 3 - Matrices]], [[Proof of Vector Space Structure and Dimension of Matrix Spaces]]), the $(j, j)$-entry of $A + B$ is $a_{j,j} + b_{j,j}$ and the $(j, j)$-entry of $\alpha A$ is $\alpha a_{j,j}$ for every $j \in \{1, \dots, n\}$. Applying step 1 together with associativity, commutativity, and distributivity in the field $\mathbb{F}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) gives
$$
\begin{gather}
\operatorname{tr}(A + B) = \sum_{j=1}^n (a_{j,j} + b_{j,j}) = \sum_{j=1}^n a_{j,j} + \sum_{j=1}^n b_{j,j} = \operatorname{tr}(A) + \operatorname{tr}(B), \tag{2} \\[3mm]
\operatorname{tr}(\alpha A) = \sum_{j=1}^n (\alpha a_{j,j}) = \alpha \sum_{j=1}^n a_{j,j} = \alpha \operatorname{tr}(A). \tag{3}
\end{gather}
$$
Thus $\operatorname{tr} \in \mathcal{L}(\mathbb{F}^{n, n}, \mathbb{F})$ is a linear functional on $\mathbb{F}^{n, n}$ ([[Chapter 1 - Vector Space of Linear Maps]]).

---
### Part 2 (Cyclic Commutativity)
Let $A = (a_{j,k}) \in \mathbb{F}^{m, n}$ and $B = (b_{k,j}) \in \mathbb{F}^{n, m}$ be arbitrary, so that $AB \in \mathbb{F}^{m, m}$ and $BA \in \mathbb{F}^{n, n}$ ([[Chapter 3 - Matrices]]).

First consider the boundary cases in which $m = 0$ or $n = 0$. If $m = 0$ and $n = 0$, then $AB, BA \in \mathbb{F}^{0, 0}$, so step 1 gives $\operatorname{tr}(AB) = 0_{\mathbb{F}} = \operatorname{tr}(BA)$. If $m = 0$ and $n \ge 1$, then $AB \in \mathbb{F}^{0, 0}$ has trace $\operatorname{tr}(AB) = 0_{\mathbb{F}}$, while every entry of $BA \in \mathbb{F}^{n, n}$ is an empty sum $0_{\mathbb{F}}$, yielding $\operatorname{tr}(BA) = \sum_{k=1}^n 0_{\mathbb{F}} = 0_{\mathbb{F}} = \operatorname{tr}(AB)$. Symmetrically, if $m \ge 1$ and $n = 0$, then every entry of $AB \in \mathbb{F}^{m, m}$ is $0_{\mathbb{F}}$ so $\operatorname{tr}(AB) = \sum_{j=1}^m 0_{\mathbb{F}} = 0_{\mathbb{F}}$, while $BA \in \mathbb{F}^{0, 0}$ has trace $\operatorname{tr}(BA) = 0_{\mathbb{F}}$.

Assume now that $m \ge 1$ and $n \ge 1$. By [[Proof of Entry of a Matrix Product as Row-Times-Column]], the $(j, j)$-entry of $AB$ is $\sum_{k=1}^n a_{j,k} b_{k,j}$ for every $j \in \{1, \dots, m\}$, and the $(k, k)$-entry of $BA$ is $\sum_{j=1}^m b_{k,j} a_{j,k}$ for every $k \in \{1, \dots, n\}$. Applying step 1, reordering the finite double sum, and invoking commutativity of multiplication in $\mathbb{F}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) yields
$$
\begin{gather}
\operatorname{tr}(AB) = \sum_{j=1}^m \left(\sum_{k=1}^n a_{j,k} b_{k,j}\right) = \sum_{k=1}^n \left(\sum_{j=1}^m b_{k,j} a_{j,k}\right) = \operatorname{tr}(BA). \tag{4}
\end{gather}
$$
Hence $\operatorname{tr}(AB) = \operatorname{tr}(BA)$ for all $A \in \mathbb{F}^{m, n}$ and $B \in \mathbb{F}^{n, m}$.
$$\textbf{Q.E.D.}$$