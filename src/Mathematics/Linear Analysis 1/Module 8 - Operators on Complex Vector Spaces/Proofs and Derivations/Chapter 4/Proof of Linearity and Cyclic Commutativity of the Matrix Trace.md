---
dg-publish: true
---
Let $\mathbb{F}$ denote either the real field $\mathbb{R}$ or the complex field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_{\mathbb{F}} \in \mathbb{F}$, and let $m, n \ge 0$ be nonnegative integers. For any square matrix $X \in \mathbb{F}^{n, n}$ ([[Chapter 3 - Matrices]]), the *matrix trace* of $X$ is defined by
$$
\begin{gather}
\operatorname{tr}(X) := \sum_{k=1}^n X_{k, k}, \tag{1}
\end{gather}
$$
where the empty sum ($n = 0$) equals $0_{\mathbb{F}}$. Where a dimension vanishes ($m = 0$ or $n = 0$), $\mathbb{F}^{m, n}$ consists solely of the unique $m$-by-$n$ empty array $0_{\mathbb{F}^{m, n}}$ ([[Chapter 3 - Matrices]]), equipped with the trivial boundary conventions $0_{\mathbb{F}^{m, n}} + 0_{\mathbb{F}^{m, n}} = 0_{\mathbb{F}^{m, n}}$, $\lambda 0_{\mathbb{F}^{m, n}} = 0_{\mathbb{F}^{m, n}}$, $(0_{\mathbb{F}^{m, n}})^{\mathrm{t}} = (0_{\mathbb{F}^{m, n}})^* = 0_{\mathbb{F}^{n, m}}$, and empty-sum matrix products equal to $0_{\mathbb{F}}$ in every entry when the inner dimension is $0$ (and equal to the unique empty array when an outer dimension is $0$).

Taking $\mathbb{F} = \mathbb{C}$, $m = 2$, $n = 3$, $\lambda = 2$, and
$$
A = \begin{pmatrix} 1 + i & 2 \\ 0 & 3 \end{pmatrix}, \quad B = \begin{pmatrix} 4 & 1 \\ 5 & 2 \end{pmatrix}, \quad C = \begin{pmatrix} 1 & i & 0 \\ 0 & 0 & 2 \end{pmatrix}, \quad D = \begin{pmatrix} 1 & 0 \\ 2 & 1 \\ 0 & 1 \end{pmatrix}
$$
supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously: $\operatorname{tr}(A + B) = 10 + i = (4 + i) + 6 = \operatorname{tr}(A) + \operatorname{tr}(B)$, $\operatorname{tr}(\lambda A) = 8 + 2i = 2(4 + i) = \lambda \operatorname{tr}(A)$, $\operatorname{tr}(A^{\mathrm{t}}) = 4 + i = \operatorname{tr}(A)$, $\operatorname{tr}(A^*) = 4 - i = \overline{\operatorname{tr}(A)}$, $\operatorname{tr}(CD) = \operatorname{tr}\!\begin{pmatrix} 1 + 2i & i \\ 0 & 2 \end{pmatrix} = 3 + 2i = \operatorname{tr}\!\begin{pmatrix} 1 & i & 0 \\ 2 & 2i & 2 \\ 0 & 0 & 2 \end{pmatrix} = \operatorname{tr}(DC)$, and $\operatorname{tr}(C^* C) = \operatorname{tr}(C C^*) = 6 = |1|^2 + |i|^2 + |2|^2 > 0$ with $C \neq 0_{\mathbb{C}^{2, 3}}$.

---
# Part 1
Let $A, B \in \mathbb{F}^{n, n}$ and $\lambda \in \mathbb{F}$ be arbitrary.

If $n = 0$, then $\mathbb{F}^{0, 0} = \{0_{\mathbb{F}^{0, 0}}\}$ is the trivial zero vector space under the boundary convention above, and step 1 yields $\operatorname{tr}(A + B) = 0_{\mathbb{F}} = 0_{\mathbb{F}} + 0_{\mathbb{F}} = \operatorname{tr}(A) + \operatorname{tr}(B)$ and $\operatorname{tr}(\lambda A) = 0_{\mathbb{F}} = \lambda \cdot 0_{\mathbb{F}} = \lambda \operatorname{tr}(A)$.

Assume now that $n \ge 1$. By the definitions of matrix addition and scalar multiplication in $\mathbb{F}^{n, n}$ ([[Chapter 3 - Matrices]], [[Proof of Vector Space Structure and Dimension of Matrix Spaces]]), $(A + B)_{k, k} = A_{k, k} + B_{k, k}$ and $(\lambda A)_{k, k} = \lambda A_{k, k}$ for every $k \in \{1, \dots, n\}$. Applying step 1 together with associativity, commutativity, and distributivity in $\mathbb{F}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) gives
$$
\begin{gather}
\operatorname{tr}(A + B) = \sum_{k=1}^n (A_{k, k} + B_{k, k}) = \sum_{k=1}^n A_{k, k} + \sum_{k=1}^n B_{k, k} = \operatorname{tr}(A) + \operatorname{tr}(B), \tag{2} \\[3mm]
\operatorname{tr}(\lambda A) = \sum_{k=1}^n (\lambda A_{k, k}) = \lambda \sum_{k=1}^n A_{k, k} = \lambda \operatorname{tr}(A). \tag{3}
\end{gather}
$$
From steps 2 and 3 (and the $n = 0$ case), $\operatorname{tr} : \mathbb{F}^{n, n} \to \mathbb{F}$ is a linear functional on $\mathbb{F}^{n, n}$ ([[Chapter 1 - Vector Space of Linear Maps]]).

---
# Part 2
Let $A \in \mathbb{F}^{n, n}$ be arbitrary, with the standard convention $\overline{x} = x$ and $A^* = A^{\mathrm{t}}$ when $\mathbb{F} = \mathbb{R}$.

If $n = 0$, then $A = A^{\mathrm{t}} = A^* = 0_{\mathbb{F}^{0, 0}}$, so step 1 yields $\operatorname{tr}(A^{\mathrm{t}}) = 0_{\mathbb{F}} = \operatorname{tr}(A)$ and $\operatorname{tr}(A^*) = 0_{\mathbb{F}} = \overline{0_{\mathbb{F}}} = \overline{\operatorname{tr}(A)}$.

Assume now that $n \ge 1$. By the definitions of the transpose ([[Chapter 3 - Matrices]]) and the conjugate transpose ([[Chapter 1 - Self-Adjoint and Normal Operators]]), every main diagonal entry satisfies $(A^{\mathrm{t}})_{k, k} = A_{k, k}$ and $(A^*)_{k, k} = \overline{A_{k, k}}$ for $k \in \{1, \dots, n\}$. Applying step 1 and additivity of conjugation over finite sums gives
$$
\begin{gather}
\operatorname{tr}(A^{\mathrm{t}}) = \sum_{k=1}^n (A^{\mathrm{t}})_{k, k} = \sum_{k=1}^n A_{k, k} = \operatorname{tr}(A), \tag{4} \\[3mm]
\operatorname{tr}(A^*) = \sum_{k=1}^n (A^*)_{k, k} = \sum_{k=1}^n \overline{A_{k, k}} = \overline{\sum_{k=1}^n A_{k, k}} = \overline{\operatorname{tr}(A)}. \tag{5}
\end{gather}
$$
Thus steps 4 and 5 establish both identities for all $n \ge 0$.

---
# Part 3
Let $C \in \mathbb{F}^{m, n}$ and $D \in \mathbb{F}^{n, m}$ be arbitrary, so that $CD \in \mathbb{F}^{m, m}$ and $DC \in \mathbb{F}^{n, n}$.

First consider the boundary cases in which $m = 0$ or $n = 0$. If $m = 0$ and $n = 0$, then $CD = DC = 0_{\mathbb{F}^{0, 0}}$, so step 1 gives $\operatorname{tr}(CD) = 0_{\mathbb{F}} = \operatorname{tr}(DC)$. If $m = 0$ and $n \ge 1$, then $CD = 0_{\mathbb{F}^{0, 0}}$ has trace $0_{\mathbb{F}}$, while every entry of $DC \in \mathbb{F}^{n, n}$ is the empty sum $0_{\mathbb{F}}$, yielding $\operatorname{tr}(DC) = \sum_{k=1}^n 0_{\mathbb{F}} = 0_{\mathbb{F}} = \operatorname{tr}(CD)$. Symmetrically, if $m \ge 1$ and $n = 0$, then every entry of $CD \in \mathbb{F}^{m, m}$ is $0_{\mathbb{F}}$, so $\operatorname{tr}(CD) = \sum_{j=1}^m 0_{\mathbb{F}} = 0_{\mathbb{F}} = \operatorname{tr}(0_{\mathbb{F}^{0, 0}}) = \operatorname{tr}(DC)$.

Assume now that $m \ge 1$ and $n \ge 1$. By the definition of matrix multiplication ([[Chapter 3 - Matrices]]), $(CD)_{j, j} = \sum_{k=1}^n C_{j, k} D_{k, j}$ for every $j \in \{1, \dots, m\}$, and $(DC)_{k, k} = \sum_{j=1}^m D_{k, j} C_{j, k}$ for every $k \in \{1, \dots, n\}$. Applying step 1, interchanging the order of the finite double sum (by associativity and commutativity of addition in $\mathbb{F}$), and invoking commutativity of multiplication in $\mathbb{F}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) yields
$$
\begin{gather}
\operatorname{tr}(CD) = \sum_{j=1}^m \left(\sum_{k=1}^n C_{j, k} D_{k, j}\right) = \sum_{k=1}^n \left(\sum_{j=1}^m D_{k, j} C_{j, k}\right) = \operatorname{tr}(DC). \tag{6}
\end{gather}
$$
In particular, setting $m = n$, $C = A$, and $D = B$ in step 6 gives $\operatorname{tr}(AB) = \operatorname{tr}(BA)$ for all $A, B \in \mathbb{F}^{n, n}$.

Now let $k \ge 2$ be an integer and let $A_1, \dots, A_k \in \mathbb{F}^{n, n}$. For a single cyclic shift, if $n = 0$, then every product equals $0_{\mathbb{F}^{0, 0}}$ and has trace $0_{\mathbb{F}}$. If $n \ge 1$, associativity of matrix multiplication ([[Proof of Algebraic Properties of Matrix Multiplication]]) allows defining $M := A_2 \cdots A_k \in \mathbb{F}^{n, n}$ (with $M := A_2$ when $k = 2$), and applying the square specialization of step 6 to $A_1$ and $M$ yields
$$
\begin{gather}
\operatorname{tr}(A_1 A_2 \cdots A_k) = \operatorname{tr}(A_1 M) = \operatorname{tr}(M A_1) = \operatorname{tr}(A_2 \cdots A_k A_1). \tag{7}
\end{gather}
$$
For each $r \in \{0, 1, \dots, k - 1\}$, let $S_r := A_{r+1} \cdots A_k A_1 \cdots A_r$ denote the $r$-step cyclic shift of the product (with $S_0 := A_1 \cdots A_k$). The base case $r = 0$ is immediate: $\operatorname{tr}(S_0) = \operatorname{tr}(S_0)$. For the inductive step, if $0 \le r \le k - 2$ and $\operatorname{tr}(S_0) = \operatorname{tr}(S_r)$, applying step 7 to the $k$ factors forming $S_r$ gives $\operatorname{tr}(S_r) = \operatorname{tr}(S_{r+1})$, and hence $\operatorname{tr}(S_0) = \operatorname{tr}(S_{r+1})$. Induction yields $\operatorname{tr}(A_1 A_2 \cdots A_k) = \operatorname{tr}(A_2 \cdots A_k A_1) = \cdots = \operatorname{tr}(A_k A_1 \cdots A_{k-1})$.

---
# Part 4
Let $C \in \mathbb{F}^{m, n}$ be arbitrary, so that $C^* \in \mathbb{F}^{n, m}$, $C^* C \in \mathbb{F}^{n, n}$, and $C C^* \in \mathbb{F}^{m, m}$. Part 3 directly gives $\operatorname{tr}(C^* C) = \operatorname{tr}(C C^*)$.

If $m = 0$ or $n = 0$, then $C = 0_{\mathbb{F}^{m, n}}$ is the unique empty array, the double sum $\sum_{j=1}^m \sum_{k=1}^n |C_{j, k}|^2$ is the empty sum $0_{\mathbb{F}} = 0 \ge 0$, and the boundary cases of Part 3 give $\operatorname{tr}(C^* C) = \operatorname{tr}(C C^*) = 0_{\mathbb{F}}$. Thus both the identity and the equivalence $\operatorname{tr}(C^* C) = 0_{\mathbb{F}} \iff C = 0_{\mathbb{F}^{m, n}}$ hold.

Assume now that $m \ge 1$ and $n \ge 1$. For each $j \in \{1, \dots, m\}$, the definitions of matrix multiplication ([[Chapter 3 - Matrices]]) and the conjugate transpose ([[Chapter 1 - Self-Adjoint and Normal Operators]]) yield
$$
(C C^*)_{j, j} = \sum_{k=1}^n C_{j, k} (C^*)_{k, j} = \sum_{k=1}^n C_{j, k} \overline{C_{j, k}} = \sum_{k=1}^n |C_{j, k}|^2,
$$
where for $\mathbb{F} = \mathbb{R}$ one has $\overline{C_{j, k}} = C_{j, k}$ and $|C_{j, k}|^2 = C_{j, k}^2$. Summing over $j \in \{1, \dots, m\}$ via step 1 and combining with Part 3 gives
$$
\begin{gather}
\operatorname{tr}(C^* C) = \operatorname{tr}(C C^*) = \sum_{j=1}^m \sum_{k=1}^n |C_{j, k}|^2. \tag{8}
\end{gather}
$$
Because every term $|C_{j, k}|^2$ is a nonnegative real scalar (viewed inside $\mathbb{R} \subseteq \mathbb{F}$ when $\mathbb{F} = \mathbb{C}$), the finite sum in step 8 is a nonnegative real scalar, proving $\operatorname{tr}(C^* C) \ge 0$.

Finally, if $C = 0_{\mathbb{F}^{m, n}}$, then every entry $C_{j, k} = 0_{\mathbb{F}}$, so step 8 yields $\operatorname{tr}(C^* C) = 0_{\mathbb{F}}$. Conversely, if $\operatorname{tr}(C^* C) = 0_{\mathbb{F}}$, then step 8 gives $\sum_{j=1}^m \sum_{k=1}^n |C_{j, k}|^2 = 0$; since every summand is nonnegative in $\mathbb{R}$, no summand can be strictly positive, forcing $|C_{j, k}|^2 = 0$ and hence $C_{j, k} = 0_{\mathbb{F}}$ for all $1 \le j \le m$ and $1 \le k \le n$. Therefore $C = 0_{\mathbb{F}^{m, n}}$.

$$\textbf{Q.E.D.}$$
