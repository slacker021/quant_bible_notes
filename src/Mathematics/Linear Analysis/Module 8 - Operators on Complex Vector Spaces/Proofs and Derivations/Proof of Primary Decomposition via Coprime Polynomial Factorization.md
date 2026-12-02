---
dg-publish: true
---
Let $V$ be a finite-dimensional vector space over $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), let $T \in \mathcal{L}(V)$ be a complex-linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), and let $q \in \mathcal{P}(\mathbb{C})$ satisfy $q(T) = 0_{\mathcal{L}(V)}$ with a factorization $q(z) = q_1(z) \cdots q_r(z)$ ($r \ge 1$) into pairwise coprime polynomials $q_1, \dots, q_r \in \mathcal{P}(\mathbb{C})$. Taking $V = \mathbb{C}^2$ ($n = 2$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $T(z_1, z_2) := (z_1, 2z_2)$ and $q(z) = (z - 1_{\mathbb{C}})(z - 2_{\mathbb{C}})$—where $q_1(z) = z - 1_{\mathbb{C}}$ and $q_2(z) = z - 2_{\mathbb{C}}$ are coprime, $\operatorname{null} q_1(T) = \operatorname{span}((1_{\mathbb{C}}, 0_{\mathbb{C}}))$, $\operatorname{null} q_2(T) = \operatorname{span}((0_{\mathbb{C}}, 1_{\mathbb{C}}))$, and $\mathbb{C}^2 = \operatorname{null} q_1(T) \oplus \operatorname{null} q_2(T)$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

For each $j \in \{1, \dots, r\}$, $\operatorname{null} q_j(T)$ is a $T$-invariant subspace of $V$ by [[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials]]. When $r = 1$, $q_1(T) = q(T) = 0_{\mathcal{L}(V)}$ gives $\operatorname{null} q_1(T) = V$, and taking $e_1(z) := 1$ yields $P_1 = I_V$, establishing all conclusions directly. Assume henceforth that $r \ge 2$.

---
### Part 1: Direct-Sum Decomposition by Induction on $r$
Proceed by induction on $r \ge 2$. For the base case $r = 2$, $q(z) = q_1(z) q_2(z)$ with $q_1, q_2$ coprime. By [[Proof of Bezout's Identity for Coprime Complex Polynomials]], there exist $a, b \in \mathcal{P}(\mathbb{C})$ such that $a(z) q_1(z) + b(z) q_2(z) = 1$. By [[Proof of Algebraic Properties of Operator Polynomial Evaluation]],
$$
\begin{gather}
a(T) q_1(T) + b(T) q_2(T) = I_V. \tag{1}
\end{gather}
$$
For any $v \in V$, step 1 gives $v = a(T) q_1(T) v + b(T) q_2(T) v$. Because $q_2(T)\big(a(T) q_1(T) v\big) = a(T) q(T) v = 0_V$ and $q_1(T)\big(b(T) q_2(T) v\big) = b(T) q(T) v = 0_V$, it follows that $a(T) q_1(T) v \in \operatorname{null} q_2(T)$ and $b(T) q_2(T) v \in \operatorname{null} q_1(T)$. Hence $V = \operatorname{null} q_1(T) + \operatorname{null} q_2(T)$. Moreover, if $v \in \operatorname{null} q_1(T) \cap \operatorname{null} q_2(T)$, then step 1 yields $v = a(T)(0_V) + b(T)(0_V) = 0_V$, so $\operatorname{null} q_1(T) \cap \operatorname{null} q_2(T) = \{0_V\}$. By [[Proof of Intersection Criterion for Direct Sums of Two Subspaces]], $V = \operatorname{null} q_1(T) \oplus \operatorname{null} q_2(T)$.

For the inductive step, let $r \ge 3$ and assume the decomposition holds for $r - 1$ pairwise coprime factors. Define $h_1(z) := q_2(z) \cdots q_r(z) \in \mathcal{P}(\mathbb{C})$, so $q(z) = q_1(z) h_1(z)$. Because $q_1$ is coprime to each $q_2, \dots, q_r$, [[Proof of Unique Linear Factorization of Complex Polynomials]] implies that $q_1$ and $h_1$ have no common linear factor and are therefore coprime. By the $r = 2$ case applied to $q = q_1 h_1$,
$$
\begin{gather}
V = \operatorname{null} q_1(T) \oplus \operatorname{null} h_1(T). \tag{2}
\end{gather}
$$
Because $\operatorname{null} h_1(T)$ is $T$-invariant ([[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials]]), the restriction $S := T|_{\operatorname{null} h_1(T)} \in \mathcal{L}(\operatorname{null} h_1(T))$ satisfies $h_1(S) = 0_{\mathcal{L}(\operatorname{null} h_1(T))}$. Applying the inductive hypothesis to $S$ and the $r - 1$ pairwise coprime factors $q_2, \dots, q_r$ of $h_1$ yields
$$
\begin{gather}
\operatorname{null} h_1(T) = \operatorname{null} q_2(S) \oplus \cdots \oplus \operatorname{null} q_r(S) = \operatorname{null} q_2(T) \oplus \cdots \oplus \operatorname{null} q_r(T), \tag{3}
\end{gather}
$$
where the second equality holds because $\operatorname{null} q_j(T) \subseteq \operatorname{null} h_1(T)$ for every $j \in \{2, \dots, r\}$ (as $q_j$ divides $h_1$). Combining step 2 and step 3 establishes
$$
\begin{gather}
V = \operatorname{null} q_1(T) \oplus \operatorname{null} q_2(T) \oplus \cdots \oplus \operatorname{null} q_r(T). \tag{4}
\end{gather}
$$

---
### Part 2: Polynomial Spectral Projections
For each $j \in \{1, \dots, r\}$, define $h_j(z) := \prod_{i \neq j} q_i(z) \in \mathcal{P}(\mathbb{C})$, so $q(z) = q_j(z) h_j(z)$. Because $q_j$ is coprime to each $q_i$ for $i \neq j$, [[Proof of Unique Linear Factorization of Complex Polynomials]] ensures that $q_j$ and $h_j$ are coprime. By [[Proof of Bezout's Identity for Coprime Complex Polynomials]], there exist $a_j, b_j \in \mathcal{P}(\mathbb{C})$ such that $a_j(z) q_j(z) + b_j(z) h_j(z) = 1$. Define $e_j(z) := b_j(z) h_j(z) \in \mathcal{P}(\mathbb{C})$ and $P_j := e_j(T) = b_j(T) h_j(T) \in \mathcal{L}(V)$. By [[Proof of Algebraic Properties of Operator Polynomial Evaluation]],
$$
\begin{gather}
P_j = I_V - a_j(T) q_j(T). \tag{5}
\end{gather}
$$
For any $v_j \in \operatorname{null} q_j(T)$, step 5 gives $P_j v_j = v_j - a_j(T)(0_V) = v_j$. For any $i \neq j$ and $v_i \in \operatorname{null} q_i(T)$, $q_i(z)$ divides $h_j(z)$, so $h_j(T) v_i = 0_V$ and hence $P_j v_i = b_j(T) h_j(T) v_i = 0_V$.

By step 4, any $v \in V$ decomposes uniquely as $v = \sum_{i=1}^r v_i$ with $v_i \in \operatorname{null} q_i(T)$, whence
$$
\begin{gather}
P_j v = \sum_{i=1}^r P_j v_i = v_j \in \operatorname{null} q_j(T). \tag{6}
\end{gather}
$$
Step 6 shows that $P_j$ is the canonical projection onto $\operatorname{null} q_j(T)$ along $\bigoplus_{i \neq j} \operatorname{null} q_i(T)$. Consequently, $\sum_{j=1}^r P_j v = \sum_{j=1}^r v_j = v$ for all $v \in V$ (so $\sum_{j=1}^r P_j = I_V$), $P_j^2 v = P_j v_j = v_j = P_j v$ (so $P_j^2 = P_j$), $P_i P_j v = P_i v_j = 0_V$ for $i \neq j$ (so $P_i P_j = 0_{\mathcal{L}(V)}$), and $\operatorname{range} P_j = \operatorname{null} q_j(T)$.
$$\textbf{Q.E.D.}$$
