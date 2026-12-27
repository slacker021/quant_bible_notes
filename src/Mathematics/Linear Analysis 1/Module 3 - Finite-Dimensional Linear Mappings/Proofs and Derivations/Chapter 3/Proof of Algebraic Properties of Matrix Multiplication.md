---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $A, B, C, D, E, F$ be [[Chapter 3 - Matrices|matrices]] with entries in $\mathbb{F}$ whose sizes permit the indicated sums and products, and let $\lambda \in \mathbb{F}$. Taking $2$-by-$2$ matrices over $\mathbb{F}$ with $A = B = D = E = F = \begin{pmatrix} 1_{\mathbb{F}} & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix}$, $C = \begin{pmatrix} 1_{\mathbb{F}} & 0_{\mathbb{F}} \\ 1_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix}$, and $\lambda := 1_{\mathbb{F}} + 1_{\mathbb{F}}$—where all matrix sums and products are defined and nonzero—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
# Proposition 1
1. **Left Distributivity ($A(B + C) = AB + AC$):** Because $A(B + C)$ is defined, $B$ and $C$ must have the same size, say $n$-by-$p$, and the number of columns of $A$ must equal the number of rows of $B + C$, so $A$ is $m$-by-$n$ for some nonnegative integer $m$. Consequently, $AB$ and $AC$ are both defined and are both $m$-by-$p$ matrices; hence $AB + AC$ is defined and has size $m$-by-$p$, matching the size of $A(B + C)$.
   - *Boundary Case ($m = 0$, $p = 0$, or $n = 0$):* If $m = 0$ or $p = 0$, both $A(B + C)$ and $AB + AC$ are the unique empty $m$-by-$p$ matrix. If $m, p \ge 1$ and $n = 0$, every entry of $A(B + C)$, $AB$, and $AC$ equals the empty sum $0_{\mathbb{F}}$, so both sides equal $0_{m, p}$.
   - *General Case ($m, n, p \ge 1$):* Fix arbitrary $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, p\}$. By the definitions of [[Chapter 3 - Matrices|matrix addition and matrix multiplication]] and the field axioms in $\mathbb{F}$:
$$
\begin{align}
(A(B + C))_{j, k} &= \sum_{r=1}^n A_{j, r} (B + C)_{r, k} \\[2mm]
&= \sum_{r=1}^n A_{j, r} (B_{r, k} + C_{r, k}) \\[2mm]
&= \sum_{r=1}^n A_{j, r} B_{r, k} + \sum_{r=1}^n A_{j, r} C_{r, k} \\[2mm]
&= (AB)_{j, k} + (AC)_{j, k} \\[2mm]
&= (AB + AC)_{j, k} \tag{1}
\end{align}
$$
   Because step 1 holds for all $j$ and $k$, $A(B + C) = AB + AC$.
2. **Right Distributivity ($(D + E)F = DF + EF$):** Because $(D + E)F$ is defined, $D$ and $E$ must have the same size, say $m$-by-$n$, and $F$ must have $n$ rows, so $F$ is $n$-by-$p$ for some nonnegative integer $p$. Consequently, $DF$ and $EF$ are both defined and are both $m$-by-$p$ matrices; hence $DF + EF$ is defined and has size $m$-by-$p$, matching the size of $(D + E)F$.
   - *Boundary Case ($m = 0$, $p = 0$, or $n = 0$):* If $m = 0$ or $p = 0$, both $(D + E)F$ and $DF + EF$ are the empty $m$-by-$p$ matrix; if $m, p \ge 1$ and $n = 0$, both equal $0_{m, p}$.
   - *General Case ($m, n, p \ge 1$):* Fix arbitrary $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, p\}$. By definitions of matrix addition and matrix multiplication and the field axioms in $\mathbb{F}$:
$$
\begin{align}
((D + E)F)_{j, k} &= \sum_{r=1}^n (D + E)_{j, r} F_{r, k} \\[2mm]
&= \sum_{r=1}^n (D_{j, r} + E_{j, r}) F_{r, k} \\[2mm]
&= \sum_{r=1}^n D_{j, r} F_{r, k} + \sum_{r=1}^n E_{j, r} F_{r, k} \\[2mm]
&= (DF)_{j, k} + (EF)_{j, k} \\[2mm]
&= (DF + EF)_{j, k} \tag{2}
\end{align}
$$
   Because step 2 holds for all $j$ and $k$, $(D + E)F = DF + EF$.

---
# Proposition 2
Assume that $A$, $B$, and $C$ are matrices whose sizes permit $(AB)C$. Then $AB$ is defined, so $A$ is $m$-by-$n$ and $B$ is $n$-by-$p$ for some nonnegative integers $m, n, p$, giving $AB$ size $m$-by-$p$. Because $(AB)C$ is defined, $C$ must have $p$ rows, so $C$ is $p$-by-$q$ for some nonnegative integer $q$. Consequently, $BC$ is defined and has size $n$-by-$q$; because $A$ has $n$ columns, $A(BC)$ is also defined and has size $m$-by-$q$, matching the size of $(AB)C$.

- **Boundary Case ($m = 0$, $q = 0$, $n = 0$, or $p = 0$):** If $m = 0$ or $q = 0$, then both $(AB)C$ and $A(BC)$ are the unique empty $m$-by-$q$ matrix. If $m, q \ge 1$ and $n = 0$, fix any $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, q\}$: every entry of $AB$ is the empty sum $0_{\mathbb{F}}$, so $((AB)C)_{j, k} = \sum_{s=1}^p 0_{\mathbb{F}} C_{s, k} = 0_{\mathbb{F}}$, while $(A(BC))_{j, k}$ is the empty sum $0_{\mathbb{F}}$; hence both equal $0_{m, q}$. Similarly, if $m, q \ge 1$ and $p = 0$, fix any $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, q\}$: every entry of $BC$ is the empty sum $0_{\mathbb{F}}$, so $(A(BC))_{j, k} = \sum_{r=1}^n A_{j, r} 0_{\mathbb{F}} = 0_{\mathbb{F}}$, while $((AB)C)_{j, k}$ is the empty sum $0_{\mathbb{F}}$; hence both equal $0_{m, q}$.
- **General Case ($m, n, p, q \ge 1$):** Equip $\mathbb{F}^m$, $\mathbb{F}^n$, $\mathbb{F}^p$, and $\mathbb{F}^q$ with their [[Chapter 2 - Bases|standard bases]] $(e_1^{(m)}, \dots, e_m^{(m)})$, $(e_1^{(n)}, \dots, e_n^{(n)})$, $(e_1^{(p)}, \dots, e_p^{(p)})$, and $(e_1^{(q)}, \dots, e_q^{(q)})$. By the [[Proof of the Linear Map Lemma|Linear Map Lemma]], there exist unique linear maps $T_C \in \mathcal{L}(\mathbb{F}^q, \mathbb{F}^p)$, $T_B \in \mathcal{L}(\mathbb{F}^p, \mathbb{F}^n)$, and $T_A \in \mathcal{L}(\mathbb{F}^n, \mathbb{F}^m)$ defined on the standard bases by:
$$
\begin{gather}
T_C e_k^{(q)} := \sum_{s=1}^p C_{s, k} e_s^{(p)} \;\; (1 \le k \le q), \qquad T_B e_s^{(p)} := \sum_{r=1}^n B_{r, s} e_r^{(n)} \;\; (1 \le s \le p), \qquad T_A e_r^{(n)} := \sum_{j=1}^m A_{j, r} e_j^{(m)} \;\; (1 \le r \le n) \tag{3}
\end{gather}
$$
By the definition of the [[Chapter 3 - Matrices|matrix of a linear map]] with respect to the standard bases, step 3 gives:
$$
\begin{gather}
\mathcal{M}(T_C) = C, \qquad \mathcal{M}(T_B) = B, \qquad \mathcal{M}(T_A) = A \tag{4}
\end{gather}
$$
By [[Proof of Algebraic Properties of Products of Linear Maps|associativity of composition of linear maps]]:
$$
\begin{gather}
(T_A T_B) T_C = T_A (T_B T_C) \tag{5}
\end{gather}
$$
in $\mathcal{L}(\mathbb{F}^q, \mathbb{F}^m)$. Taking matrices of both sides of step 5 with respect to the standard bases, applying the [[Proof of Matrix of a Product of Linear Maps|matrix of a product of linear maps]] twice to each side, and substituting step 4 yields:
$$
\begin{align}
(AB)C &= (\mathcal{M}(T_A)\mathcal{M}(T_B))\mathcal{M}(T_C) \\[2mm]
&= \mathcal{M}(T_A T_B)\mathcal{M}(T_C) \\[2mm]
&= \mathcal{M}((T_A T_B)T_C) \\[2mm]
&= \mathcal{M}(T_A(T_B T_C)) \\[2mm]
&= \mathcal{M}(T_A)\mathcal{M}(T_B T_C) \\[2mm]
&= \mathcal{M}(T_A)(\mathcal{M}(T_B)\mathcal{M}(T_C)) = A(BC) \tag{6}
\end{align}
$$
Step 6 establishes $(AB)C = A(BC)$ without circularity because the [[Proof of Matrix of a Product of Linear Maps|matrix of a product of linear maps]] relies only on the definitions in [[Chapter 1 - Vector Space of Linear Maps]] and [[Chapter 3 - Matrices]], the vector-space axioms and linearity, [[Proof of Algebraic Properties of Products of Linear Maps|algebraic properties of products of linear maps]], and the [[Proof of the Unique Representation Criterion for a Basis|Unique Representation Criterion for a Basis]].

---
# Proposition 3
Assume $A$ is $m$-by-$n$ and $B$ is $n$-by-$p$ for nonnegative integers $m, n, p$, and let $\lambda \in \mathbb{F}$. Then $\lambda A$ is $m$-by-$n$ and $\lambda B$ is $n$-by-$p$, so $(\lambda A)B$, $A(\lambda B)$, and $\lambda(AB)$ are all defined and have size $m$-by-$p$.

- **Boundary Case ($m = 0$, $p = 0$, or $n = 0$):** If $m = 0$ or $p = 0$, all three matrices are the empty $m$-by-$p$ matrix. If $m, p \ge 1$ and $n = 0$, all entries of $(\lambda A)B$, $A(\lambda B)$, and $AB$ equal the empty sum $0_{\mathbb{F}}$, and $\lambda 0_{\mathbb{F}} = 0_{\mathbb{F}}$, so all three matrices equal $0_{m, p}$.
- **General Case ($m, n, p \ge 1$):** Fix arbitrary $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, p\}$. By the definitions of [[Chapter 3 - Matrices|scalar multiplication and matrix multiplication]] and associativity, commutativity, and distributivity in $\mathbb{F}$:
$$
\begin{gather}
((\lambda A)B)_{j, k} = \sum_{r=1}^n (\lambda A_{j, r}) B_{r, k} = \lambda \sum_{r=1}^n A_{j, r} B_{r, k} = (\lambda (AB))_{j, k} \tag{7} \\[2mm]
(A(\lambda B))_{j, k} = \sum_{r=1}^n A_{j, r} (\lambda B_{r, k}) = \lambda \sum_{r=1}^n A_{j, r} B_{r, k} = (\lambda (AB))_{j, k} \tag{8}
\end{gather}
$$
Because step 7 and step 8 hold for all $j$ and $k$, $(\lambda A)B = A(\lambda B) = \lambda(AB)$.
$$\textbf{Q.E.D.}$$