---
dg-publish: true
---
Let $n \ge 0$ be a nonnegative integer, let $V$ and $W$ be $n$-dimensional vector spaces over the complex field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identities $0_V \in V$ and $0_W \in W$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimensions $\dim V = \dim W = n$ ([[Chapter 3 - Dimension]]), and let $S \in \mathcal{L}(V)$ and $T \in \mathcal{L}(W)$ be linear operators ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = W = \mathbb{C}^{2, 1}$ ($n = 2$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $S\begin{pmatrix} z_1 \\ z_2 \end{pmatrix} := \begin{pmatrix} 2z_1 + z_2 \\ 2z_2 \end{pmatrix}$, $P\begin{pmatrix} z_1 \\ z_2 \end{pmatrix} := \begin{pmatrix} z_1 \\ z_1 + z_2 \end{pmatrix}$, and $T := P S P^{-1}$—where $T\begin{pmatrix} z_1 \\ z_2 \end{pmatrix} = \begin{pmatrix} z_1 + z_2 \\ -z_1 + 3z_2 \end{pmatrix}$ shares the Jordan canonical form $J_2(2)$, shifted-power nullities $1$ and $2$, and shifted-power ranks $1$ and $0$ at $\lambda = 2$ with $S$, while $R_2 := \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ satisfies $R_2 J_2(2) R_2^{-1} = J_2(2)^{\mathrm{t}}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
# Part 1
If $n = 0$, then $V = \{0_V\}$ and $W = \{0_W\}$ ([[Chapter 3 - Dimension]]), so $S = 0_{\mathcal{L}(V)}$, $T = 0_{\mathcal{L}(W)}$, the unique linear map $P \in \mathcal{L}(V, W)$ sending $0_V$ to $0_W$ is an isomorphism satisfying $T = P S P^{-1}$, both operators have the empty Jordan canonical form, and $\dim\operatorname{null}(S - \lambda I_V)^k = \dim\operatorname{null}(T - \lambda I_W)^k = 0$ and $\operatorname{rank}(S - \lambda I_V)^k = \operatorname{rank}(T - \lambda I_W)^k = 0$ for all $\lambda \in \mathbb{C}$ and $k \ge 1$. Assume henceforth that $n \ge 1$.

First note the equivalence between the nullity and rank conditions: for every $\lambda \in \mathbb{C}$ and every integer $k \ge 1$, the Fundamental Theorem of Linear Maps ([[Chapter 2 - Null Spaces and Ranges]]) yields
$$
\begin{gather}
\dim\operatorname{null}(S - \lambda I_V)^k + \operatorname{rank}(S - \lambda I_V)^k = n = \dim\operatorname{null}(T - \lambda I_W)^k + \operatorname{rank}(T - \lambda I_W)^k, \tag{1}
\end{gather}
$$
so $\dim\operatorname{null}(S - \lambda I_V)^k = \dim\operatorname{null}(T - \lambda I_W)^k$ holds if and only if $\operatorname{rank}(S - \lambda I_V)^k = \operatorname{rank}(T - \lambda I_W)^k$. It therefore suffices to establish cyclically the equivalence of: (i) there exists an isomorphism $P \in \mathcal{L}(V, W)$ satisfying $T = P S P^{-1}$; (ii) $\dim\operatorname{null}(S - \lambda I_V)^k = \dim\operatorname{null}(T - \lambda I_W)^k$ for all $\lambda \in \mathbb{C}$ and all integers $k \ge 1$; and (iii) $S$ and $T$ have the same Jordan canonical form up to permutation of Jordan blocks.

- **Proof that (i) Implies (ii):** Assume there exists an isomorphism $P \in \mathcal{L}(V, W)$ such that $T = P S P^{-1}$. Fix $\lambda \in \mathbb{C}$. By linearity of $P$, right-distributivity of composition over subtraction ([[Chapter 1 - Vector Space of Linear Maps]]), and $P I_V P^{-1} = I_W$,
$$
\begin{gather}
T - \lambda I_W = P S P^{-1} - \lambda P I_V P^{-1} = P(S - \lambda I_V) P^{-1}. \tag{2}
\end{gather}
$$
Induction establishes that $(T - \lambda I_W)^k = P(S - \lambda I_V)^k P^{-1}$ for every integer $k \ge 1$: the base case $k = 1$ is step 2, and assuming the identity holds for some $k \ge 1$, associativity of composition and $P^{-1} P = I_V$ give
$$
\begin{gather}
(T - \lambda I_W)^{k+1} = P(S - \lambda I_V)^k P^{-1} P(S - \lambda I_V) P^{-1} = P(S - \lambda I_V)^{k+1} P^{-1}. \tag{3}
\end{gather}
$$
Fix an integer $k \ge 1$. For any $v \in V$, step 3 (or step 2 when $k = 1$) gives $(T - \lambda I_W)^k(Pv) = P(S - \lambda I_V)^k v$. Because $P$ is injective, $P(S - \lambda I_V)^k v = 0_W$ holds if and only if $(S - \lambda I_V)^k v = 0_V$. Hence $Pv \in \operatorname{null}(T - \lambda I_W)^k$ whenever $v \in \operatorname{null}(S - \lambda I_V)^k$, so the restriction $\widetilde{P} := P|_{\operatorname{null}(S - \lambda I_V)^k} : \operatorname{null}(S - \lambda I_V)^k \to \operatorname{null}(T - \lambda I_W)^k$ is a well-defined linear map. It is injective because $P$ is injective, and surjective because for any $w \in \operatorname{null}(T - \lambda I_W)^k$, setting $v := P^{-1} w \in V$ gives $Pv = w$ and $(S - \lambda I_V)^k v = 0_V$ by the equivalence above. Thus $\widetilde{P}$ is an isomorphism ([[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps]]). Both null spaces are finite-dimensional ([[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]]), so isomorphic finite-dimensional spaces have equal dimension ([[Chapter 3 - Dimension]]):
$$
\begin{gather}
\dim\operatorname{null}(S - \lambda I_V)^k = \dim\operatorname{null}(T - \lambda I_W)^k. \tag{4}
\end{gather}
$$

- **Proof that (ii) Implies (iii):** Assume $\dim\operatorname{null}(S - \lambda I_V)^k = \dim\operatorname{null}(T - \lambda I_W)^k$ for all $\lambda \in \mathbb{C}$ and all integers $k \ge 1$; equality also holds at $k = 0$ because $(S - \lambda I_V)^0 = I_V$ and $(T - \lambda I_W)^0 = I_W$ both have nullity $0$. By [[Proof of Existence of a Jordan Basis and Jordan Canonical Form over C]], $S$ and $T$ admit Jordan bases $\mathcal{B}_S$ of $V$ and $\mathcal{B}_T$ of $W$, respectively. Applying [[Proof of Weyr-Ferrers Counting Formula for Jordan Block Sizes]] to both $S$ and $T$ yields, for every $\lambda \in \mathbb{C}$ and every integer $k \ge 1$,
$$
\begin{gather}
b_k(\lambda, S) = 2\dim\operatorname{null}(S - \lambda I_V)^k - \dim\operatorname{null}(S - \lambda I_V)^{k-1} - \dim\operatorname{null}(S - \lambda I_V)^{k+1} \\[2mm]
= 2\dim\operatorname{null}(T - \lambda I_W)^k - \dim\operatorname{null}(T - \lambda I_W)^{k-1} - \dim\operatorname{null}(T - \lambda I_W)^{k+1} = b_k(\lambda, T). \tag{5}
\end{gather}
$$
Evaluating the hypothesis at $k = 1$ gives $\dim\operatorname{null}(S - \lambda I_V) \ge 1$ if and only if $\dim\operatorname{null}(T - \lambda I_W) \ge 1$, so $\sigma(S) = \sigma(T)$, which is finite ([[Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues]]). Every diagonal block eigenvalue in $\mathcal{M}(S, \mathcal{B}_S)$ and $\mathcal{M}(T, \mathcal{B}_T)$ belongs to $\sigma(S) = \sigma(T)$ (as the leading vector of each Jordan chain is a nonzero eigenvector), and every block size lies in $\{1, \dots, n\}$ (since the block sizes in each matrix sum to $n$). Summing step 5 over all $(\lambda, k) \in \sigma(S) \times \{1, \dots, n\}$ yields equal total block counts $p = q$ for $\mathcal{M}(S, \mathcal{B}_S)$ and $\mathcal{M}(T, \mathcal{B}_T)$. Partitioning the block-index sets $\{1, \dots, p\}$ of $\mathcal{M}(S, \mathcal{B}_S)$ and $\mathcal{M}(T, \mathcal{B}_T)$ by eigenvalue-size pair $(\lambda, k) \in \sigma(S) \times \{1, \dots, n\}$ produces fibers of equal cardinality $b_k(\lambda, S) = b_k(\lambda, T)$ by step 5; taking the disjoint union of bijections between corresponding fibers defines a permutation matching every diagonal block of $\mathcal{M}(S, \mathcal{B}_S)$ with an identical block of $\mathcal{M}(T, \mathcal{B}_T)$. Because [[Proof of Uniqueness of the Jordan Canonical Form up to Block Permutation]] guarantees that the block multiset of each operator is independent of its choice of Jordan basis, $S$ and $T$ have the same Jordan canonical form up to block permutation.

- **Proof that (iii) Implies (i):** Assume $S$ and $T$ have the same Jordan canonical form up to permutation of diagonal Jordan blocks, and choose Jordan bases $\mathcal{B}_S$ of $V$ and $\mathcal{B}_T = (w_1, \dots, w_n)$ of $W$. Because each Jordan chain in $\mathcal{B}_S$ spans an $S$-invariant subspace and $V$ is the direct sum of these chain spans, permuting the Jordan chains of $\mathcal{B}_S$ (while preserving the internal vector order inside each chain) to match the block ordering of $\mathcal{M}(T, \mathcal{B}_T)$ yields a basis $\widetilde{\mathcal{B}}_S = (\tilde{u}_1, \dots, \tilde{u}_n)$ of $V$ (since permutation preserves span and linear independence, [[Chapter 2 - Bases]]) satisfying
$$
\begin{gather}
\mathcal{M}(S, \widetilde{\mathcal{B}}_S) = \mathcal{M}(T, \mathcal{B}_T). \tag{6}
\end{gather}
$$
Denote the common $(i, r)$-entry of the matrices in step 6 by $c_{i, r} \in \mathbb{C}$ ($1 \le i, r \le n$). Because $\widetilde{\mathcal{B}}_S$ is a basis of $V$, the Linear Map Lemma ([[Chapter 1 - Vector Space of Linear Maps]]) yields a unique linear map $P \in \mathcal{L}(V, W)$ satisfying $P(\tilde{u}_r) = w_r$ for all $r \in \{1, \dots, n\}$. Its range contains the basis $\mathcal{B}_T$ of $W$ and therefore equals $W$, so $P$ is surjective; since $\dim V = \dim W = n < \infty$, $P$ is invertible ([[Proof of Equivalence of Invertibility Injectivity and Surjectivity on Equidimensional Spaces]]), i.e., an isomorphism. For every $r \in \{1, \dots, n\}$, linearity of $P$ and step 6 give
$$
\begin{gather}
(P S)(\tilde{u}_r) = P(S \tilde{u}_r) = P\!\left(\sum_{i=1}^n c_{i, r} \tilde{u}_i\right) = \sum_{i=1}^n c_{i, r} P(\tilde{u}_i) = \sum_{i=1}^n c_{i, r} w_i = T(w_r) = (T P)(\tilde{u}_r). \tag{7}
\end{gather}
$$
Because $PS, TP \in \mathcal{L}(V, W)$ agree on the basis $\widetilde{\mathcal{B}}_S$ of $V$, uniqueness in the Linear Map Lemma forces $PS = TP$. Composing on the right with $P^{-1}$ yields $T = P S P^{-1}$.

---
# Part 2
Let $A, B \in \mathbb{C}^{n, n}$. If $n = 0$, then $A = B$ is the unique empty $0$-by-$0$ matrix, so $B = P A P^{-1}$ holds vacuously with $P$ the empty matrix, both have the empty Jordan canonical form, and $\operatorname{rank}(A - \lambda I_0)^k = \operatorname{rank}(B - \lambda I_0)^k = 0$ for all $\lambda \in \mathbb{C}$ and $k \ge 1$. Assume henceforth that $n \ge 1$.

Equip $\mathbb{C}^{n, 1}$ with its standard column basis $\mathcal{E}_n := (e_1^{(n)}, \dots, e_n^{(n)})$, and for each $M \in \mathbb{C}^{n, n}$ define the left-multiplication operator $L_M \in \mathcal{L}(\mathbb{C}^{n, 1})$ by $L_M(x) := Mx$. By [[Proof of Matrix-Multiplication Representation of Linear Maps on Column Spaces]] and [[Proof of Matrix-Representation Isomorphism]], the assignment $M \mapsto L_M$ is a bijection between $\mathbb{C}^{n, n}$ and $\mathcal{L}(\mathbb{C}^{n, 1})$ with inverse $U \mapsto \mathcal{M}(U, \mathcal{E}_n)$, so $\mathcal{M}(L_M, \mathcal{E}_n) = M$. By [[Proof of Matrix of a Product of Linear Maps]] and [[Proof of Linearity of Matrix Representation]], $L_{MN} = L_M L_N$, $L_{M - \lambda I_n} = L_M - \lambda I_{\mathbb{C}^{n, 1}}$, and $(L_M - \lambda I_{\mathbb{C}^{n, 1}})^k = L_{(M - \lambda I_n)^k}$ for all $M, N \in \mathbb{C}^{n, n}$, $\lambda \in \mathbb{C}$, and integers $k \ge 1$. Furthermore, by [[Proof of Matrix of an Inverse Operator]] and the multiplicativity just noted, $P \in \mathbb{C}^{n, n}$ is invertible if and only if $L_P$ is invertible in $\mathcal{L}(\mathbb{C}^{n, 1})$, in which case $(L_P)^{-1} = L_{P^{-1}}$. Consequently:
1. There exists an invertible $P \in \mathbb{C}^{n, n}$ with $B = P A P^{-1}$ if and only if there exists an invertible $L_P \in \mathcal{L}(\mathbb{C}^{n, 1})$ with $L_B = L_P L_A (L_P)^{-1}$.
2. By [[Proof of the Change-of-Basis Formula]] and [[Proof of Invertibility of Change-of-Basis Matrices]], a Jordan matrix $J \in \mathbb{C}^{n, n}$ satisfies $J = Q^{-1} A Q$ for some invertible $Q \in \mathbb{C}^{n, n}$ if and only if there exists a Jordan basis $\mathcal{B}$ of $\mathbb{C}^{n, 1}$ for $L_A$ with $\mathcal{M}(L_A, \mathcal{B}) = J$ (via $Q = \mathcal{M}(I_{\mathbb{C}^{n, 1}}, \mathcal{B}, \mathcal{E}_n)$). Thus $A$ and $B$ have the same Jordan canonical form up to block permutation if and only if $L_A$ and $L_B$ do.
3. By [[Proof of Equality of Range Dimension and Matrix Rank]], $\operatorname{rank}(M - \lambda I_n)^k = \operatorname{rank} L_{(M - \lambda I_n)^k} = \operatorname{rank}(L_M - \lambda I_{\mathbb{C}^{n, 1}})^k$ for all $M \in \mathbb{C}^{n, n}$, $\lambda \in \mathbb{C}$, and integers $k \ge 1$.

Applying Part 1 to $V = W = \mathbb{C}^{n, 1}$, $S := L_A$, and $T := L_B$ establishes the equivalence of matrix similarity, identical Jordan canonical form up to block permutation, and equality of $\operatorname{rank}(A - \lambda I_n)^k = \operatorname{rank}(B - \lambda I_n)^k$ for all $\lambda \in \mathbb{C}$ and $k \ge 1$.

---
# Part 3
Let $A \in \mathbb{C}^{n, n}$. If $n = 0$, then $A = A^{\mathrm{t}}$ is the unique empty $0$-by-$0$ matrix, and taking $S := A$ gives $A^{\mathrm{t}} = S A S^{-1}$ vacuously. Assume henceforth that $n \ge 1$.

First consider any single Jordan block $J_k(\lambda) \in \mathbb{C}^{k, k}$ ($k \ge 1$, $\lambda \in \mathbb{C}$), and define the reversal matrix $R_k \in \mathbb{C}^{k, k}$ by $(R_k)_{i, j} := 1_{\mathbb{C}}$ if $i + j = k + 1$ and $(R_k)_{i, j} := 0_{\mathbb{C}}$ otherwise ($1 \le i, j \le k$). For all $i, j \in \{1, \dots, k\}$,
$$
\begin{gather}
(R_k^2)_{i, j} = \sum_{r=1}^k (R_k)_{i, r} (R_k)_{r, j} = (R_k)_{k+1-i, j} = \begin{cases} 1_{\mathbb{C}} & \text{if } i = j, \\ 0_{\mathbb{C}} & \text{if } i \neq j, \end{cases} \tag{8}
\end{gather}
$$
so $R_k^2 = I_k$ and hence $R_k$ is invertible with $R_k^{-1} = R_k$. Similarly, for any $M \in \mathbb{C}^{k, k}$ and all $i, j \in \{1, \dots, k\}$,
$$
\begin{gather}
(R_k M R_k)_{i, j} = \sum_{r=1}^k \sum_{s=1}^k (R_k)_{i, r} M_{r, s} (R_k)_{s, j} = M_{k+1-i, k+1-j}. \tag{9}
\end{gather}
$$
Setting $M := J_k(\lambda)$ in step 9, note that $(k + 1 - j) - (k + 1 - i) = i - j$:
- if $i = j$, then $(J_k(\lambda))_{k+1-i, k+1-i} = \lambda = (J_k(\lambda)^{\mathrm{t}})_{i, i}$;
- if $i = j + 1$ (which occurs only when $k \ge 2$, with $1 \le k + 1 - i \le k - 1$ and $k + 1 - j = (k + 1 - i) + 1$), then $(J_k(\lambda))_{k+1-i, k+2-i} = 1_{\mathbb{C}} = (J_k(\lambda))_{j, i} = (J_k(\lambda)^{\mathrm{t}})_{i, j}$;
- for all other pairs $(i, j)$, $i - j \notin \{0, 1\}$, so $(J_k(\lambda))_{k+1-i, k+1-j} = 0_{\mathbb{C}} = (J_k(\lambda))_{j, i} = (J_k(\lambda)^{\mathrm{t}})_{i, j}$.

Thus $R_k J_k(\lambda) R_k^{-1} = R_k J_k(\lambda) R_k = J_k(\lambda)^{\mathrm{t}}$ for every integer $k \ge 1$ and scalar $\lambda \in \mathbb{C}$.

Now apply [[Proof of Existence of a Jordan Basis and Jordan Canonical Form over C]] to $L_A \in \mathcal{L}(\mathbb{C}^{n, 1})$; by the change-of-basis correspondence of Part 2, there exist an invertible matrix $Q \in \mathbb{C}^{n, n}$ and a Jordan matrix $J = \operatorname{diag}\!\big(J_{k_1}(\mu_1), \dots, J_{k_t}(\mu_t)\big) \in \mathbb{C}^{n, n}$ (with $k_1 + \cdots + k_t = n$ and $k_\ell \ge 1$) such that $A = Q J Q^{-1}$. Define the block-diagonal matrix $R := \operatorname{diag}(R_{k_1}, \dots, R_{k_t}) \in \mathbb{C}^{n, n}$. By step 8 and block-diagonal multiplication, $R^2 = \operatorname{diag}(R_{k_1}^2, \dots, R_{k_t}^2) = I_n$, so $R$ is invertible with $R^{-1} = R$, and
$$
\begin{gather}
R J R^{-1} = \operatorname{diag}\!\big(R_{k_1} J_{k_1}(\mu_1) R_{k_1}^{-1}, \dots, R_{k_t} J_{k_t}(\mu_t) R_{k_t}^{-1}\big) = \operatorname{diag}\!\big(J_{k_1}(\mu_1)^{\mathrm{t}}, \dots, J_{k_t}(\mu_t)^{\mathrm{t}}\big) = J^{\mathrm{t}}. \tag{10}
\end{gather}
$$
Applying [[Proof of Algebraic Properties of Matrix Transposition]] to $Q Q^{-1} = I_n$ and $Q^{-1} Q = I_n$ gives $(Q^{-1})^{\mathrm{t}} Q^{\mathrm{t}} = I_n^{\mathrm{t}} = I_n$ and $Q^{\mathrm{t}} (Q^{-1})^{\mathrm{t}} = I_n^{\mathrm{t}} = I_n$, so $(Q^{-1})^{\mathrm{t}}$ is invertible with inverse $Q^{\mathrm{t}}$. Taking transposes of $A = Q J Q^{-1}$ via [[Proof of Algebraic Properties of Matrix Transposition]] and substituting step 10 together with $J = Q^{-1} A Q$ yields
$$
\begin{gather}
A^{\mathrm{t}} = (Q^{-1})^{\mathrm{t}} J^{\mathrm{t}} Q^{\mathrm{t}} = (Q^{-1})^{\mathrm{t}} R J R^{-1} Q^{\mathrm{t}} = \big((Q^{-1})^{\mathrm{t}} R Q^{-1}\big) A \big(Q R^{-1} Q^{\mathrm{t}}\big) = S A S^{-1}, \tag{11}
\end{gather}
$$
where $S := (Q^{-1})^{\mathrm{t}} R Q^{-1} \in \mathbb{C}^{n, n}$ is invertible as a product of invertible matrices with inverse $S^{-1} = Q R^{-1} Q^{\mathrm{t}}$. Hence $A$ is similar to $A^{\mathrm{t}}$ over $\mathbb{C}$.
$$\textbf{Q.E.D.}$$
