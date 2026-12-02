---
dg-publish: true
---
Let $V$ be a finite-dimensional vector space over the complex field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), and let $S, T \in \mathcal{L}(V)$ be linear operators on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = \mathbb{C}^2$ ($n = 2$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $T(z_1, z_2) := (2z_1 + z_2, 2z_2)$, $P(z_1, z_2) := (z_1, z_1 + z_2)$, and $S := P T P^{-1}$—where $S(z_1, z_2) = (z_1 + z_2, -z_1 + 3z_2)$ shares the Jordan canonical form $J_2(2)$ and the shifted-power nullities $\dim\operatorname{null}(S - 2I_V) = \dim\operatorname{null}(T - 2I_V) = 1$ and $\dim\operatorname{null}(S - 2I_V)^2 = \dim\operatorname{null}(T - 2I_V)^2 = 2$ with $T$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously. (For square matrices $A, B \in \mathbb{C}^{n \times n}$, identifying $A$ and $B$ with operators $L_A, L_B \in \mathcal{L}(\mathbb{C}^n)$ via the standard basis in [[Chapter 3 - Matrices]] reduces matrix similarity $A = P B P^{-1}$ for an invertible matrix $P \in \mathbb{C}^{n \times n}$ to operator similarity $L_A = L_P L_B L_P^{-1}$ by [[Chapter 4 - Invertibility and Isomorphisms]].)

If $n = 0$, then $V = \{0_V\}$ ([[Chapter 3 - Dimension]]), so $S = T = 0_{\mathcal{L}(V)}$, the identity $I_V$ witnesses $S = I_V T I_V^{-1}$, both operators have the empty Jordan canonical form, and $\dim\operatorname{null}(S - \lambda I_V)^k = \dim\operatorname{null}(T - \lambda I_V)^k = 0$ for all $\lambda \in \mathbb{C}$ and $k \ge 1$. Assume henceforth that $n \ge 1$.

The equivalence of the three conditions—(i) $S$ and $T$ are similar, (ii) $\dim\operatorname{null}(S - \lambda I_V)^k = \dim\operatorname{null}(T - \lambda I_V)^k$ for all $\lambda \in \mathbb{C}$ and all integers $k \ge 1$, and (iii) $S$ and $T$ have the same Jordan canonical form up to block permutation—is established cyclically.

---
### Step 1 ((i) $\implies$ (ii): Similarity Preserves Shifted-Power Nullities)
Assume that $S$ and $T$ are similar, so there exists an invertible operator $P \in \mathcal{L}(V)$ ([[Chapter 4 - Invertibility and Isomorphisms]]) such that $S = P T P^{-1}$. Fix $\lambda \in \mathbb{C}$ and an integer $k \ge 1$. By linearity of $P$ and $P I_V P^{-1} = I_V$,
$$
\begin{gather}
S - \lambda I_V = P T P^{-1} - \lambda P I_V P^{-1} = P(T - \lambda I_V) P^{-1}. \tag{1}
\end{gather}
$$
By induction on $k \ge 1$, using associativity of operator composition ([[Chapter 1 - Vector Space of Linear Maps]]) and $P^{-1} P = I_V$,
$$
\begin{gather}
(S - \lambda I_V)^k = P(T - \lambda I_V)^k P^{-1}. \tag{2}
\end{gather}
$$
For any $v \in V$, $(T - \lambda I_V)^k v = 0_V$ holds if and only if $P(T - \lambda I_V)^k v = 0_V$ (since $P$ is injective), which by step 2 is equivalent to $(S - \lambda I_V)^k (Pv) = 0_V$. Because $P$ is an isomorphism on $V$ ([[Chapter 4 - Invertibility and Isomorphisms]]), restricting $P$ to $\operatorname{null}(T - \lambda I_V)^k$ defines an isomorphism onto $\operatorname{null}(S - \lambda I_V)^k$. By [[Chapter 3 - Dimension]], isomorphic finite-dimensional vector spaces have equal dimension, so
$$
\begin{gather}
\dim\operatorname{null}(S - \lambda I_V)^k = \dim\operatorname{null}(T - \lambda I_V)^k. \tag{3}
\end{gather}
$$

---
### Step 2 ((ii) $\implies$ (iii): Identical Shifted-Power Nullities Imply Identical Jordan Forms)
Assume that $\dim\operatorname{null}(S - \lambda I_V)^k = \dim\operatorname{null}(T - \lambda I_V)^k$ for all $\lambda \in \mathbb{C}$ and all integers $k \ge 1$; the equality also holds at $k = 0$ since $(S - \lambda I_V)^0 = (T - \lambda I_V)^0 = I_V$ has nullity $0$. By [[Proof of Existence of a Jordan Basis and Jordan Canonical Form over C]], $S$ and $T$ admit Jordan bases $\mathcal{B}_S$ and $\mathcal{B}_T$ of $V$, respectively. Applying [[Proof of Weyr-Ferrers Counting Formula for Jordan Block Sizes]] to both $S$ and $T$ yields, for every $\lambda \in \mathbb{C}$ and every integer $k \ge 1$,
$$
\begin{gather}
b_k(\lambda, S) = 2\dim\operatorname{null}(S - \lambda I_V)^k - \dim\operatorname{null}(S - \lambda I_V)^{k-1} - \dim\operatorname{null}(S - \lambda I_V)^{k+1} \\[2mm]
= 2\dim\operatorname{null}(T - \lambda I_V)^k - \dim\operatorname{null}(T - \lambda I_V)^{k-1} - \dim\operatorname{null}(T - \lambda I_V)^{k+1} = b_k(\lambda, T). \tag{4}
\end{gather}
$$
By the block-bijection argument of [[Proof of Uniqueness of the Jordan Canonical Form up to Block Permutation]], step 4 implies that $\mathcal{M}(S, \mathcal{B}_S)$ and $\mathcal{M}(T, \mathcal{B}_T)$ consist of the exact same Jordan blocks up to a permutation of the diagonal blocks.

---
### Step 3 ((iii) $\implies$ (i): Identical Jordan Forms Imply Similarity)
Assume that $S$ and $T$ admit Jordan bases $\mathcal{B}_S$ and $\mathcal{B}_T$ of $V$ whose Jordan canonical form matrices $\mathcal{M}(S, \mathcal{B}_S)$ and $\mathcal{M}(T, \mathcal{B}_T)$ differ at most by a permutation of diagonal Jordan blocks. Reordering the Jordan chains in $\mathcal{B}_S$ according to this block permutation produces a permuted basis $\widetilde{\mathcal{B}}_S = (\tilde{u}_1, \dots, \tilde{u}_n)$ of $V$ ([[Chapter 3 - Dimension]]) while permuting the diagonal blocks of $\mathcal{M}(S, \mathcal{B}_S)$ to match $\mathcal{M}(T, \mathcal{B}_T)$:
$$
\begin{gather}
\mathcal{M}(S, \widetilde{\mathcal{B}}_S) = \mathcal{M}(T, \mathcal{B}_T). \tag{5}
\end{gather}
$$
Write $\mathcal{B}_T = (v_1, \dots, v_n)$ and denote the common $(i, r)$-entry of the matrices in step 5 by $c_{i,r} \in \mathbb{C}$ ($1 \le i, r \le n$). Because $\mathcal{B}_T$ and $\widetilde{\mathcal{B}}_S$ are both bases of $V$ of length $n$, [[Chapter 4 - Invertibility and Isomorphisms]] guarantees the existence of a unique invertible linear operator $P \in \mathcal{L}(V)$ satisfying $P(v_r) = \tilde{u}_r$ for all $r \in \{1, \dots, n\}$. For every $r \in \{1, \dots, n\}$, linearity of $P$ and step 5 give
$$
\begin{gather}
(P T)(v_r) = P(T v_r) = P\!\left(\sum_{i=1}^n c_{i,r} v_i\right) = \sum_{i=1}^n c_{i,r} P(v_i) = \sum_{i=1}^n c_{i,r} \tilde{u}_i = S(\tilde{u}_r) = (S P)(v_r). \tag{6}
\end{gather}
$$
Because the linear operators $PT$ and $SP$ agree on the basis $\mathcal{B}_T$ of $V$, [[Chapter 1 - Vector Space of Linear Maps]] (uniqueness of linear maps determined on a basis, [[Chapter 3 - Matrices]]) forces $PT = SP$. Composing on the right with $P^{-1}$ yields $S = P T P^{-1}$, proving that $S$ and $T$ are similar.
$$\textbf{Q.E.D.}$$