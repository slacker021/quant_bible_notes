---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), and let $\varphi : \mathcal{L}(V) \to \mathbb{F}$ be a linear functional ($\varphi \in (\mathcal{L}(V))'$, [[Chapter 6 - Duality]]). Taking $V = \mathbb{F}^2$ ($n = 2$) over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $\varphi(T) := 3 \operatorname{tr}(T)$ supplies an explicit non-degenerate witness: by [[Proof of Linearity, Cyclic Invariance, and Non-Commutator Identity Obstruction of Operator Trace]], $\varphi$ is linear, satisfies $\varphi(ST) = 3\operatorname{tr}(ST) = 3\operatorname{tr}(TS) = \varphi(TS)$ (and $\varphi([S, T]) = 0_{\mathbb{F}}$) for all $S, T \in \mathcal{L}(V)$, satisfies $\varphi(PTP^{-1}) = 3\operatorname{tr}(PTP^{-1}) = 3\operatorname{tr}(T) = \varphi(T)$ for every invertible $P \in \mathcal{L}(V)$, and obeys $\varphi(T) = c \operatorname{tr}(T)$ with $c = 3 = \varphi(I_V)/(2 \cdot 1_{\mathbb{F}})$.

---
# Part 1
First, observe that for every $n \ge 0$ and all $S, T \in \mathcal{L}(V)$, linearity of $\varphi$ yields
$$
\begin{gather}
\varphi([S, T]) = \varphi(ST - TS) = \varphi(ST) - \varphi(TS). \tag{1}
\end{gather}
$$
Hence $\varphi(ST) = \varphi(TS)$ holds for all $S, T \in \mathcal{L}(V)$ if and only if $\varphi([S, T]) = 0_{\mathbb{F}}$ holds for all $S, T \in \mathcal{L}(V)$, establishing the parenthetical equivalence inside condition 1.

Next, consider the boundary case $n = 0$. Here $V = \{0_V\}$ ([[Chapter 3 - Dimension]]), so $\mathcal{L}(V) = \{0_{\mathcal{L}(V)}\}$ and the only linear operator on $V$ is $0_{\mathcal{L}(V)}$ (with $I_V = 0_{\mathcal{L}(V)}$). By linearity of $\varphi$ (a linear map sends zero to zero), $\varphi(0_{\mathcal{L}(V)}) = 0_{\mathbb{F}}$, and by the empty-sum definition of the operator trace, $\operatorname{tr}(0_{\mathcal{L}(V)}) = 0_{\mathbb{F}}$. Consequently, conditions 1 and 2 hold identically on $\mathcal{L}(V)$, and condition 3 holds for every scalar $c \in \mathbb{F}$ because $\varphi(0_{\mathcal{L}(V)}) = 0_{\mathbb{F}} = c \cdot 0_{\mathbb{F}} = c \operatorname{tr}(0_{\mathcal{L}(V)})$ (so $c = 0_{\mathbb{F}}$ is a canonical choice, although uniqueness of $c$ requires $n \ge 1$).

Assume henceforth that $n \ge 1$.

---
# Part 2
Assume condition 1: $\varphi(ST) = \varphi(TS)$ for all $S, T \in \mathcal{L}(V)$. Let $T \in \mathcal{L}(V)$ and let $P \in \mathcal{L}(V)$ be invertible with inverse $P^{-1} \in \mathcal{L}(V)$ ([[Chapter 4 - Invertibility and Isomorphisms]]). Applying condition 1 to the pair $(PT, P^{-1})$ and using associativity of composition gives
$$
\begin{gather}
\varphi(PTP^{-1}) = \varphi\big((PT)P^{-1}\big) = \varphi\big(P^{-1}(PT)\big) = \varphi\big((P^{-1}P)T\big) = \varphi(I_V T) = \varphi(T). \tag{2}
\end{gather}
$$
Thus condition 2 holds.

---
# Part 3
Assume condition 2: $\varphi(PTP^{-1}) = \varphi(T)$ for every $T \in \mathcal{L}(V)$ and every invertible $P \in \mathcal{L}(V)$. Fix an ordered basis $\mathcal{B} = (v_1, \dots, v_n)$ of $V$ ([[Chapter 2 - Bases]]). For each pair $j, k \in \{1, \dots, n\}$, let $E_{j, k} \in \mathcal{L}(V)$ be the unique linear operator (determined on $\mathcal{B}$, [[Chapter 1 - Vector Space of Linear Maps]]) satisfying $E_{j, k} v_k = v_j$ and $E_{j, k} v_r = 0_V$ for all $r \in \{1, \dots, n\} \setminus \{k\}$.

- **Off-diagonal vanishing ($j \neq k$):** Suppose $j, k \in \{1, \dots, n\}$ with $j \neq k$ (this case is vacuous when $n = 1$). Let $D_j \in \mathcal{L}(V)$ be the unique linear operator determined on $\mathcal{B}$ by $D_j v_j = -v_j$ and $D_j v_r = v_r$ for all $r \neq j$. Checking on every basis vector gives $D_j^2 v_j = D_j(-v_j) = v_j$ and $D_j^2 v_r = D_j v_r = v_r$ for $r \neq j$, so $D_j^2 = I_V$; hence $D_j$ is invertible with $D_j^{-1} = D_j$ ([[Chapter 4 - Invertibility and Isomorphisms]]). Moreover, since $k \neq j$,
  - $(D_j E_{j, k} D_j) v_k = D_j E_{j, k} v_k = D_j v_j = -v_j = -E_{j, k} v_k$, and
  - for every $r \neq k$, $D_j v_r = \pm v_r$, so $(D_j E_{j, k} D_j) v_r = D_j(\pm E_{j, k} v_r) = D_j 0_V = 0_V = -E_{j, k} v_r$.
  
  Hence $D_j E_{j, k} D_j^{-1} = -E_{j, k}$. Applying condition 2 and linearity of $\varphi$ yields
  $$
  \begin{gather}
  \varphi(E_{j, k}) = \varphi(D_j E_{j, k} D_j^{-1}) = \varphi(-E_{j, k}) = -\varphi(E_{j, k}), \tag{3}
  \end{gather}
  $$
  so $(2 \cdot 1_{\mathbb{F}})\varphi(E_{j, k}) = 0_{\mathbb{F}}$. Because $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ has characteristic zero ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), $2 \cdot 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$, forcing $\varphi(E_{j, k}) = 0_{\mathbb{F}}$.

- **Equality of diagonal images:** Let $j, k \in \{1, \dots, n\}$. If $j = k$, then $\varphi(E_{j, j}) = \varphi(E_{k, k})$ trivially. If $j \neq k$, let $Q_{j, k} \in \mathcal{L}(V)$ be the unique linear operator determined on $\mathcal{B}$ by $Q_{j, k} v_j = v_k$, $Q_{j, k} v_k = v_j$, and $Q_{j, k} v_r = v_r$ for all $r \notin \{j, k\}$. Evaluating on $\mathcal{B}$ gives $Q_{j, k}^2 = I_V$, so $Q_{j, k}$ is invertible with $Q_{j, k}^{-1} = Q_{j, k}$. Evaluating $Q_{j, k} E_{j, j} Q_{j, k}$ on $\mathcal{B}$ gives:
  - $(Q_{j, k} E_{j, j} Q_{j, k}) v_k = Q_{j, k} E_{j, j} v_j = Q_{j, k} v_j = v_k = E_{k, k} v_k$,
  - $(Q_{j, k} E_{j, j} Q_{j, k}) v_j = Q_{j, k} E_{j, j} v_k = Q_{j, k} 0_V = 0_V = E_{k, k} v_j$, and
  - $(Q_{j, k} E_{j, j} Q_{j, k}) v_r = Q_{j, k} E_{j, j} v_r = Q_{j, k} 0_V = 0_V = E_{k, k} v_r$ for all $r \notin \{j, k\}$.
  
  Hence $Q_{j, k} E_{j, j} Q_{j, k}^{-1} = E_{k, k}$, and condition 2 yields $\varphi(E_{k, k}) = \varphi(E_{j, j})$.

Set $c := \varphi(E_{1, 1}) \in \mathbb{F}$, so that $\varphi(E_{j, j}) = c$ for all $j \in \{1, \dots, n\}$ and $\varphi(E_{j, k}) = 0_{\mathbb{F}}$ for all $j \neq k$. For any $T \in \mathcal{L}(V)$, let $M := \mathcal{M}(T, \mathcal{B}) \in \mathbb{F}^{n, n}$ ([[Chapter 3 - Matrices]]). For each $r \in \{1, \dots, n\}$,
$$
\begin{gather}
\left(\sum_{j=1}^n \sum_{k=1}^n M_{j, k} E_{j, k}\right) v_r = \sum_{j=1}^n \sum_{k=1}^n M_{j, k}(E_{j, k} v_r) = \sum_{j=1}^n M_{j, r} v_j = T v_r, \tag{4}
\end{gather}
$$
so $T = \sum_{j=1}^n \sum_{k=1}^n M_{j, k} E_{j, k}$. Applying linearity of $\varphi$, step 3, the equality $\varphi(E_{j, j}) = c$, and [[Proof of Equality of Operator Trace and Matrix Trace]] produces
$$
\begin{gather}
\varphi(T) = \sum_{j=1}^n \sum_{k=1}^n M_{j, k} \varphi(E_{j, k}) = \sum_{j=1}^n M_{j, j} c = c \sum_{j=1}^n M_{j, j} = c \operatorname{tr}(M) = c \operatorname{tr}(T). \tag{5}
\end{gather}
$$
Because $n \ge 1$ and $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ has characteristic zero, $n \cdot 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$. By [[Proof of Linearity, Cyclic Invariance, and Non-Commutator Identity Obstruction of Operator Trace]], $\operatorname{tr}(I_V) = n \cdot 1_{\mathbb{F}}$. If $c' \in \mathbb{F}$ also satisfies $\varphi(T) = c' \operatorname{tr}(T)$ for all $T \in \mathcal{L}(V)$, evaluating step 5 and the analogous identity for $c'$ at $T = I_V$ gives
$$
\begin{gather}
c'(n \cdot 1_{\mathbb{F}}) = c' \operatorname{tr}(I_V) = \varphi(I_V) = c \operatorname{tr}(I_V) = c(n \cdot 1_{\mathbb{F}}). \tag{6}
\end{gather}
$$
Dividing step 6 by $n \cdot 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$ forces $c' = c$ and yields the unique scalar formula
$$
\begin{gather}
c = \frac{\varphi(I_V)}{n \cdot 1_{\mathbb{F}}}. \tag{7}
\end{gather}
$$
Thus condition 3 holds with unique $c$ given by step 7.

---
# Part 4
Assume condition 3: there exists $c \in \mathbb{F}$ such that $\varphi(T) = c \operatorname{tr}(T)$ for every $T \in \mathcal{L}(V)$. Then for all $S, T \in \mathcal{L}(V)$, cyclic invariance of the operator trace ([[Proof of Linearity, Cyclic Invariance, and Non-Commutator Identity Obstruction of Operator Trace]]) gives
$$
\begin{gather}
\varphi(ST) = c \operatorname{tr}(ST) = c \operatorname{tr}(TS) = \varphi(TS). \tag{8}
\end{gather}
$$
Thus condition 1 holds. Combining step 2, step 5, step 7, and step 8 establishes the equivalence of conditions 1, 2, and 3 for every $n \ge 1$ (and Part 1 establishes their equivalence for $n = 0$).

Finally, assume $n \ge 1$. By [[Proof of Linearity, Cyclic Invariance, and Non-Commutator Identity Obstruction of Operator Trace]], $\operatorname{tr}$ itself is a linear functional on $\mathcal{L}(V)$ satisfying $\operatorname{tr}(ST) = \operatorname{tr}(TS)$ for all $S, T \in \mathcal{L}(V)$ and $\operatorname{tr}(I_V) = n \cdot 1_{\mathbb{F}}$. Conversely, if $\varphi \in (\mathcal{L}(V))'$ satisfies $\varphi(ST) = \varphi(TS)$ for all $S, T \in \mathcal{L}(V)$ together with $\varphi(I_V) = n \cdot 1_{\mathbb{F}}$, then the established equivalence `(1) => (3)` and step 7 give $\varphi(T) = c \operatorname{tr}(T)$ for every $T \in \mathcal{L}(V)$ with $c = (n \cdot 1_{\mathbb{F}})/(n \cdot 1_{\mathbb{F}}) = 1_{\mathbb{F}}$, so $\varphi = \operatorname{tr}$.
$$\textbf{Q.E.D.}$$
