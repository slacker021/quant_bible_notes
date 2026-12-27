---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ of dimension $n := \dim V \ge 0$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$. Taking the [[Proof of Algebraic Properties of Fn|coordinate space]] $V = \mathbb{F}^2$ over $\mathbb{F}$$ with $T := (1_{\mathbb{F}} + 1_{\mathbb{F}}) I_{\mathbb{F}^2}$—whose matrix with respect to every basis of $\mathbb{F}^2$ equals $(1_{\mathbb{F}} + 1_{\mathbb{F}}) I_2$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($\dim V = 0$ and $\dim V = 1$)
1. **Zero Space ($\dim V = 0$):** Because $V$ is finite-dimensional with $\dim V = 0$, it [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|possesses a basis]] of [[Proof of Invariance of Basis Length|length]] $0$, namely the empty list $()$; hence $V = \operatorname{span}(()) = \{0_V\}$, and by [[Proof of Uniqueness of Basis Classification|the uniqueness of basis classification]], $()$ is the unique basis of $V$. With respect to $()$, $\mathcal{M}(T)$ is vacuously the unique empty $0$-by-$0$ matrix; simultaneously, $T(0_V) = 0_V = (0_{\mathbb{F}} I_V)(0_V)$ by [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero under linear maps]], so $T = 0_{\mathbb{F}} I_V$ holds unconditionally. Both sides of the equivalence hold.
2. **One-Dimensional Space ($\dim V = 1$):** By [[Proof of Scalar-Multiple Classification of Operators on One-Dimensional Spaces|the scalar-multiple classification of operators on one-dimensional spaces]], every operator $T \in \mathcal{L}(V)$ satisfies $T = \lambda I_V$ for some scalar $\lambda \in \mathbb{F}$. For every basis $(v_1)$ of $V$, $T v_1 = \lambda v_1$, so $\mathcal{M}(T, (v_1)) = (\lambda) \in \mathbb{F}^{1, 1}$, which is independent of the choice of basis $(v_1)$. Both sides of the equivalence hold unconditionally.

---
### Converse Direction ($T = \lambda I_V \implies$ Basis-Invariant Matrix, $\dim V \ge 2$)
Assume henceforth that $n := \dim V \ge 2$. Suppose that $T = \lambda I_V$ for some $\lambda \in \mathbb{F}$. Let $v_1, \dots, v_n$ be an arbitrary basis of $V$. For every $k \in \{1, \dots, n\}$, $T v_k = \lambda v_k = \sum_{j=1}^n (\lambda I_n)_{j, k} v_j$, where $I_n \in \mathbb{F}^{n, n}$ is the $n$-by-$n$ [[Chapter 4 - Invertibility and Isomorphisms|identity matrix]]. By [[Proof of the Unique Representation Criterion for a Basis|the unique representation criterion for a basis]], $\mathcal{M}(T, (v_1, \dots, v_n)) = \lambda I_n$. Because $\lambda I_n$ depends only on $\lambda$ and $n$ and not on $v_1, \dots, v_n$, $T$ has the same matrix with respect to every basis of $V$.

---
### Forward Direction (Basis-Invariant Matrix $\implies T = \lambda I_V$, $\dim V \ge 2$)
Conversely, assume that $T$ has the same matrix with respect to every basis of $V$. By [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|the existence of a basis in finite-dimensional vector spaces]] and [[Proof of Invariance of Basis Length|the invariance of basis length]], choose a basis $v_1, \dots, v_n$ of $V$, and set:
$$
\begin{gather}
A := \mathcal{M}\big(T, (v_1, \dots, v_n)\big) \in \mathbb{F}^{n, n} \tag{1}
\end{gather}
$$
By the [[Chapter 3 - Matrices|definition]] of $A$, $T v_k = \sum_{i=1}^n A_{i, k} v_i$ for every $k \in \{1, \dots, n\}$. (Equivalently, by [[Proof of the Change-of-Basis Formula|the change-of-basis formula]], $C^{-1} A C = A$ for every change-of-basis matrix $C$, and the two explicit basis changes below isolate the off-diagonal and diagonal constraints directly.)

1. **Vanishing of Off-Diagonal Entries:** Fix arbitrary distinct indices $j, k \in \{1, \dots, n\}$ ($j \neq k$). Define a new list $u_1, \dots, u_n$ in $V$ by $u_k := -v_k$ and $u_r := v_r$ for every $r \in \{1, \dots, n\} \setminus \{k\}$. If scalars $c_1, \dots, c_n \in \mathbb{F}$ satisfy $\sum_{r=1}^n c_r u_r = 0_V$, then $(-c_k) v_k + \sum_{r \neq k} c_r v_r = 0_V$, which by linear independence of $v_1, \dots, v_n$ forces $-c_k = 0_{\mathbb{F}}$ and $c_r = 0_{\mathbb{F}}$ ($r \neq k$), whence $c_1 = \dots = c_n = 0_{\mathbb{F}}$. Because $u_1, \dots, u_n$ is linearly independent of length $n = \dim V$, [[Proof that a Linearly Independent List of Full Dimension is a Basis|the full-dimension linear independence criterion]] certifies that $u_1, \dots, u_n$ is a basis of $V$.

   Applying $T$ to $u_k = -v_k$ using [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of linear combinations by linear maps]] and substituting $v_k = -u_k$ and $v_i = u_i$ ($i \neq k$) gives:
$$
\begin{gather}
T u_k = -T v_k = -\sum_{i=1}^n A_{i, k} v_i = A_{k, k} u_k + \sum_{i \neq k} (-A_{i, k}) u_i \tag{2}
\end{gather}
$$
   By [[Proof of the Unique Representation Criterion for a Basis|the unique representation criterion for a basis]], step 2 gives the $(j, k)$-entry of $\mathcal{M}(T, (u_1, \dots, u_n))$ as $-A_{j, k}$ (since $j \neq k$). By hypothesis, $\mathcal{M}(T, (u_1, \dots, u_n)) = A$, forcing $-A_{j, k} = A_{j, k}$, so $(1_{\mathbb{F}} + 1_{\mathbb{F}}) A_{j, k} = 0_{\mathbb{F}}$. Because $1_{\mathbb{F}} + 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$ in $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$, this forces $A_{j, k} = 0_{\mathbb{F}}$. Because $j$ and $k$ were arbitrary distinct indices, $A_{j, k} = 0_{\mathbb{F}}$ for all $j, k \in \{1, \dots, n\}$ with $j \neq k$. Consequently:
$$
\begin{gather}
T v_k = A_{k, k} v_k \qquad \text{for every } k \in \{1, \dots, n\} \tag{3}
\end{gather}
$$
2. **Equality of Diagonal Entries:** Fix any $k \in \{2, \dots, n\}$ (valid because $n \ge 2$). Define $w_1, \dots, w_n$ by swapping $v_1$ and $v_k$: $w_1 := v_k$, $w_k := v_1$, and $w_r := v_r$ for every $r \in \{1, \dots, n\} \setminus \{1, k\}$. Any linear relation $\sum_{r=1}^n d_r w_r = 0_V$ rearranges by commutativity of addition in $V$ to $d_k v_1 + d_1 v_k + \sum_{r \notin \{1, k\}} d_r v_r = 0_V$, forcing $d_1 = \dots = d_n = 0_{\mathbb{F}}$; hence [[Proof that a Linearly Independent List of Full Dimension is a Basis|the full-dimension linear independence criterion]] certifies that $w_1, \dots, w_n$ is a basis of $V$.

   By step 3:
$$
\begin{gather}
T w_1 = T v_k = A_{k, k} v_k = A_{k, k} w_1 \tag{4}
\end{gather}
$$
   By [[Proof of the Unique Representation Criterion for a Basis|the unique representation criterion for a basis]], step 4 implies that the $(1, 1)$-entry of $\mathcal{M}(T, (w_1, \dots, w_n))$ equals $A_{k, k}$. Because $\mathcal{M}(T, (w_1, \dots, w_n)) = A$ by hypothesis, comparing $(1, 1)$-entries yields $A_{k, k} = A_{1, 1}$ for every $k \in \{2, \dots, n\}$.
3. **Conclusion:** Set $\lambda := A_{1, 1} \in \mathbb{F}$. By step 3 and $A_{k, k} = \lambda$, every $k \in \{1, \dots, n\}$ satisfies:
$$
\begin{gather}
T v_k = \lambda v_k = (\lambda I_V) v_k \tag{5}
\end{gather}
$$
   Because $T$ and $\lambda I_V$ both belong to $\mathcal{L}(V)$ and agree on the basis $v_1, \dots, v_n$ of $V$ by step 5, the uniqueness clause of [[Proof of the Linear Map Lemma|the Linear Map Lemma]] forces $T = \lambda I_V$.
$$\textbf{Q.E.D.}$$