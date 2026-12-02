---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), let $U$ be a subspace of $V$, and let $S \in \mathcal{L}(U, V)$ be a linear map ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with the subspace $U = \{(x_1, 0_{\mathbb{F}}) : x_1 \in \mathbb{F}\}$ (by [[Proof of the Subspace Criterion]]) and the injective map $S(x_1, 0_{\mathbb{F}}) := (0_{\mathbb{F}}, x_1)$—extended by the invertible operator $T(x_1, x_2) := (x_2, x_1)$ in $\mathcal{L}(\mathbb{F}^2)$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Forward Direction (Invertible Extension Exists $\implies S$ Is Injective)
Assume that there exists an invertible operator $T \in \mathcal{L}(V)$ ([[Chapter 4 - Invertibility and Isomorphisms]]) such that $Tu = Su$ for every $u \in U$. By [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps]], $T$ is injective. Let $u_1, u_2 \in U$ be arbitrary vectors satisfying $Su_1 = Su_2$. Then:
$$
\begin{gather}
Tu_1 = Su_1 = Su_2 = Tu_2 \tag{1}
\end{gather}
$$
Because $T$ is injective, step 1 forces $u_1 = u_2$, proving that $S$ is injective ([[Chapter 2 - Null Spaces and Ranges]]).

---
### Converse Direction ($S$ Is Injective $\implies$ Invertible Extension Exists)
Conversely, assume that $S \in \mathcal{L}(U, V)$ is injective.

1. **Boundary Case ($U = \{0_V\}$):** Set $T := I_V \in \mathcal{L}(V)$ ([[Chapter 1 - Vector Space of Linear Maps]]). By Proposition 3 of [[Proof of Algebraic Properties of Products of Linear Maps]], $I_V I_V = I_V$, so $T$ is invertible with $T^{-1} = I_V$. At the sole element $0_V \in U$, Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] gives $T(0_V) = 0_V = S(0_V)$, so $Tu = Su$ for all $u \in U$.
2. **Boundary Case ($U = V$):** Here $S \in \mathcal{L}(V)$ is an injective operator on the finite-dimensional space $V$. By [[Proof of Equivalence of Invertibility Injectivity and Surjectivity on Equidimensional Spaces]] (with $W = V$), $S$ is invertible. Setting $T := S \in \mathcal{L}(V)$ yields an invertible operator satisfying $Tu = Su$ for all $u \in U$.
3. **General Case ($\{0_V\} \subsetneq U \subsetneq V$):** Assume henceforth that $\{0_V\} \subsetneq U \subsetneq V$. Because $U$ is a subspace of the finite-dimensional space $V$, [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]] guarantees that $U$ is finite-dimensional. By [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]], [[Proof of Invariance of Basis Length]], and [[Proof that Span is the Smallest Containing Subspace]] ($\operatorname{span}(()) = \{0_V\} \neq U$), $U$ possesses a basis $u_1, \dots, u_m$ of length $m := \dim U \ge 1$.

   Because the vector space operations on $U$ are restrictions of those on $V$ ([[Proof of the Subspace Criterion]]), $u_1, \dots, u_m$ is linearly independent in $V$. Applying [[Proof that Every Linearly Independent List Extends to a Basis]] in $V$ yields vectors $v_1, \dots, v_r \in V$ (with $r \ge 1$ because $\operatorname{span}(u_1, \dots, u_m) = U \neq V$) such that:
$$
\begin{gather}
u_1, \dots, u_m, v_1, \dots, v_r \quad \text{is a basis of } V \tag{2}
\end{gather}
$$
   By [[Proof of Invariance of Basis Length]], step 2 gives $\dim V = m + r$.

   Meanwhile, because $S \in \mathcal{L}(U, V)$ is injective and $u_1, \dots, u_m$ is linearly independent in $U$, Proposition 1 of [[Proof of Image Preservation of Linear Independence and Spanning Lists]] guarantees that $Su_1, \dots, Su_m$ is linearly independent in $V$. Applying [[Proof that Every Linearly Independent List Extends to a Basis]] in $V$ yields vectors $w_1, \dots, w_s \in V$ ($s \ge 0$) such that:
$$
\begin{gather}
Su_1, \dots, Su_m, w_1, \dots, w_s \quad \text{is a basis of } V \tag{3}
\end{gather}
$$
   By [[Proof of Invariance of Basis Length]], step 3 gives $m + s = \dim V = m + r$, forcing $s = r \ge 1$.

   By [[Proof of the Linear Map Lemma]] applied to the basis in step 2, there exists a unique linear operator $T \in \mathcal{L}(V)$ satisfying:
$$
\begin{gather}
Tu_j := Su_j \quad (1 \le j \le m), \qquad Tv_k := w_k \quad (1 \le k \le r) \tag{4}
\end{gather}
$$
   Because $T$ maps the basis $u_1, \dots, u_m, v_1, \dots, v_r$ of $V$ to the basis $Su_1, \dots, Su_m, w_1, \dots, w_r$ of $V$ in step 3, [[Proof of Basis-Mapping Characterization of Invertible Operators]] ((c) $\implies$ (a)) certifies that $T$ is invertible. Finally, let $u \in U$ be arbitrary. Because $u_1, \dots, u_m$ is a basis of $U$, [[Proof of the Unique Representation Criterion for a Basis]] yields scalars $c_1, \dots, c_m \in \mathbb{F}$ such that $u = \sum_{j=1}^m c_j u_j$. Applying Proposition 3 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] to $T$ and $S$ together with step 4 yields:
$$
\begin{gather}
Tu = T\!\left(\sum_{j=1}^m c_j u_j\right) = \sum_{j=1}^m c_j (Tu_j) = \sum_{j=1}^m c_j (Su_j) = S\!\left(\sum_{j=1}^m c_j u_j\right) = Su \tag{5}
\end{gather}
$$
   Step 5 shows that $Tu = Su$ for every $u \in U$, completing the proof.
$$\textbf{Q.E.D.}$$