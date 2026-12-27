---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, let $U$ be a subspace of $V$, and let $S \in \mathcal{L}(U, V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ (a [[Proof of Algebraic Properties of Fn|vector space]]) with the [[Proof of the Subspace Criterion|subspace]] $U = \{(x_1, 0_{\mathbb{F}}) : x_1 \in \mathbb{F}\}$ and the injective map $S(x_1, 0_{\mathbb{F}}) := (0_{\mathbb{F}}, x_1)$—extended by the invertible operator $T(x_1, x_2) := (x_2, x_1)$ in $\mathcal{L}(\mathbb{F}^2)$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Forward Direction (Invertible Extension Exists $\implies S$ Is Injective)
Assume that there exists an [[Chapter 4 - Invertibility and Isomorphisms|invertible operator]] $T \in \mathcal{L}(V)$ such that $Tu = Su$ for every $u \in U$. Since [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|invertibility is equivalent to bijectivity for linear maps]], $T$ is injective. Let $u_1, u_2 \in U$ be arbitrary vectors satisfying $Su_1 = Su_2$. Then:
$$
\begin{gather}
Tu_1 = Su_1 = Su_2 = Tu_2 \tag{1}
\end{gather}
$$
Because $T$ is injective, step 1 forces $u_1 = u_2$, proving that $S$ is [[Chapter 2 - Null Spaces and Ranges|injective]].

---
### Converse Direction ($S$ Is Injective $\implies$ Invertible Extension Exists)
Conversely, assume that $S \in \mathcal{L}(U, V)$ is injective.

1. **Boundary Case ($U = \{0_V\}$):** Set $T := I_V$ in the [[Chapter 1 - Vector Space of Linear Maps|space of linear operators]] $\mathcal{L}(V)$. Since [[Proof of Algebraic Properties of Products of Linear Maps|the identity operator satisfies]] $I_V I_V = I_V$, $T$ is invertible with $T^{-1} = I_V$. At the sole element $0_V \in U$, [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linear maps preserve zero]], giving $T(0_V) = 0_V = S(0_V)$, so $Tu = Su$ for all $u \in U$.
2. **Boundary Case ($U = V$):** Here $S \in \mathcal{L}(V)$ is an injective operator on the finite-dimensional space $V$. Because [[Proof of Equivalence of Invertibility Injectivity and Surjectivity on Equidimensional Spaces|injectivity implies invertibility on equidimensional spaces]] (with $W = V$), $S$ is invertible. Setting $T := S \in \mathcal{L}(V)$ yields an invertible operator satisfying $Tu = Su$ for all $u \in U$.
3. **General Case ($\{0_V\} \subsetneq U \subsetneq V$):** Assume henceforth that $\{0_V\} \subsetneq U \subsetneq V$. Because $U$ is a subspace of the finite-dimensional space $V$, [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|every subspace of a finite-dimensional vector space is finite-dimensional]], so $U$ is finite-dimensional. Since [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|every finite-dimensional vector space has a basis]], [[Proof of Invariance of Basis Length|all bases have the same length]], and the [[Proof that Span is the Smallest Containing Subspace|span of the empty list]] is $\{0_V\} \neq U$, $U$ possesses a basis $u_1, \dots, u_m$ of length $m := \dim U \ge 1$.

   Because the [[Proof of the Subspace Criterion|subspace vector space operations]] on $U$ are restrictions of those on $V$, $u_1, \dots, u_m$ is linearly independent in $V$. [[Proof that Every Linearly Independent List Extends to a Basis|Extending this linearly independent list to a basis]] of $V$ yields vectors $v_1, \dots, v_r \in V$ (with $r \ge 1$ because $\operatorname{span}(u_1, \dots, u_m) = U \neq V$) such that:
$$
\begin{gather}
u_1, \dots, u_m, v_1, \dots, v_r \quad \text{is a basis of } V \tag{2}
\end{gather}
$$
   By [[Proof of Invariance of Basis Length|invariance of basis length]], step 2 gives $\dim V = m + r$.

   Meanwhile, because $S \in \mathcal{L}(U, V)$ is injective and $u_1, \dots, u_m$ is linearly independent in $U$, [[Proof of Image Preservation of Linear Independence and Spanning Lists|injective linear maps preserve linear independence]], so $Su_1, \dots, Su_m$ is linearly independent in $V$. [[Proof that Every Linearly Independent List Extends to a Basis|Extending this list to a basis]] of $V$ yields vectors $w_1, \dots, w_s \in V$ ($s \ge 0$) such that:
$$
\begin{gather}
Su_1, \dots, Su_m, w_1, \dots, w_s \quad \text{is a basis of } V \tag{3}
\end{gather}
$$
   By [[Proof of Invariance of Basis Length|invariance of basis length]], step 3 gives $m + s = \dim V = m + r$, forcing $s = r \ge 1$.

   By the [[Proof of the Linear Map Lemma|Linear Map Lemma]] applied to the basis in step 2, there exists a unique linear operator $T \in \mathcal{L}(V)$ satisfying:
$$
\begin{gather}
Tu_j := Su_j \quad (1 \le j \le m), \qquad Tv_k := w_k \quad (1 \le k \le r) \tag{4}
\end{gather}
$$
   Because $T$ maps the basis $u_1, \dots, u_m, v_1, \dots, v_r$ of $V$ to the basis $Su_1, \dots, Su_m, w_1, \dots, w_r$ of $V$ in step 3, the [[Proof of Basis-Mapping Characterization of Invertible Operators|basis-mapping characterization of invertible operators]] ((c) $\implies$ (a)) certifies that $T$ is invertible. Finally, let $u \in U$ be arbitrary. Because $u_1, \dots, u_m$ is a basis of $U$, every vector in $U$ has a [[Proof of the Unique Representation Criterion for a Basis|unique representation]] as $u = \sum_{j=1}^m c_j u_j$ for scalars $c_1, \dots, c_m \in \mathbb{F}$. Since [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linear maps preserve linear combinations]], applying this to $T$ and $S$ together with step 4 yields:
$$
\begin{gather}
Tu = T\!\left(\sum_{j=1}^m c_j u_j\right) = \sum_{j=1}^m c_j (Tu_j) = \sum_{j=1}^m c_j (Su_j) = S\!\left(\sum_{j=1}^m c_j u_j\right) = Su \tag{5}
\end{gather}
$$
   Step 5 shows that $Tu = Su$ for every $u \in U$, completing the proof.
$$\textbf{Q.E.D.}$$