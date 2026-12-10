---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$ where $W$ is finite-dimensional (without assuming $V$ is finite-dimensional), and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. Taking the [[Proof of Algebraic Properties of Fn|vector space]] $V = W = \mathbb{F}^2$ over $\mathbb{F}$ with $T = I_{\mathbb{F}^2}$ and $S = I_{\mathbb{F}^2}$—which satisfy $ST = I_{\mathbb{F}^2}$ and $TS = I_{\mathbb{F}^2}$—supplies an explicit non-degenerate witness satisfying the hypotheses of both propositions simultaneously.

---
# Proposition 1
The linear map $T \in \mathcal{L}(V, W)$ is [[Chapter 2 - Null Spaces and Ranges|injective]] if and only if there exists $S \in \mathcal{L}(W, V)$ such that $ST = I_V$.

##### Converse Direction
Assume that there exists $S \in \mathcal{L}(W, V)$ such that $ST = I_V$. Let $u, v \in V$ satisfy $Tu = Tv$. Applying $S$ to both sides yields:
$$
\begin{gather}
u = I_V u = (ST)u = S(Tu) = S(Tv) = (ST)v = I_V v = v \tag{1}
\end{gather}
$$
Step 1 confirms that $T$ is [[Chapter 2 - Null Spaces and Ranges|injective]].

##### Forward Direction
Assume conversely that $T$ is injective.

- **Boundary Case ($V = \{0_V\}$, including $W = \{0_W\}$):** Set $S := 0_{\mathcal{L}(W, \{0_V\})} \in \mathcal{L}(W, V)$ to be the [[Chapter 1 - Vector Space of Linear Maps|zero linear map]]. By [[Proof of Algebraic Properties of Products of Linear Maps|closure of linear maps under composition]], $ST \in \mathcal{L}(V)$, and at the sole element $0_V \in V$, $(ST)(0_V) = S(T(0_V)) = 0_V = I_V(0_V)$. By [[Chapter 4 - Functions and Cardinality|function equality]], $ST = I_V$.
- **Incompatibility of $W = \{0_W\}$ with $V \neq \{0_V\}$:** If $V \neq \{0_V\}$, choosing $v_0 \in V \setminus \{0_V\}$ gives $Tv_0 \neq 0_W$ by the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]], forcing $W \neq \{0_W\}$.
- **General Case ($V \neq \{0_V\}$, hence $W \neq \{0_W\}$):** Because $\operatorname{range} T$ is a [[Proof that the Range Is a Subspace|subspace]] of the finite-dimensional space $W$, [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|every subspace of a finite-dimensional vector space is finite-dimensional]], so $\operatorname{range} T$ is finite-dimensional. Moreover, choosing $v_0 \in V \setminus \{0_V\}$ gives $Tv_0 \in \operatorname{range} T \setminus \{0_W\}$ by the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]], so $\operatorname{range} T \neq \{0_W\}$. By the [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis in finite-dimensional vector spaces]] and the fact that [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]], select a basis $w_1, \dots, w_m$ of $\operatorname{range} T$ with $m \ge 1$. For each $k \in \{1, \dots, m\}$, because $w_k \in \operatorname{range} T$, the [[Chapter 2 - Null Spaces and Ranges|definition of the range]] yields a vector $v_k \in V$ such that:
$$
\begin{gather}
Tv_k = w_k \qquad \text{for every } k \in \{1, \dots, m\} \tag{2}
\end{gather}
$$
Because $\operatorname{range} T$ is a subspace of $W$, $w_1, \dots, w_m$ is linearly independent in $W$. Since [[Proof that Every Linearly Independent List Extends to a Basis|every linearly independent list extends to a basis]] in the finite-dimensional space $W$, we can extend $w_1, \dots, w_m$ to a basis $w_1, \dots, w_m, y_1, \dots, y_r$ of $W$ ($r \ge 0$, empty when $\operatorname{range} T = W$). By the [[Proof of the Linear Map Lemma|Linear Map Lemma]], define $S \in \mathcal{L}(W, V)$ uniquely by:
$$
\begin{gather}
Sw_k := v_k \quad (1 \le k \le m), \qquad Sy_j := 0_V \quad (1 \le j \le r \text{ when } r \ge 1) \tag{3}
\end{gather}
$$
Let $v \in V$ be arbitrary. Because $Tv \in \operatorname{range} T = \operatorname{span}(w_1, \dots, w_m)$, there exist scalars $c_1, \dots, c_m \in \mathbb{F}$ such that $Tv = \sum_{k=1}^m c_k w_k$. Applying step 2 and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linearity on linear combinations]] gives:
$$
\begin{gather}
Tv = \sum_{k=1}^m c_k (Tv_k) = T\!\left(\sum_{k=1}^m c_k v_k\right) \tag{4}
\end{gather}
$$
Because $T$ is injective, step 4 forces $v = \sum_{k=1}^m c_k v_k$. Applying $S$ via [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linearity on linear combinations]] and step 3 yields:
$$
\begin{gather}
(ST)(v) = S(Tv) = S\!\left(\sum_{k=1}^m c_k w_k\right) = \sum_{k=1}^m c_k (Sw_k) = \sum_{k=1}^m c_k v_k = v = I_V v \tag{5}
\end{gather}
$$
Because step 5 holds for every $v \in V$, [[Chapter 4 - Functions and Cardinality|function equality]] establishes $ST = I_V$.

---
# Proposition 2
The linear map $T \in \mathcal{L}(V, W)$ is [[Chapter 2 - Null Spaces and Ranges|surjective]] if and only if there exists $S \in \mathcal{L}(W, V)$ such that $TS = I_W$.

##### Converse Direction
Assume that there exists $S \in \mathcal{L}(W, V)$ such that $TS = I_W$. Let $w \in W$ be arbitrary. Because $Sw \in V$, the [[Chapter 2 - Null Spaces and Ranges|definition of the range]] gives:
$$
\begin{gather}
w = I_W w = (TS)w = T(Sw) \in \operatorname{range} T \tag{6}
\end{gather}
$$
Step 6 establishes $W \subseteq \operatorname{range} T \subseteq W$, so $\operatorname{range} T = W$ and $T$ is surjective.

##### Forward Direction
Assume conversely that $T$ is surjective, so $\operatorname{range} T = W$.

- **Boundary Case ($W = \{0_W\}$, including $V = \{0_V\}$):** Set $S := 0_{\mathcal{L}(\{0_W\}, V)} \in \mathcal{L}(W, V)$. At the sole element $0_W \in W$, the fact that [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linear maps preserve zero]] gives $(TS)(0_W) = T(S(0_W)) = T(0_V) = 0_W = I_W(0_W)$. By [[Chapter 4 - Functions and Cardinality|function equality]], $TS = I_W$.
- **General Case ($W \neq \{0_W\}$):** Because $W$ is finite-dimensional and nonzero, the [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis in finite-dimensional vector spaces]] and the fact that [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]] provide a basis $w_1, \dots, w_m$ of $W$ with $m \ge 1$. Because $\operatorname{range} T = W$, for each $k \in \{1, \dots, m\}$ there exists a preimage vector $v_k \in V$ satisfying:
$$
\begin{gather}
Tv_k = w_k \qquad \text{for every } k \in \{1, \dots, m\} \tag{7}
\end{gather}
$$
Applying the [[Proof of the Linear Map Lemma|Linear Map Lemma]] to the basis $w_1, \dots, w_m$ of $W$ defines a unique linear map $S \in \mathcal{L}(W, V)$ satisfying $Sw_k := v_k$ for every $k \in \{1, \dots, m\}$. By [[Proof of Algebraic Properties of Products of Linear Maps|closure of linear maps under composition]], $TS \in \mathcal{L}(W)$, and by step 7, for every $k \in \{1, \dots, m\}$:
$$
\begin{gather}
(TS)w_k = T(Sw_k) = Tv_k = w_k = I_W w_k \tag{8}
\end{gather}
$$
Because $TS$ and $I_W$ belong to $\mathcal{L}(W)$ and agree on the basis $w_1, \dots, w_m$ of $W$ by step 8, the uniqueness clause of the [[Proof of the Linear Map Lemma|Linear Map Lemma]] forces $TS = I_W$.
$$\textbf{Q.E.D.}$$