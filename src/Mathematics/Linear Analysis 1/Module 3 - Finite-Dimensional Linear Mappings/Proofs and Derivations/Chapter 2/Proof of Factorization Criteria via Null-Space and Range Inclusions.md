---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$, and let $S, T \in \mathcal{L}(V, W)$ be [[Chapter 1 - Vector Space of Linear Maps|linear maps]]. Taking $V = W = \mathbb{F}^2$ over $\mathbb{F}$ (via [[Proof of Algebraic Properties of Fn|the algebraic properties of]] $\mathbb{F}^n$) with $S(x_1, x_2) := (x_1, 0_{\mathbb{F}})$ and $T(x_1, x_2) := ((1_{\mathbb{F}} + 1_{\mathbb{F}})x_1, 0_{\mathbb{F}})$—for which $\operatorname{null} S = \operatorname{null} T = \{(0_{\mathbb{F}}, x_2) : x_2 \in \mathbb{F}\}$, $\operatorname{range} S = \operatorname{range} T = \{(x_1, 0_{\mathbb{F}}) : x_1 \in \mathbb{F}\}$, $T = ((1_{\mathbb{F}} + 1_{\mathbb{F}})I_{\mathbb{F}^2})S$, and $S = T((1_{\mathbb{F}} + 1_{\mathbb{F}})^{-1} I_{\mathbb{F}^2})$—supplies an explicit non-degenerate witness satisfying the hypotheses of both propositions simultaneously.

---
# Proposition 1
Assume that $W$ is finite-dimensional (without assuming $V$ is finite-dimensional). Then $\operatorname{null} S \subseteq \operatorname{null} T$ if and only if there exists $E \in \mathcal{L}(W)$ such that $T = ES$.

##### Converse Direction
Assume that there exists $E \in \mathcal{L}(W)$ such that $T = ES$. Let $v \in \operatorname{null} S$ be arbitrary, so $Sv = 0_W$ by [[Chapter 2 - Null Spaces and Ranges|the definition of the null space]]. Since [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linear maps preserve zero]], applying $E \in \mathcal{L}(W)$ yields:
$$
\begin{gather}
Tv = (ES)v = E(Sv) = E(0_W) = 0_W \tag{1}
\end{gather}
$$
Step 1 places $v \in \operatorname{null} T$, proving $\operatorname{null} S \subseteq \operatorname{null} T$.

##### Forward Direction
Assume conversely that $\operatorname{null} S \subseteq \operatorname{null} T$.

- **Boundary Case ($S = 0_{\mathcal{L}(V, W)}$, including $V = \{0_V\}$ and $W = \{0_W\}$):** Here $\operatorname{null} S = V$. Because $V = \operatorname{null} S \subseteq \operatorname{null} T \subseteq V$, it follows that $\operatorname{null} T = V$ and hence $T = 0_{\mathcal{L}(V, W)}$. Setting $E := 0_{\mathcal{L}(W)} \in \mathcal{L}(W)$ gives $(ES)v = E(0_W) = 0_W = Tv$ for all $v \in V$, so $T = ES$ by [[Chapter 4 - Functions and Cardinality|function equality]].
- **General Case ($S \neq 0_{\mathcal{L}(V, W)}$, hence $V \neq \{0_V\}$ and $W \neq \{0_W\}$):** Because $\operatorname{range} S$ is a [[Proof that the Range Is a Subspace|subspace]] of the finite-dimensional space $W$, [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|every subspace of a finite-dimensional vector space is finite-dimensional]], so $\operatorname{range} S$ is finite-dimensional. Because $S \neq 0_{\mathcal{L}(V, W)}$, $\operatorname{range} S \neq \{0_W\}$. Since [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|every finite-dimensional vector space has a basis]] and [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]], select a basis $w_1, \dots, w_m$ of $\operatorname{range} S$ with $m \ge 1$. For each $k \in \{1, \dots, m\}$, because $w_k \in \operatorname{range} S$, choose a vector $v_k \in V$ such that $Sv_k = w_k$. (Note that if $v_k, v_k' \in V$ both satisfy $Sv_k = w_k = Sv_k'$, then $S(v_k - v_k') = 0_W$, so $v_k - v_k' \in \operatorname{null} S \subseteq \operatorname{null} T$, forcing $Tv_k = Tv_k'$; hence $Tv_k$ depends only on $w_k$ and not on the choice of preimage $v_k$.)

Because $\operatorname{range} S$ is a subspace of $W$, $w_1, \dots, w_m$ is linearly independent in $W$. Since [[Proof that Every Linearly Independent List Extends to a Basis|every linearly independent list extends to a basis]] in $W$, the list $w_1, \dots, w_m$ can be extended to a basis $w_1, \dots, w_m, y_1, \dots, y_r$ of $W$ ($r \ge 0$, empty when $\operatorname{range} S = W$). By the [[Proof of the Linear Map Lemma|Linear Map Lemma]], define $E \in \mathcal{L}(W)$ uniquely by:
$$
\begin{gather}
Ew_k := Tv_k \quad (1 \le k \le m), \qquad Ey_j := 0_W \quad (1 \le j \le r \text{ when } r \ge 1) \tag{2}
\end{gather}
$$
Since [[Proof of Algebraic Properties of Products of Linear Maps|the product of linear maps is linear]], $ES \in \mathcal{L}(V, W)$. Let $v \in V$ be arbitrary. Because $Sv \in \operatorname{range} S = \operatorname{span}(w_1, \dots, w_m)$, there exist scalars $c_1, \dots, c_m \in \mathbb{F}$ such that $Sv = \sum_{k=1}^m c_k w_k$. Substituting $w_k = Sv_k$ and using [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linearity of]] $S$ yields:
$$
\begin{gather}
S\!\left(v - \sum_{k=1}^m c_k v_k\right) = Sv - \sum_{k=1}^m c_k (Sv_k) = Sv - \sum_{k=1}^m c_k w_k = 0_W \tag{3}
\end{gather}
$$
Step 3 places $v - \sum_{k=1}^m c_k v_k \in \operatorname{null} S \subseteq \operatorname{null} T$. Applying $T$ together with [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linearity of]] $T$ and $E$ and step 2 yields:
$$
\begin{gather}
0_W = T\!\left(v - \sum_{k=1}^m c_k v_k\right) = Tv - \sum_{k=1}^m c_k (Tv_k) = Tv - \sum_{k=1}^m c_k (Ew_k) = Tv - E\!\left(\sum_{k=1}^m c_k w_k\right) = Tv - E(Sv) \tag{4}
\end{gather}
$$
Step 4 forces $Tv = E(Sv) = (ES)v$ for every $v \in V$, establishing $T = ES$ by [[Chapter 4 - Functions and Cardinality|function equality]].

---
# Proposition 2
Assume that $V$ is finite-dimensional (without assuming $W$ is finite-dimensional). Then $\operatorname{range} S \subseteq \operatorname{range} T$ if and only if there exists $E \in \mathcal{L}(V)$ such that $S = TE$.

##### Converse Direction
Assume that there exists $E \in \mathcal{L}(V)$ such that $S = TE$. Let $w \in \operatorname{range} S$ be arbitrary, so $w = Sv$ for some $v \in V$. Because $Ev \in V$, the [[Chapter 2 - Null Spaces and Ranges|definition of the range]] gives:
$$
\begin{gather}
w = Sv = (TE)v = T(Ev) \in \operatorname{range} T \tag{5}
\end{gather}
$$
Step 5 establishes $\operatorname{range} S \subseteq \operatorname{range} T$.

##### Forward Direction
Assume conversely that $\operatorname{range} S \subseteq \operatorname{range} T$.

- **Boundary Case ($V = \{0_V\}$):** Set $E := 0_{\mathcal{L}(\{0_V\})} \in \mathcal{L}(V)$. At the sole element $0_V \in V$, [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] gives $(TE)(0_V) = T(0_V) = 0_W = S(0_V)$, whence $S = TE$ by [[Chapter 4 - Functions and Cardinality|function equality]].
- **General Case ($V \neq \{0_V\}$):** Because $V$ is finite-dimensional and nonzero, [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] and [[Proof that Span is the Smallest Containing Subspace|span being the smallest containing subspace]] yield a basis $v_1, \dots, v_n$ of $V$ with $n \ge 1$. For each $k \in \{1, \dots, n\}$, because $Sv_k \in \operatorname{range} S \subseteq \operatorname{range} T$, the [[Chapter 2 - Null Spaces and Ranges|definition of the range]] provides a vector $u_k \in V$ satisfying:
$$
\begin{gather}
Tu_k = Sv_k \qquad \text{for every } k \in \{1, \dots, n\} \tag{6}
\end{gather}
$$
Applying the [[Proof of the Linear Map Lemma|Linear Map Lemma]] to the basis $v_1, \dots, v_n$ of $V$ defines a unique linear operator $E \in \mathcal{L}(V)$ satisfying $Ev_k := u_k$ for every $k \in \{1, \dots, n\}$. Since [[Proof of Algebraic Properties of Products of Linear Maps|the product of linear maps is linear]], $TE \in \mathcal{L}(V, W)$, and by step 6, for every $k \in \{1, \dots, n\}$:
$$
\begin{gather}
(TE)v_k = T(Ev_k) = Tu_k = Sv_k \tag{7}
\end{gather}
$$
Because $S$ and $TE$ both belong to $\mathcal{L}(V, W)$ and agree on the basis $v_1, \dots, v_n$ of $V$ by step 7, the uniqueness clause of the [[Proof of the Linear Map Lemma|Linear Map Lemma]] forces $S = TE$.
$$\textbf{Q.E.D.}$$