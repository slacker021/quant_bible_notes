---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, let $U$ and $W$ be subspaces of $V$, and let $\Omega$ be a subspace of the [[Chapter 6 - Duality|dual space]] $V' = \mathcal{L}(V, \mathbb{F})$. By [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|the dimension of the dual space]], $V'$ is finite-dimensional with $\dim V' = \dim V$. Taking $V = \mathbb{F}^3$ as a [[Proof of Algebraic Properties of Fn|vector space]] over $\mathbb{F}$ with standard basis $e_1, e_2, e_3$, dual basis $\varphi_1, \varphi_2, \varphi_3$, $U = \operatorname{span}(e_1, e_2)$, $W = \operatorname{span}(e_2, e_3)$, and $\Omega = \operatorname{span}(\varphi_3)$—where $U^0 = \operatorname{span}(\varphi_3)$, $W^0 = \operatorname{span}(\varphi_1)$, $(U + W)^0 = \{0_{V'}\} = U^0 \cap W^0$, $(U \cap W)^0 = \operatorname{span}(\varphi_1, \varphi_3) = U^0 + W^0$, $\{v \in V : \varphi(v) = 0_{\mathbb{F}}\ \forall \varphi \in U^0\} = U$, and $\{v \in V : \varphi(v) = 0_{\mathbb{F}}\ \forall \varphi \in \Omega\}^0 = \Omega$—supplies an explicit non-degenerate witness satisfying the hypotheses of all three propositions simultaneously.

---
# Proposition 1

### Boundary Case ($V = \{0_V\}$)
If $V = \{0_V\}$, then $U = \{0_V\}$ and $V' = \{0_{V'}\}$ by [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|the dimension of the dual space]] and [[Proof of Uniqueness of Basis Classification|the uniqueness of basis classification]], forcing $\Omega = \{0_{V'}\}$ and $U^0 = \{0_{V'}\}$. Then $\{v \in V : \varphi(v) = 0_{\mathbb{F}}\ \forall \varphi \in U^0\} = \{0_V\} = U$ and $\{v \in V : \varphi(v) = 0_{\mathbb{F}}\ \forall \varphi \in \Omega\}^0 = \{0_V\}^0 = \{0_{V'}\} = \Omega$.

### Part 1: Recovery of $U \subseteq V$ from $U^0$
Define $S := \{v \in V : \varphi(v) = 0_{\mathbb{F}} \text{ for all } \varphi \in U^0\}$. By [[Proof of the Subspace Criterion|the subspace criterion]], $S$ is a subspace of $V$: $0_V \in S$ because [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linear maps preserve zero]] ($\varphi(0_V) = 0_{\mathbb{F}}$ for all $\varphi \in V'$), and for $v_1, v_2 \in S$, $\lambda \in \mathbb{F}$, and $\varphi \in U^0$, linearity of $\varphi$ gives $\varphi(v_1 + v_2) = \varphi(v_1) + \varphi(v_2) = 0_{\mathbb{F}}$ and $\varphi(\lambda v_1) = \lambda \varphi(v_1) = 0_{\mathbb{F}}$.

1. **Inclusion $U \subseteq S$:** If $u \in U$, then by [[Chapter 6 - Duality|the definition of the annihilator]], $\varphi(u) = 0_{\mathbb{F}}$ for every $\varphi \in U^0$, placing $u \in S$.
2. **Inclusion $S \subseteq U$:** Suppose toward a contradiction that there exists $v \in S \setminus U$. Because [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|every subspace of a finite-dimensional vector space is finite-dimensional]] and [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|every finite-dimensional vector space has a basis]], $U$ has a basis $u_1, \dots, u_m$ (empty if $U = \{0_V\}$). Because $v \notin U = \operatorname{span}(u_1, \dots, u_m)$, the list $u_1, \dots, u_m, v$ is linearly independent in $V$: if $a v + \sum_{k=1}^m c_k u_k = 0_V$ with $a \neq 0_{\mathbb{F}}$, then $v = \sum_{k=1}^m (-a^{-1} c_k) u_k \in U$, a contradiction; hence $a = 0_{\mathbb{F}}$, and linear independence of $u_1, \dots, u_m$ forces $c_1 = \cdots = c_m = 0_{\mathbb{F}}$. [[Proof that Every Linearly Independent List Extends to a Basis|Extending this linearly independent list to a basis]] yields a basis $u_1, \dots, u_m, v, w_{m+2}, \dots, w_n$ of $V$ (with $n := \dim V \ge m + 1$, and the trailing list $w_{m+2}, \dots, w_n$ empty if $n = m + 1$). By [[Proof of the Linear Map Lemma|the linear map lemma]], there exists $\varphi \in \mathcal{L}(V, \mathbb{F}) = V'$ satisfying:
$$
\begin{gather}
\varphi(u_k) = 0_{\mathbb{F}} \quad (1 \le k \le m), \qquad \varphi(v) = 1_{\mathbb{F}}, \qquad \varphi(w_j) = 0_{\mathbb{F}} \quad (m + 2 \le j \le n) \tag{1}
\end{gather}
$$
   For any $u = \sum_{k=1}^m b_k u_k \in U$, step 1 and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero and linear combinations]] give $\varphi(u) = \sum_{k=1}^m b_k \varphi(u_k) = 0_{\mathbb{F}}$ (with $\varphi(0_V) = 0_{\mathbb{F}}$ when $m = 0$), so $\varphi \in U^0$. Yet $\varphi(v) = 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$ by step 1, contradicting $v \in S$. Therefore $S \subseteq U$, establishing $S = U$.

### Part 2: Recovery of $\Omega \subseteq V'$
Define $K := \{v \in V : \varphi(v) = 0_{\mathbb{F}} \text{ for all } \varphi \in \Omega\}$. Because $K = \bigcap_{\varphi \in \Omega} \operatorname{null} \varphi$ with $\Omega$ non-empty (since $0_{V'} \in \Omega$, and $K = V$ when $\Omega = \{0_{V'}\}$), [[Proof that the Null Space Is a Subspace|each null space is a subspace]] and [[Proof of Arbitrary Intersections of Subspaces|arbitrary intersections of subspaces are subspaces]], so $K$ is a subspace of $V$.

First, if $\varphi \in \Omega$, then by definition of $K$, $\varphi(v) = 0_{\mathbb{F}}$ for every $v \in K$, placing $\varphi \in K^0$. Thus $\Omega \subseteq K^0$, so $\Omega$ is a subspace of [[Proof that the Annihilator Is a Subspace|the annihilator]] $K^0$.

In the boundary case $\Omega = \{0_{V'}\}$, $K = V$ and [[Proof of Boundary Characterizations of the Annihilator|the boundary characterization of the annihilator]] gives $K^0 = V^0 = \{0_{V'}\} = \Omega$. Suppose now $\Omega \neq \{0_{V'}\}$; then $\Omega$ is [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|finite-dimensional]] with $m := \dim \Omega \ge 1$ (by [[Proof of Uniqueness of Basis Classification|uniqueness of basis classification]] and [[Proof of Invariance of Basis Length|invariance of basis length]]), and let $\varphi_1, \dots, \varphi_m$ be a [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|basis]] of $\Omega$. Define $\Gamma : V \to \mathbb{F}^m$ by $\Gamma(v) := (\varphi_1(v), \dots, \varphi_m(v))$. Linearity of each $\varphi_j$ and [[Proof of Algebraic Properties of Fn|componentwise operations]] in $\mathbb{F}^m$ give $\Gamma \in \mathcal{L}(V, \mathbb{F}^m)$. Moreover, if $\Gamma(v) = 0_{\mathbb{F}^m}$, then $\varphi_1(v) = \cdots = \varphi_m(v) = 0_{\mathbb{F}}$, so every $\varphi = \sum_{j=1}^m c_j \varphi_j \in \Omega$ satisfies $\varphi(v) = \sum_{j=1}^m c_j \varphi_j(v) = 0_{\mathbb{F}}$, placing $v \in K$; conversely, $v \in K$ gives $\varphi_j(v) = 0_{\mathbb{F}}$ for all $j$, so $\operatorname{null} \Gamma = K$. Because $\operatorname{range} \Gamma$ is a [[Proof that the Range Is a Subspace|subspace]] of $\mathbb{F}^m$, [[Proof of Monotonicity of Subspace Dimension|monotonicity of subspace dimension]] gives $\dim \operatorname{range} \Gamma \le \dim \mathbb{F}^m = m = \dim \Omega$. Applying [[Proof of Dimension of the Annihilator|the dimension formula for the annihilator]] and [[Proof of the Fundamental Theorem of Linear Maps|the fundamental theorem of linear maps]] to $\Gamma$ yields:
$$
\begin{gather}
\dim K^0 = \dim V - \dim K = \dim V - \dim \operatorname{null} \Gamma = \dim \operatorname{range} \Gamma \le \dim \Omega \tag{2}
\end{gather}
$$
Meanwhile, because $\Omega$ is a subspace of the finite-dimensional space $K^0$ (a subspace of $V'$), [[Proof of Monotonicity of Subspace Dimension|monotonicity of subspace dimension]] gives $\dim \Omega \le \dim K^0$. Together with step 2, this forces $\dim \Omega = \dim K^0$, whence $\Omega = K^0$ because [[Proof that a Subspace of Full Dimension Equals the Ambient Space|a subspace of full dimension equals the ambient space]].

---
# Proposition 2

### Part (a): Inclusion Reversal ($W^0 \subseteq U^0 \iff U \subseteq W$)
1. **Reverse Direction ($U \subseteq W \implies W^0 \subseteq U^0$):** Assume $U \subseteq W$, and let $\varphi \in W^0$ be arbitrary. Then $\varphi(w) = 0_{\mathbb{F}}$ for every $w \in W$; in particular, $\varphi(u) = 0_{\mathbb{F}}$ for every $u \in U$, placing $\varphi \in U^0$. Hence $W^0 \subseteq U^0$. (Notice this direction holds without finite-dimensionality.)
2. **Forward Direction ($W^0 \subseteq U^0 \implies U \subseteq W$):** Assume $W^0 \subseteq U^0$, and let $u \in U$ be arbitrary. For every $\varphi \in W^0$, the hypothesis gives $\varphi \in U^0$, whence $\varphi(u) = 0_{\mathbb{F}}$. Therefore $u \in \{v \in V : \varphi(v) = 0_{\mathbb{F}} \text{ for all } \varphi \in W^0\} = W$ by Proposition 1 (Part 1) applied to $W$. Thus $U \subseteq W$.

### Part (b): Equality Criterion ($W^0 = U^0 \iff U = W$)
Applying Part (a) to both inclusions yields:
$$
\begin{gather}
W^0 = U^0 \iff (W^0 \subseteq U^0 \text{ and } U^0 \subseteq W^0) \iff (U \subseteq W \text{ and } W \subseteq U) \iff U = W \tag{3}
\end{gather}
$$

---
# Proposition 3

### Boundary Cases ($U = \{0_V\}$ or $U = V$)
If $U = \{0_V\}$, then [[Proof of Boundary Characterizations of the Annihilator|the boundary characterization of the annihilator]] gives $U^0 = V'$, while $U + W = W$ and $U \cap W = \{0_V\}$, so $(U + W)^0 = W^0 = V' \cap W^0 = U^0 \cap W^0$ and $(U \cap W)^0 = V' = V' + W^0 = U^0 + W^0$. If $U = V$, then $U^0 = \{0_{V'}\}$, $U + W = V$, and $U \cap W = W$, so $(U + W)^0 = V^0 = \{0_{V'}\} = \{0_{V'}\} \cap W^0 = U^0 \cap W^0$ and $(U \cap W)^0 = W^0 = \{0_{V'}\} + W^0 = U^0 + W^0$. By symmetry, the same reductions hold when $W = \{0_V\}$ or $W = V$.

### Part (a): Annihilator of the Sum ($(U + W)^0 = U^0 \cap W^0$)
Because [[Proof that Sum of Subspaces is the Smallest Containing Subspace|the sum of subspaces is the smallest containing subspace]], $U + W$ is a subspace of $V$ containing both $U$ and $W$. Applying Proposition 2(a) yields $(U + W)^0 \subseteq U^0$ and $(U + W)^0 \subseteq W^0$, so $(U + W)^0 \subseteq U^0 \cap W^0$.

Conversely, suppose $\varphi \in U^0 \cap W^0$. Let $v \in U + W$ be arbitrary, so $v = u + w$ for some $u \in U$ and $w \in W$. By additivity of $\varphi$ and $\varphi \in U^0$, $\varphi \in W^0$:
$$
\begin{gather}
\varphi(v) = \varphi(u + w) = \varphi(u) + \varphi(w) = 0_{\mathbb{F}} + 0_{\mathbb{F}} = 0_{\mathbb{F}} \tag{4}
\end{gather}
$$
Step 4 places $\varphi \in (U + W)^0$, proving $U^0 \cap W^0 \subseteq (U + W)^0$. Hence $(U + W)^0 = U^0 \cap W^0$.

### Part (b): Annihilator of the Intersection ($(U \cap W)^0 = U^0 + W^0$)
Because [[Proof of Arbitrary Intersections of Subspaces|arbitrary intersections of subspaces are subspaces]], $U \cap W$ is a subspace of $V$ with $U \cap W \subseteq U$ and $U \cap W \subseteq W$. Applying Proposition 2(a) gives $U^0 \subseteq (U \cap W)^0$ and $W^0 \subseteq (U \cap W)^0$. Since $(U \cap W)^0$ is a [[Proof that the Annihilator Is a Subspace|subspace]] of $V'$, [[Proof that Sum of Subspaces is the Smallest Containing Subspace|the sum of subspaces is the smallest containing subspace]], yielding $U^0 + W^0 \subseteq (U \cap W)^0$.

Because $U^0$ and $W^0$ are subspaces of the finite-dimensional space $V'$, applying [[Proof of the Dimension Formula for the Sum of Two Subspaces|the dimension formula for the sum of two subspaces]] to $U^0, W^0 \subseteq V'$ and to $U, W \subseteq V$, together with [[Proof of Dimension of the Annihilator|the dimension formula for the annihilator]] and Part (a), yields:
$$
\begin{align}
\dim(U^0 + W^0) &= \dim U^0 + \dim W^0 - \dim(U^0 \cap W^0) \tag{5} \\[2mm]
&= (\dim V - \dim U) + (\dim V - \dim W) - \dim(U + W)^0 \tag{6} \\[2mm]
&= 2\dim V - \dim U - \dim W - \big(\dim V - \dim(U + W)\big) \tag{7} \\[2mm]
&= \dim V - \big(\dim U + \dim W - \dim(U + W)\big) \tag{8} \\[2mm]
&= \dim V - \dim(U \cap W) = \dim(U \cap W)^0 \tag{9}
\end{align}
$$
Because $U^0 + W^0$ is a subspace of the finite-dimensional space $(U \cap W)^0$ with $\dim(U^0 + W^0) = \dim(U \cap W)^0$ by step 5–step 9, [[Proof that a Subspace of Full Dimension Equals the Ambient Space|a subspace of full dimension equals the ambient space]], forcing $(U \cap W)^0 = U^0 + W^0$.
$$\textbf{Q.E.D.}$$