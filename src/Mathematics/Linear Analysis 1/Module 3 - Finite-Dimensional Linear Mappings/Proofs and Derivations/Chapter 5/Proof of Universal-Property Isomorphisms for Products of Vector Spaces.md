---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $m \in \mathbb{N}$ be a positive integer, and let $V, W, V_1, \dots, V_m, W_1, \dots, W_m$ be arbitrary (not necessarily finite-dimensional) vector spaces over $\mathbb{F}$ with respective [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V, 0_W, 0_{V_1}, \dots, 0_{V_m}, 0_{W_1}, \dots, 0_{W_m}$. Each space of linear maps carries its [[Chapter 1 - Vector Space of Linear Maps|vector space structure]] over $\mathbb{F}$ under pointwise operations, and each product carries its [[Chapter 5 - Products and Quotients of Vector Spaces|componentwise]] [[Proof of Vector Space Structure of the Product of Vector Spaces|vector space structure]] over $\mathbb{F}$. Taking $m = 2$ and $V = W = V_1 = V_2 = W_1 = W_2 = \mathbb{F}$ over $\mathbb{F}$—where $\mathbb{F}^2$ carries its [[Proof of Algebraic Properties of Fn|coordinate vector space structure]], $\mathcal{L}(\mathbb{F}^2, \mathbb{F}) \cong \mathcal{L}(\mathbb{F}, \mathbb{F}) \times \mathcal{L}(\mathbb{F}, \mathbb{F})$, $\mathcal{L}(\mathbb{F}, \mathbb{F}^2) \cong \mathcal{L}(\mathbb{F}, \mathbb{F}) \times \mathcal{L}(\mathbb{F}, \mathbb{F})$, and $\mathbb{F}^2 \cong \mathcal{L}(\mathbb{F}^2, \mathbb{F})$—supplies an explicit non-degenerate witness satisfying the hypotheses of all three propositions simultaneously.

---
# Proposition 1

### Definition and Linearity of the Splitting Map $\Phi$
For each $k \in \{1, \dots, m\}$, let $\iota_k \in \mathcal{L}(V_k, V_1 \times \cdots \times V_m)$ denote the $k$-th canonical embedding $\iota_k(v) := (0_{V_1}, \dots, 0_{V_{k-1}}, v, 0_{V_{k+1}}, \dots, 0_{V_m})$, which is [[Proof of Dimension of a Product of Vector Spaces|linear]]. Define:
$$
\begin{gather}
\Phi : \mathcal{L}(V_1 \times \cdots \times V_m, W) \to \mathcal{L}(V_1, W) \times \cdots \times \mathcal{L}(V_m, W), \qquad \Phi(T) := (T \circ \iota_1, \dots, T \circ \iota_m) \tag{1}
\end{gather}
$$
Because [[Proof of Algebraic Properties of Products of Linear Maps|composition of linear maps is linear]], $T \circ \iota_k \in \mathcal{L}(V_k, W)$ for every $k \in \{1, \dots, m\}$, so $\Phi$ is well-defined. Let $S, T \in \mathcal{L}(V_1 \times \cdots \times V_m, W)$ and $\lambda \in \mathbb{F}$ be arbitrary. For every $k \in \{1, \dots, m\}$ and every $v_k \in V_k$, pointwise operations in $\mathcal{L}(V_1 \times \cdots \times V_m, W)$ and $\mathcal{L}(V_k, W)$ give:
$$
\begin{gather}
\big((S + T) \circ \iota_k\big)(v_k) = (S + T)(\iota_k(v_k)) = S(\iota_k(v_k)) + T(\iota_k(v_k)) = \big((S \circ \iota_k) + (T \circ \iota_k)\big)(v_k) \tag{2} \\[2mm]
\big((\lambda T) \circ \iota_k\big)(v_k) = (\lambda T)(\iota_k(v_k)) = \lambda\big(T(\iota_k(v_k))\big) = \big(\lambda(T \circ \iota_k)\big)(v_k) \tag{3}
\end{gather}
$$
By [[Chapter 4 - Functions and Cardinality|function equality]], step 2 and step 3 yield $(S + T) \circ \iota_k = S \circ \iota_k + T \circ \iota_k$ and $(\lambda T) \circ \iota_k = \lambda(T \circ \iota_k)$ for all $k$, whence componentwise operations in $\mathcal{L}(V_1, W) \times \cdots \times \mathcal{L}(V_m, W)$ give $\Phi(S + T) = \Phi(S) + \Phi(T)$ and $\Phi(\lambda T) = \lambda \Phi(T)$. Thus $\Phi \in \mathcal{L}(\mathcal{L}(V_1 \times \cdots \times V_m, W), \mathcal{L}(V_1, W) \times \cdots \times \mathcal{L}(V_m, W))$.

### Injectivity, Surjectivity, and Boundary Cases
In the boundary cases where $W = \{0_W\}$ or $V_k = \{0_{V_k}\}$ for all $k \in \{1, \dots, m\}$, every linear map in both spaces is the zero map (because $0_W$ is the sole element of $W$ when $W = \{0_W\}$, and by [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] when $V_k = \{0_{V_k}\}$ for all $k$), so both spaces are zero spaces and $\Phi$ maps the unique zero map to the tuple of zero maps. In general (including $m = 1$ or when some $V_k$ are zero spaces):

1. **Injectivity:** Suppose $T \in \operatorname{null} \Phi$, so $\Phi(T) = (0_{\mathcal{L}(V_1, W)}, \dots, 0_{\mathcal{L}(V_m, W)})$. Then $T(\iota_k(v_k)) = 0_W$ for every $k \in \{1, \dots, m\}$ and every $v_k \in V_k$. For an arbitrary $(v_1, \dots, v_m) \in V_1 \times \cdots \times V_m$, writing $(v_1, \dots, v_m) = \sum_{k=1}^m \iota_k(v_k)$ and applying [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|additivity of linear maps]] yields:
$$
\begin{gather}
T(v_1, \dots, v_m) = T\!\left(\sum_{k=1}^m \iota_k(v_k)\right) = \sum_{k=1}^m T(\iota_k(v_k)) = \sum_{k=1}^m 0_W = 0_W \tag{4}
\end{gather}
$$
   Step 4 gives $T = 0_{\mathcal{L}(V_1 \times \cdots \times V_m, W)}$, so $\operatorname{null} \Phi = \{0_{\mathcal{L}(V_1 \times \cdots \times V_m, W)}\}$. By the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]], $\Phi$ is injective.
2. **Surjectivity:** Let $(T_1, \dots, T_m) \in \mathcal{L}(V_1, W) \times \cdots \times \mathcal{L}(V_m, W)$ be arbitrary. Define $T : V_1 \times \cdots \times V_m \to W$ by:
$$
\begin{gather}
T(v_1, \dots, v_m) := \sum_{k=1}^m T_k(v_k) \tag{5}
\end{gather}
$$
   For any $u = (u_1, \dots, u_m), v = (v_1, \dots, v_m) \in V_1 \times \cdots \times V_m$ and $\lambda \in \mathbb{F}$, linearity of each $T_k$ together with commutativity, associativity, and vector distributivity in $W$ gives:
$$
\begin{gather}
T(u + v) = \sum_{k=1}^m T_k(u_k + v_k) = \sum_{k=1}^m T_k(u_k) + \sum_{k=1}^m T_k(v_k) = Tu + Tv \tag{6} \\[2mm]
T(\lambda v) = \sum_{k=1}^m T_k(\lambda v_k) = \lambda \sum_{k=1}^m T_k(v_k) = \lambda (Tv) \tag{7}
\end{gather}
$$
   Step 6 and step 7 place $T \in \mathcal{L}(V_1 \times \cdots \times V_m, W)$. For each $r \in \{1, \dots, m\}$ and $w \in V_r$, [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero]] gives $T_k(0_{V_k}) = 0_W$ for every $k \neq r$, so $(T \circ \iota_r)(w) = T_r(w) + \sum_{k \neq r} 0_W = T_r(w)$. By [[Chapter 4 - Functions and Cardinality|function equality]], $T \circ \iota_r = T_r$ for every $r \in \{1, \dots, m\}$, whence $\Phi(T) = (T_1, \dots, T_m)$. Thus $\Phi$ is [[Chapter 2 - Null Spaces and Ranges|surjective]].

Because $\Phi$ is linear, injective, and surjective, the [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|equivalence of invertibility and bijectivity for linear maps]] (which holds without finite-dimensionality assumptions) certifies that $\Phi$ is invertible and hence an [[Chapter 4 - Invertibility and Isomorphisms|isomorphism]].

---
# Proposition 2

### Definition and Linearity of the Projection Map $\Psi$
For each $k \in \{1, \dots, m\}$, let $\pi_k \in \mathcal{L}(W_1 \times \cdots \times W_m, W_k)$ denote the $k$-th coordinate projection $\pi_k(w_1, \dots, w_m) := w_k$, which is [[Proof of Dimension of a Product of Vector Spaces|linear]]. Define:
$$
\begin{gather}
\Psi : \mathcal{L}(V, W_1 \times \cdots \times W_m) \to \mathcal{L}(V, W_1) \times \cdots \times \mathcal{L}(V, W_m), \qquad \Psi(T) := (\pi_1 \circ T, \dots, \pi_m \circ T) \tag{8}
\end{gather}
$$
Because composition of linear maps is linear, $\pi_k \circ T \in \mathcal{L}(V, W_k)$ for every $k \in \{1, \dots, m\}$, so $\Psi$ is well-defined. Let $S, T \in \mathcal{L}(V, W_1 \times \cdots \times W_m)$ and $\lambda \in \mathbb{F}$ be arbitrary. For every $k \in \{1, \dots, m\}$ and every $v \in V$, linearity of $\pi_k$ and pointwise operations give:
$$
\begin{gather}
\big(\pi_k \circ (S + T)\big)(v) = \pi_k(Sv + Tv) = \pi_k(Sv) + \pi_k(Tv) = \big((\pi_k \circ S) + (\pi_k \circ T)\big)(v) \tag{9} \\[2mm]
\big(\pi_k \circ (\lambda T)\big)(v) = \pi_k(\lambda Tv) = \lambda \pi_k(Tv) = \big(\lambda(\pi_k \circ T)\big)(v) \tag{10}
\end{gather}
$$
By [[Chapter 4 - Functions and Cardinality|function equality]], step 9 and step 10 yield $\Psi(S + T) = \Psi(S) + \Psi(T)$ and $\Psi(\lambda T) = \lambda \Psi(T)$, proving $\Psi \in \mathcal{L}(\mathcal{L}(V, W_1 \times \cdots \times W_m), \mathcal{L}(V, W_1) \times \cdots \times \mathcal{L}(V, W_m))$.

### Injectivity, Surjectivity, and Boundary Cases
In the boundary cases $V = \{0_V\}$ or $W_k = \{0_{W_k}\}$ for all $k \in \{1, \dots, m\}$, both spaces reduce to zero spaces and $\Psi$ maps the unique zero map to the tuple of zero maps. In general:

1. **Injectivity:** Suppose $T \in \operatorname{null} \Psi$, so $\pi_k \circ T = 0_{\mathcal{L}(V, W_k)}$ for every $k \in \{1, \dots, m\}$. For any $v \in V$, writing $Tv = (w_1, \dots, w_m) \in W_1 \times \cdots \times W_m$ gives $w_k = \pi_k(Tv) = (\pi_k \circ T)(v) = 0_{W_k}$ for every $k \in \{1, \dots, m\}$, forcing $Tv = (0_{W_1}, \dots, 0_{W_m}) = 0_{W_1 \times \cdots \times W_m}$. Hence $T = 0_{\mathcal{L}(V, W_1 \times \cdots \times W_m)}$, so $\operatorname{null} \Psi = \{0_{\mathcal{L}(V, W_1 \times \cdots \times W_m)}\}$. By the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]], $\Psi$ is injective.
2. **Surjectivity:** Let $(T_1, \dots, T_m) \in \mathcal{L}(V, W_1) \times \cdots \times \mathcal{L}(V, W_m)$ be arbitrary, and define $T : V \to W_1 \times \cdots \times W_m$ by:
$$
\begin{gather}
T(v) := (T_1 v, \dots, T_m v) \tag{11}
\end{gather}
$$
   For all $u, v \in V$ and $\lambda \in \mathbb{F}$, linearity of each $T_k$ and componentwise operations in $W_1 \times \cdots \times W_m$ give:
$$
\begin{gather}
T(u + v) = (T_1 u + T_1 v, \dots, T_m u + T_m v) = Tu + Tv, \qquad T(\lambda v) = (\lambda T_1 v, \dots, \lambda T_m v) = \lambda(Tv) \tag{12}
\end{gather}
$$
   Step 12 places $T \in \mathcal{L}(V, W_1 \times \cdots \times W_m)$. By step 11, $(\pi_k \circ T)(v) = T_k v$ for every $v \in V$ and $k \in \{1, \dots, m\}$, so [[Chapter 4 - Functions and Cardinality|function equality]] gives $\pi_k \circ T = T_k$ for all $k$, whence $\Psi(T) = (T_1, \dots, T_m)$. Thus $\Psi$ is surjective.

Because $\Psi$ is linear, injective, and surjective, the [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|equivalence of invertibility and bijectivity for linear maps]] (without any finite-dimensionality assumption) establishes that $\Psi$ is an [[Chapter 4 - Invertibility and Isomorphisms|isomorphism]].

---
# Proposition 3

### Definition and Linearity of the Evaluation Map $\Theta$
Let $e_1, \dots, e_m$ denote the [[Chapter 2 - Bases|standard basis]] of $\mathbb{F}^m$, where $e_k$ has $1_{\mathbb{F}}$ in the $k$-th entry and $0_{\mathbb{F}}$ in all remaining entries, and let $V^m := V \times \cdots \times V$ ($m$ factors). Define:
$$
\begin{gather}
\Theta : \mathcal{L}(\mathbb{F}^m, V) \to V^m, \qquad \Theta(T) := (T e_1, \dots, T e_m) \tag{13}
\end{gather}
$$
For any $S, T \in \mathcal{L}(\mathbb{F}^m, V)$ and $\lambda \in \mathbb{F}$, pointwise operations in $\mathcal{L}(\mathbb{F}^m, V)$ and componentwise operations in $V^m$ yield:
$$
\begin{align}
\Theta(S + T) &= \big((S + T)e_1, \dots, (S + T)e_m\big) = (Se_1 + Te_1, \dots, Se_m + Te_m) = \Theta(S) + \Theta(T) \tag{14} \\[2mm]
\Theta(\lambda T) &= \big((\lambda T)e_1, \dots, (\lambda T)e_m\big) = (\lambda(Te_1), \dots, \lambda(Te_m)) = \lambda \Theta(T) \tag{15}
\end{align}
$$
Step 14 and step 15 verify [[Chapter 1 - Vector Space of Linear Maps|linearity]], $\Theta \in \mathcal{L}(\mathcal{L}(\mathbb{F}^m, V), V^m)$.

### Injectivity, Surjectivity, and Boundary Cases
In the boundary case $V = \{0_V\}$, both $V^m$ and $\mathcal{L}(\mathbb{F}^m, V)$ are zero spaces and $\Theta$ sends the unique zero map to $(0_V, \dots, 0_V)$. In the boundary case $m = 1$, $e_1 = (1_{\mathbb{F}})$ and $\Theta(T) = (T(1_{\mathbb{F}}))$. In general:

1. **Injectivity:** Suppose $T \in \operatorname{null} \Theta$, so $\Theta(T) = (0_V, \dots, 0_V)$, meaning $T e_k = 0_V$ for every $k \in \{1, \dots, m\}$. For any $x = (x_1, \dots, x_m) \in \mathbb{F}^m$, writing $x = \sum_{k=1}^m x_k e_k$ and applying [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of linear combinations]] yields:
$$
\begin{gather}
T x = T\!\left(\sum_{k=1}^m x_k e_k\right) = \sum_{k=1}^m x_k (T e_k) = \sum_{k=1}^m x_k 0_V = 0_V \tag{16}
\end{gather}
$$
   Step 16 (using [[Proof of Elementary Arithmetic Properties of Vector Spaces|scalar multiplication by zero]]) forces $T = 0_{\mathcal{L}(\mathbb{F}^m, V)}$, so $\operatorname{null} \Theta = \{0_{\mathcal{L}(\mathbb{F}^m, V)}\}$. By the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]], $\Theta$ is injective.
2. **Surjectivity:** Let $(v_1, \dots, v_m) \in V^m$ be arbitrary. Because $e_1, \dots, e_m$ is a basis of $\mathbb{F}^m$ of length $m \ge 1$, the [[Proof of the Linear Map Lemma|Linear Map Lemma]] guarantees the existence of a linear map $T \in \mathcal{L}(\mathbb{F}^m, V)$ satisfying $T e_k = v_k$ for every $k \in \{1, \dots, m\}$. By step 13, $\Theta(T) = (T e_1, \dots, T e_m) = (v_1, \dots, v_m)$, proving that $\Theta$ is [[Chapter 2 - Null Spaces and Ranges|surjective]].

Because $\Theta$ is linear, injective, and surjective, the [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|equivalence of invertibility and bijectivity for linear maps]] (which requires no finite-dimensionality hypothesis on $V$) guarantees that $\Theta$ is invertible (with inverse $\Theta^{-1} \in \mathcal{L}(V^m, \mathcal{L}(\mathbb{F}^m, V))$ likewise invertible), establishing the [[Chapter 4 - Invertibility and Isomorphisms|isomorphism]] $V^m \cong \mathcal{L}(\mathbb{F}^m, V)$.
$$\textbf{Q.E.D.}$$
