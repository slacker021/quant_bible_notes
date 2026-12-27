---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be an arbitrary (not necessarily finite-dimensional) vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, let $U$ be a subspace of $V$, where $V/U$ carries its [[Proof of Vector Space Structure of the Quotient Space|vector space structure]] with additive identity $0_{V/U} = 0_V + U$, and let $\pi : V \to V/U$ denote the [[Chapter 5 - Products and Quotients of Vector Spaces|quotient map]] $\pi(v) := v + U$, which lies in $\mathcal{L}(V, V/U)$ because the [[Chapter 5 - Products and Quotients of Vector Spaces|quotient-space operations]] give $\pi(v + w) = (v + w) + U = (v + U) + (w + U) = \pi(v) + \pi(w)$ and $\pi(\lambda v) = (\lambda v) + U = \lambda(v + U) = \lambda \pi(v)$ for all $v, w \in V$ and $\lambda \in \mathbb{F}$. Taking $V = \mathbb{F}^3$ as a [[Proof of Algebraic Properties of Fn|vector space over]] $\mathbb{F}$ with $U = \{(x_1, 0_{\mathbb{F}}, 0_{\mathbb{F}}) : x_1 \in \mathbb{F}\}$ and $W = \{(0_{\mathbb{F}}, x_2, x_3) : x_2, x_3 \in \mathbb{F}\}$—where $V = U \oplus W$, $\dim W = 2 = \dim(V/U)$, and $V \cong U \times (V/U)$—supplies an explicit non-degenerate witness satisfying the hypotheses of all three propositions simultaneously.

---
# Proposition 1

Assume that $V/U$ is finite-dimensional, and let $m := \dim(V/U) \ge 0$, which is well-defined since $V/U$ [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|possesses a basis]] of [[Proof of Invariance of Basis Length|invariant length]].

### Part (a): Dimension Lower Bound for Spanning Complements
Suppose that $W$ is a finite-dimensional subspace of $V$ satisfying $V = U + W$. In the boundary case $W = \{0_V\}$, $V = U + \{0_V\} = U$, so $V/U = \{0_V + U\} = \{0_{V/U}\}$ has basis the empty list $()$ of length $0$, giving $\dim W = 0 = \dim(V/U)$.

In general, consider the restriction $\pi|_W : W \to V/U$ defined by $\pi|_W(w) := \pi(w) = w + U$ for every $w \in W$. Because addition and scalar multiplication on the subspace $W$ are the restrictions of those on $V$ by the [[Proof of the Subspace Criterion|subspace criterion]] and $\pi \in \mathcal{L}(V, V/U)$, for all $w_1, w_2 \in W$ and $\lambda \in \mathbb{F}$:
$$
\begin{gather}
\pi|_W(w_1 + w_2) = \pi(w_1 + w_2) = \pi(w_1) + \pi(w_2) = \pi|_W(w_1) + \pi|_W(w_2), \qquad \pi|_W(\lambda w_1) = \lambda \pi|_W(w_1) \tag{1}
\end{gather}
$$
Step 1 confirms that [[Chapter 1 - Vector Space of Linear Maps|the restriction is linear]], so $\pi|_W \in \mathcal{L}(W, V/U)$. To verify surjectivity of $\pi|_W$, let $v + U \in V/U$ be arbitrary (with $v \in V$). Because $V = U + W$, there exist $u \in U$ and $w \in W$ such that $v = u + w$. Since $v - w = u \in U$, the [[Proof of Equality and Disjointness Criterion for Translates|equality criterion for translates]] yields $\pi|_W(w) = w + U = v + U$. Thus the [[Chapter 2 - Null Spaces and Ranges|range]] satisfies $\operatorname{range}(\pi|_W) = V/U$. Because $W$ is finite-dimensional, the [[Proof of the Fundamental Theorem of Linear Maps|Fundamental Theorem of Linear Maps]] applies to $\pi|_W$ and gives:
$$
\begin{gather}
\dim W = \dim \operatorname{null}(\pi|_W) + \dim \operatorname{range}(\pi|_W) = \dim \operatorname{null}(\pi|_W) + \dim(V/U) \tag{2}
\end{gather}
$$
Because $\dim \operatorname{null}(\pi|_W) \ge 0$, step 2 forces $\dim W \ge \dim(V/U)$.

### Part (b): Existence of a Finite-Dimensional Complement $W$ with $\dim W = \dim(V/U)$
1. **Boundary Case ($m = \dim(V/U) = 0$):** Here a basis of $V/U$ is the empty list $()$, whose span is $\{0_{V/U}\} = \{0_V + U\}$. Thus every $v \in V$ satisfies $v + U = 0_V + U$, which by the [[Proof of Equality and Disjointness Criterion for Translates|equality criterion for translates]] forces $v \in U$, whence $U = V$. Taking $W := \{0_V\}$ yields a finite-dimensional subspace with $\dim W = 0 = \dim(V/U)$, $V = U + \{0_V\}$, and $U \cap \{0_V\} = \{0_V\}$; by the [[Proof of Intersection Criterion for Direct Sums of Two Subspaces|intersection criterion for direct sums]], $V = U \oplus W$.
2. **General Case ($m = \dim(V/U) \ge 1$):** $V/U$ [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|possesses a basis]] of [[Proof of Invariance of Basis Length|invariant length]] $m$. Because every element of $V/U$ is a [[Chapter 5 - Products and Quotients of Vector Spaces|translate]] of $U$, there exist vectors $v_1, \dots, v_m \in V$ such that $v_1 + U, \dots, v_m + U$ is a basis of $V/U$. Define:
$$
\begin{gather}
W := \operatorname{span}(v_1, \dots, v_m) = \{c_1 v_1 + \cdots + c_m v_m : c_1, \dots, c_m \in \mathbb{F}\} \subseteq V \tag{3}
\end{gather}
$$
   Verify that $W$ is a subspace of $V$ via the [[Proof of the Subspace Criterion|subspace criterion]]: by [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]], $0_V = 0_{\mathbb{F}} v_1 + \cdots + 0_{\mathbb{F}} v_m \in W$; and by commutativity, associativity, and distributivity in $V$, sums and scalar multiples of linear combinations of $v_1, \dots, v_m$ remain linear combinations of $v_1, \dots, v_m$. Because $W$ is spanned by the finite list $v_1, \dots, v_m$, $W$ is finite-dimensional.

   Verify $V = U \oplus W$ via the [[Proof of Intersection Criterion for Direct Sums of Two Subspaces|intersection criterion for direct sums]]:
   - **Spanning Sum ($V = U + W$):** Because $U$ and $W$ are subspaces of $V$, $U + W \subseteq V$. Conversely, let $v \in V$ be arbitrary. Because $v_1 + U, \dots, v_m + U$ spans $V/U$, there exist scalars $c_1, \dots, c_m \in \mathbb{F}$ such that:
$$
\begin{gather}
v + U = \sum_{k=1}^m c_k (v_k + U) = \left(\sum_{k=1}^m c_k v_k\right) + U \tag{4}
\end{gather}
$$
     Set $w := \sum_{k=1}^m c_k v_k \in W$. By the [[Proof of Equality and Disjointness Criterion for Translates|equality criterion for translates]], step 4 gives $u := v - w \in U$, whence $v = u + w \in U + W$. Thus $V = U + W$.
   - **Zero Intersection ($U \cap W = \{0_V\}$) and Dimension of $W$:** Let $w \in U \cap W$ be arbitrary. By step 3, $w = \sum_{k=1}^m c_k v_k$ for some $c_1, \dots, c_m \in \mathbb{F}$. Because $w \in U$, the [[Proof of Equality and Disjointness Criterion for Translates|equality criterion for translates]] and linearity of $\pi$ yield:
$$
\begin{gather}
\sum_{k=1}^m c_k (v_k + U) = \left(\sum_{k=1}^m c_k v_k\right) + U = w + U = 0_V + U = 0_{V/U} \tag{5}
\end{gather}
$$
     Because $v_1 + U, \dots, v_m + U$ is linearly independent in $V/U$, step 5 forces $c_1 = \cdots = c_m = 0_{\mathbb{F}}$, so [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]] yield $w = 0_V$. Hence $U \cap W = \{0_V\}$ (as $0_V \in U \cap W$ by the [[Proof of the Subspace Criterion|subspace criterion]]). Furthermore, any linear relation $\sum_{k=1}^m c_k v_k = 0_V$ places $\sum_{k=1}^m c_k v_k \in U \cap W$ (since $0_V \in U$) and therefore forces $c_1 = \cdots = c_m = 0_{\mathbb{F}}$ by the identical deduction in step 5. Thus $v_1, \dots, v_m$ is linearly independent in $W$ and spans $W$, making it a basis of $W$. By [[Proof of Invariance of Basis Length|invariance of basis length]], $\dim W = m = \dim(V/U)$.

   Applying the [[Proof of Intersection Criterion for Direct Sums of Two Subspaces|intersection criterion for direct sums]] establishes $V = U \oplus W$.

### Part (c): Product Isomorphism $V \cong U \times (V/U)$
By Part (b), there exists a subspace $W$ of $V$ such that $V = U \oplus W$ (for both $m = 0$ and $m \ge 1$). Consider the restriction $\pi|_W \in \mathcal{L}(W, V/U)$ from step 1. For any $w \in W$:
$$
\begin{gather}
w \in \operatorname{null}(\pi|_W) \iff w + U = 0_V + U \iff w \in U \iff w \in U \cap W \tag{6}
\end{gather}
$$
where the second equivalence holds by the [[Proof of Equality and Disjointness Criterion for Translates|equality criterion for translates]]. Because $V = U \oplus W$, the [[Proof of Intersection Criterion for Direct Sums of Two Subspaces|intersection criterion for direct sums]] gives $U \cap W = \{0_V\}$, so step 6 yields $\operatorname{null}(\pi|_W) = \{0_V\}$, proving that $\pi|_W$ is [[Proof of Null-Space Criterion for Injectivity|injective]]. Because $V = U + W$, the argument following step 1 shows that $\pi|_W$ is surjective onto $V/U$. Since [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|bijectivity is equivalent to invertibility]] (without finite-dimensionality assumptions on $V$ or $W$), $\pi|_W$ is invertible, with unique inverse $\psi := (\pi|_W)^{-1} \in \mathcal{L}(V/U, W)$.

Now equip $U \times (V/U)$ with its [[Chapter 5 - Products and Quotients of Vector Spaces|product]] [[Proof of Vector Space Structure of the Product of Vector Spaces|vector space structure]] and define $\Phi : U \times (V/U) \to V$ by:
$$
\begin{gather}
\Phi(u, x) := u + \psi(x) \qquad \text{for all } u \in U \text{ and } x \in V/U \tag{7}
\end{gather}
$$
Because $\psi \in \mathcal{L}(V/U, W)$ and $W$ is a subspace of $V$, $\psi$ is also linear into $V$, so for all $(u_1, x_1), (u_2, x_2) \in U \times (V/U)$ and $\lambda \in \mathbb{F}$:
$$
\begin{align}
\Phi\big((u_1, x_1) + (u_2, x_2)\big) &= (u_1 + u_2) + \psi(x_1 + x_2) = (u_1 + \psi(x_1)) + (u_2 + \psi(x_2)) = \Phi(u_1, x_1) + \Phi(u_2, x_2) \tag{8} \\[2mm]
\Phi\big(\lambda(u_1, x_1)\big) &= \lambda u_1 + \psi(\lambda x_1) = \lambda(u_1 + \psi(x_1)) = \lambda \Phi(u_1, x_1) \tag{9}
\end{align}
$$
Step 8 and step 9 confirm $\Phi \in \mathcal{L}(U \times (V/U), V)$.
1. **Injectivity of $\Phi$:** Suppose $(u, x) \in \operatorname{null} \Phi$, so $u + \psi(x) = 0_V$ with $u \in U$ and $\psi(x) \in W$. Because $V = U \oplus W$, the [[Proof of Zero-Representation Criterion for Direct Sums|zero-representation criterion for direct sums]] forces $u = 0_V$ and $\psi(x) = 0_V$. Applying $\pi|_W$ to $\psi(x) = 0_V$ gives $x = (\pi|_W \circ \psi)(x) = \pi|_W(0_V) = 0_{V/U}$ (since [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linear maps preserve zero]]). Thus $\operatorname{null} \Phi = \{(0_V, 0_{V/U})\}$, so $\Phi$ is [[Proof of Null-Space Criterion for Injectivity|injective]].
2. **Surjectivity of $\Phi$:** Let $v \in V$ be arbitrary. Because $V = U + W$, there exist $u \in U$ and $w \in W$ such that $v = u + w$. Setting $x := \pi|_W(w) \in V/U$ gives $\psi(x) = (\psi \circ \pi|_W)(w) = w$, whence $\Phi(u, x) = u + w = v$ by step 7. Thus $\Phi$ is surjective.

Since [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|bijectivity is equivalent to invertibility]] (requiring no finite-dimensionality assumption on $V$ or $U$), $\Phi$ is an [[Chapter 4 - Invertibility and Isomorphisms|isomorphism]] from $U \times (V/U)$ onto $V$, and its inverse $\Phi^{-1} \in \mathcal{L}(V, U \times (V/U))$ is an isomorphism from $V$ onto $U \times (V/U)$, establishing $V \cong U \times (V/U)$.

---
# Proposition 2

Suppose that $U$ and $W$ are subspaces of the arbitrary vector space $V$ satisfying $V = U \oplus W$, and suppose that $w_1, \dots, w_m$ ($m \ge 0$) is a basis of $W$.

### Boundary Case ($m = 0$)
When $m = 0$, the basis of $W$ is the empty list $()$, whose span is $\{0_V\}$, so $W = \{0_V\}$. Consequently, $V = U \oplus \{0_V\} = U$, whence $V/U = \{0_V + U\} = \{0_{V/U}\}$. The unique basis of the zero space $V/U$ is the empty list $()$, which coincides with $w_1 + U, \dots, w_m + U$ for $m = 0$.

### General Case ($m \ge 1$)
Assume henceforth that $m \ge 1$. Consider the restriction $\pi|_W \in \mathcal{L}(W, V/U)$ from step 1. Because $V = U \oplus W$, the [[Proof of Intersection Criterion for Direct Sums of Two Subspaces|intersection criterion for direct sums]] gives $V = U + W$ and $U \cap W = \{0_V\}$. As established in step 6 and the paragraph preceding step 7, $\operatorname{null}(\pi|_W) = U \cap W = \{0_V\}$ and $\operatorname{range}(\pi|_W) = V/U$. Verify directly that $w_1 + U, \dots, w_m + U$ is a basis of $V/U$:
1. **Spanning Property:** Let $v + U \in V/U$ be arbitrary. Because $\pi|_W$ is surjective, there exists $w \in W$ such that $\pi|_W(w) = w + U = v + U$. Because $w_1, \dots, w_m$ spans $W$, there exist scalars $c_1, \dots, c_m \in \mathbb{F}$ such that $w = \sum_{k=1}^m c_k w_k$. Since [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linear maps preserve linear combinations]], applying $\pi|_W$ yields:
$$
\begin{gather}
v + U = \pi|_W(w) = \pi|_W\!\left(\sum_{k=1}^m c_k w_k\right) = \sum_{k=1}^m c_k \pi|_W(w_k) = \sum_{k=1}^m c_k (w_k + U) \tag{10}
\end{gather}
$$
   Step 10 shows that $w_1 + U, \dots, w_m + U$ spans $V/U$.
2. **Linear Independence:** Suppose scalars $c_1, \dots, c_m \in \mathbb{F}$ satisfy:
$$
\begin{gather}
\sum_{k=1}^m c_k (w_k + U) = 0_V + U = 0_{V/U} \tag{11}
\end{gather}
$$
   Since [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linear maps preserve linear combinations]], step 11 becomes $\pi|_W(\sum_{k=1}^m c_k w_k) = 0_{V/U}$, placing $\sum_{k=1}^m c_k w_k \in \operatorname{null}(\pi|_W) = \{0_V\}$. Thus $\sum_{k=1}^m c_k w_k = 0_V$. Because $w_1, \dots, w_m$ is a basis of $W$ and is therefore linearly independent in $W$, this forces $c_1 = \cdots = c_m = 0_{\mathbb{F}}$.

Step 10 and step 11 establish that $w_1 + U, \dots, w_m + U$ is a basis of $V/U$.

---
# Proposition 3

Suppose that $U$ is a subspace of $V$, that $v_1 + U, \dots, v_m + U$ ($m \ge 0$) is a basis of $V/U$, and that $u_1, \dots, u_n$ ($n \ge 0$) is a basis of $U$.

### Boundary Cases ($m = 0$ or $n = 0$)
1. **Both Empty ($m = 0$ and $n = 0$):** Here $V/U = \{0_V + U\}$ forces $V = U$ via the [[Proof of Equality and Disjointness Criterion for Translates|equality criterion for translates]], and $U = \{0_V\}$, so $V = \{0_V\}$ has the empty list $()$ as a basis.
2. **Quotient Basis Empty ($m = 0$ and $n \ge 1$):** Here $V/U = \{0_V + U\}$ forces $V = U$, so the list $u_1, \dots, u_n$ is already a basis of $V$.
3. **Subspace Basis Empty ($m \ge 1$ and $n = 0$):** Here $U = \{0_V\}$, so for any $v \in V$, $\pi(v) = 0_{V/U} \iff v + U = 0_V + U \iff v \in U = \{0_V\}$ by the [[Proof of Equality and Disjointness Criterion for Translates|equality criterion for translates]], giving $\operatorname{null} \pi = \{0_V\}$. The general argument below with empty $u$-sum shows that $v_1, \dots, v_m$ spans $V$ and is linearly independent in $V$, hence is a basis of $V$.

### General Verification ($m, n \ge 0$)
Write $\sum_{j=1}^m a_j v_j$ as $0_V$ when $m = 0$ and $\sum_{k=1}^n b_k u_k$ as $0_V$ when $n = 0$.
1. **Spanning Property:** Let $v \in V$ be arbitrary. Because $v + U \in V/U$ and $v_1 + U, \dots, v_m + U$ spans $V/U$, there exist scalars $a_1, \dots, a_m \in \mathbb{F}$ such that:
$$
\begin{gather}
v + U = \sum_{j=1}^m a_j (v_j + U) = \left(\sum_{j=1}^m a_j v_j\right) + U \tag{12}
\end{gather}
$$
   By the [[Proof of Equality and Disjointness Criterion for Translates|equality criterion for translates]], step 12 implies $u := v - \sum_{j=1}^m a_j v_j \in U$. Because $u_1, \dots, u_n$ spans $U$, there exist scalars $b_1, \dots, b_n \in \mathbb{F}$ such that $u = \sum_{k=1}^n b_k u_k$, whence:
$$
\begin{gather}
v = \sum_{j=1}^m a_j v_j + \sum_{k=1}^n b_k u_k \tag{13}
\end{gather}
$$
   Step 13 proves that $v_1, \dots, v_m, u_1, \dots, u_n$ spans $V$.
2. **Linear Independence:** Suppose scalars $a_1, \dots, a_m, b_1, \dots, b_n \in \mathbb{F}$ satisfy:
$$
\begin{gather}
\sum_{j=1}^m a_j v_j + \sum_{k=1}^n b_k u_k = 0_V \tag{14}
\end{gather}
$$
   Apply the quotient map $\pi \in \mathcal{L}(V, V/U)$ to step 14 using [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero and linear combinations]]. Because $u_k \in U$ implies $\pi(u_k) = u_k + U = 0_V + U = 0_{V/U}$ by the [[Proof of Equality and Disjointness Criterion for Translates|equality criterion for translates]] and $b_k 0_{V/U} = 0_{V/U}$ by [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]], this yields:
$$
\begin{gather}
\sum_{j=1}^m a_j (v_j + U) = \pi\!\left(\sum_{j=1}^m a_j v_j + \sum_{k=1}^n b_k u_k\right) = \pi(0_V) = 0_{V/U} \tag{15}
\end{gather}
$$
   Because $v_1 + U, \dots, v_m + U$ is linearly independent in $V/U$, step 15 forces $a_j = 0_{\mathbb{F}}$ for all $j \in \{1, \dots, m\}$. Substituting $a_j = 0_{\mathbb{F}}$ back into step 14 (and using [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]]) leaves $\sum_{k=1}^n b_k u_k = 0_V$. Because $u_1, \dots, u_n$ is linearly independent in $U$, this forces $b_k = 0_{\mathbb{F}}$ for all $k \in \{1, \dots, n\}$. Thus $v_1, \dots, v_m, u_1, \dots, u_n$ is linearly independent in $V$.

By step 13 and the linear independence established from step 14 and step 15, $v_1, \dots, v_m, u_1, \dots, u_n$ is a basis of $V$.
$$\textbf{Q.E.D.}$$
