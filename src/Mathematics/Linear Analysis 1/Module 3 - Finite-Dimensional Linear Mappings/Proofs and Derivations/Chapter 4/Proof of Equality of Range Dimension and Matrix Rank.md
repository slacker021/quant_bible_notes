---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be finite-dimensional vector spaces over $\mathbb{F}$ with fixed bases $v_1, \dots, v_n$ of $V$ and $w_1, \dots, w_m$ of $W$ ($n := \dim V \ge 0$, $m := \dim W \ge 0$), and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. Taking $V = \mathbb{F}^3$ and $W = \mathbb{F}^2$ with [[Proof of Algebraic Properties of Fn|standard bases]] and $T(x_1, x_2, x_3) := (x_1, x_2)$—where $\operatorname{range} T = \mathbb{F}^2$ has dimension $2$ and $\mathcal{M}(T) = \begin{pmatrix} 1_{\mathbb{F}} & 0_{\mathbb{F}} & 0_{\mathbb{F}} \\ 0_{\mathbb{F}} & 1_{\mathbb{F}} & 0_{\mathbb{F}} \end{pmatrix}$ has column rank $2$ and rank $2$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($n = 0$ or $m = 0$)
1. **Zero Domain ($n = 0$):** Here $V = \{0_V\}$, so [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|Proposition 1 of the preservation of zero by linear maps]] forces $\operatorname{range} T = \{0_W\}$, which has dimension $0$ by [[Proof of Uniqueness of Basis Classification|the uniqueness of basis classification]]. Meanwhile, $\mathcal{M}(T)$ has $n = 0$ columns, so the [[Proof that Span is the Smallest Containing Subspace|span of its empty list of columns]] is $\{0_{m, 1}\}$, giving column rank $0$.
2. **Zero Codomain ($m = 0$):** Here $W = \{0_W\}$, so $\operatorname{range} T = \{0_W\}$ has dimension $0$. Meanwhile, every column $\mathcal{M}(T)_{\cdot, k}$ ($1 \le k \le n$) lies in the zero-dimensional column space $\{0_{0, 1}\}$, so the span of the columns is $\{0_{0, 1}\}$ and has dimension $0$.

In both boundary cases, $\dim \operatorname{range} T = 0$ equals the column rank of $\mathcal{M}(T)$.

---
### Isomorphism Between $W$ and $\mathbb{F}^{m, 1}$ ($n, m \ge 1$)
Assume henceforth that $n \ge 1$ and $m \ge 1$. By [[Proof of Vector Space Structure and Dimension of Matrix Spaces|the vector space structure of matrix spaces]], $\mathbb{F}^{m, 1}$ is a finite-dimensional vector space over $\mathbb{F}$. Consider the [[Chapter 4 - Invertibility and Isomorphisms|coordinate-column map]] $\Phi : W \to \mathbb{F}^{m, 1}$ defined by $\Phi(w) := \mathcal{M}(w)$ with respect to the basis $w_1, \dots, w_m$ of $W$. For arbitrary $y, z \in W$ and $\lambda \in \mathbb{F}$, the [[Proof of the Unique Representation Criterion for a Basis|unique representation criterion for a basis]] supplies unique scalars $a_1, \dots, a_m, c_1, \dots, c_m \in \mathbb{F}$ such that $y = \sum_{j=1}^m a_j w_j$ and $z = \sum_{j=1}^m c_j w_j$; by the vector space axioms in $W$, $y + z = \sum_{j=1}^m (a_j + c_j) w_j$ and $\lambda y = \sum_{j=1}^m (\lambda a_j) w_j$, so entrywise operations in $\mathbb{F}^{m, 1}$ and the same unique representation criterion give $\Phi(y + z) = \Phi(y) + \Phi(z)$ and $\Phi(\lambda y) = \lambda \Phi(y)$. Thus $\Phi \in \mathcal{L}(W, \mathbb{F}^{m, 1})$.

1. **Injectivity:** By [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|Proposition 1 of the preservation of zero by linear maps]], $\Phi(0_W) = 0_{m, 1}$, so $0_W \in \operatorname{null} \Phi$. Conversely, if $w \in \operatorname{null} \Phi$, then $\mathcal{M}(w) = 0_{m, 1}$, so $w = \sum_{j=1}^m 0_{\mathbb{F}} w_j = 0_W$ by [[Proof of Elementary Arithmetic Properties of Vector Spaces|Proposition 1 of the elementary arithmetic properties of vector spaces]] and the additive identity axiom in $W$. Hence $\operatorname{null} \Phi = \{0_W\}$, and the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]] certifies that $\Phi$ is injective.
2. **Surjectivity:** For any $b = (b_1, \dots, b_m)^{\mathrm{t}} \in \mathbb{F}^{m, 1}$, setting $w := \sum_{j=1}^m b_j w_j \in W$ gives $\Phi(w) = \mathcal{M}(w) = b$ by the [[Proof of the Unique Representation Criterion for a Basis|unique representation criterion for a basis]]. Thus $\Phi$ is surjective.

By the [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|equivalence of invertibility and bijectivity for linear maps]], $\Phi$ is an isomorphism from $W$ onto $\mathbb{F}^{m, 1}$.

---
### Restriction to $\operatorname{range} T$ and Equality of Dimensions
Since [[Proof that the Range Is a Subspace|the range is a subspace]], $\operatorname{range} T$ is a subspace of $W$; because $W$ is finite-dimensional, [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|every subspace of a finite-dimensional vector space is finite-dimensional]], so $\operatorname{range} T$ is finite-dimensional. Because $v_1, \dots, v_n$ spans $V$, [[Proof of Image Preservation of Linear Independence and Spanning Lists|image preservation of spanning lists]] yields:
$$
\begin{gather}
\operatorname{range} T = \operatorname{span}(T v_1, \dots, T v_n) \tag{1}
\end{gather}
$$
Define the subset:
$$
\begin{gather}
U := \operatorname{span}\big(\mathcal{M}(T v_1), \dots, \mathcal{M}(T v_n)\big) = \operatorname{span}\big(\mathcal{M}(T)_{\cdot, 1}, \dots, \mathcal{M}(T)_{\cdot, n}\big) \subseteq \mathbb{F}^{m, 1} \tag{2}
\end{gather}
$$
the second equality in step 2 holding because $\mathcal{M}(T v_k) = \mathcal{M}(T)_{\cdot, k}$ for every $k \in \{1, \dots, n\}$ by the [[Proof of Columns of Matrix of a Linear Map as Basis Image Coordinates|column-basis representation of a linear map's matrix]].

Because $U$ is a [[Proof that Span is the Smallest Containing Subspace|subspace]] of the [[Proof of Vector Space Structure and Dimension of Matrix Spaces|finite-dimensional space]] $\mathbb{F}^{m, 1}$, [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|every subspace of a finite-dimensional vector space is finite-dimensional]], ensuring that $U$ is finite-dimensional. Consider the restriction $\Phi|_{\operatorname{range} T} : \operatorname{range} T \to \mathbb{F}^{m, 1}$ defined by $\Phi|_{\operatorname{range} T}(w) := \Phi(w)$, which inherits additivity and homogeneity from $\Phi$ because $\operatorname{range} T$ is a subspace of $W$, so $\Phi|_{\operatorname{range} T} \in \mathcal{L}(\operatorname{range} T, \mathbb{F}^{m, 1})$. By step 1 and [[Proof of Image Preservation of Linear Independence and Spanning Lists|Proposition 2 of image preservation of spanning lists]] applied to $\Phi|_{\operatorname{range} T}$ and the spanning list $T v_1, \dots, T v_n$ of $\operatorname{range} T$:
$$
\begin{gather}
\operatorname{range}(\Phi|_{\operatorname{range} T}) = \operatorname{span}\big(\Phi(T v_1), \dots, \Phi(T v_n)\big) = U \tag{3}
\end{gather}
$$
Step 3 ensures that $\Phi(w) \in U$ for every $w \in \operatorname{range} T$, so restricting the codomain of $\Phi|_{\operatorname{range} T}$ to the subspace $U$ yields a well-defined, surjective linear map $\Psi \in \mathcal{L}(\operatorname{range} T, U)$ given by $\Psi(w) := \Phi(w)$ (linearity holding because $U$ inherits its operations from $\mathbb{F}^{m, 1}$). Moreover, because $\Phi$ is injective on $W$, $\Psi$ is injective on $\operatorname{range} T$.

By the [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|equivalence of invertibility and bijectivity for linear maps]], $\Psi$ is an isomorphism from $\operatorname{range} T$ onto $U$. Applying the [[Proof of Dimensional Classification of Finite-Dimensional Vector Spaces|dimensional classification of finite-dimensional vector spaces]], step 2, and the [[Proof of Equality of Column Rank and Row Rank|equality of column rank and row rank]] gives:
$$
\begin{gather}
\dim \operatorname{range} T = \dim U = \text{column rank of } \mathcal{M}(T) = \operatorname{rank} \mathcal{M}(T) \tag{4}
\end{gather}
$$
Step 4 completes the proof.
$$\textbf{Q.E.D.}$$