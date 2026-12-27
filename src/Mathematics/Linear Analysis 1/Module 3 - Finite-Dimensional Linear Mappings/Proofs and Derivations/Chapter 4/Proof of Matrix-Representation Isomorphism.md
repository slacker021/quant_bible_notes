---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be finite-dimensional vector spaces over $\mathbb{F}$ with fixed bases $v_1, \dots, v_n$ of $V$ and $w_1, \dots, w_m$ of $W$ where $n := \dim V \ge 1$ and $m := \dim W \ge 1$ (so that the [[Chapter 3 - Matrices|matrix space]] $\mathbb{F}^{m, n}$ is defined), and let $\mathcal{M} : \mathcal{L}(V, W) \to \mathbb{F}^{m, n}$ assign to each $T \in \mathcal{L}(V, W)$ its [[Chapter 3 - Matrices|matrix]] $\mathcal{M}(T) := \mathcal{M}(T, (v_1, \dots, v_n), (w_1, \dots, w_m))$ with respect to these bases. Taking $V = \mathbb{F}^2$ and $W = \mathbb{F}^2$ with [[Chapter 2 - Bases|standard bases]], $\mathcal{M}$ maps the invertible operator $T(x_1, x_2) := (x_1 + x_2, x_2)$ to $\begin{pmatrix} 1_{\mathbb{F}} & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix} \in \mathbb{F}^{2, 2}$, supplying an explicit non-degenerate witness satisfying all hypotheses simultaneously. (Note that in the degenerate boundary case $n = 0$ or $m = 0$, every $T \in \mathcal{L}(V, W)$ equals the zero map $0_{\mathcal{L}(V, W)}$—when $n = 0$, $V = \{0_V\}$ so $T(0_V) = 0_W$ by [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]], and when $m = 0$, $W = \{0_W\}$ so $Tv = 0_W$ for every $v \in V$—and $\mathcal{M}(0_{\mathcal{L}(V, W)})$ is the unique empty $m$-by-$n$ array, yielding a bijection between two singleton spaces.)

---
### Linearity of $\mathcal{M}$
Both $\mathcal{L}(V, W)$ and $\mathbb{F}^{m, n}$ are vector spaces over $\mathbb{F}$ by [[Proof of Vector Space Structure of the Space of Linear Maps|the vector space structure of linear maps]] and [[Proof of Vector Space Structure and Dimension of Matrix Spaces|that of matrix spaces]]. Because $n \ge 1$ and $m \ge 1$, [[Proof of Linearity of Matrix Representation|linearity of matrix representation]] states that for all $S, T \in \mathcal{L}(V, W)$ and all $\lambda \in \mathbb{F}$:
$$
\begin{gather}
\mathcal{M}(S + T) = \mathcal{M}(S) + \mathcal{M}(T) \qquad \text{and} \qquad \mathcal{M}(\lambda T) = \lambda \mathcal{M}(T) \tag{1}
\end{gather}
$$
Step 1 certifies that $\mathcal{M}$ is a [[Chapter 1 - Vector Space of Linear Maps|linear map]] in $\mathcal{L}(\mathcal{L}(V, W), \mathbb{F}^{m, n})$.

---
### Injectivity of $\mathcal{M}$
Suppose that $T$ lies in the [[Chapter 2 - Null Spaces and Ranges|null space]] $\operatorname{null} \mathcal{M}$, meaning $\mathcal{M}(T) = 0_{m, n}$. By [[Chapter 3 - Matrices|the definition of the matrix of a linear map]] and [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]], for each $k \in \{1, \dots, n\}$:
$$
\begin{gather}
T v_k = \sum_{j=1}^m (\mathcal{M}(T))_{j, k} w_j = \sum_{j=1}^m 0_{\mathbb{F}} w_j = 0_W = 0_{\mathcal{L}(V, W)} v_k \tag{2}
\end{gather}
$$
Because $T$ and $0_{\mathcal{L}(V, W)}$ both belong to $\mathcal{L}(V, W)$ and agree on the basis $v_1, \dots, v_n$ of $V$ by step 2, the uniqueness clause of the [[Proof of the Linear Map Lemma|Linear Map Lemma]] forces $T = 0_{\mathcal{L}(V, W)}$. Thus $\operatorname{null} \mathcal{M} \subseteq \{0_{\mathcal{L}(V, W)}\}$; combined with $0_{\mathcal{L}(V, W)} \in \operatorname{null} \mathcal{M}$ (from linearity of $\mathcal{M}$ and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]]), this yields $\operatorname{null} \mathcal{M} = \{0_{\mathcal{L}(V, W)}\}$, and the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]] establishes that $\mathcal{M}$ is injective.

---
### Surjectivity and Isomorphism Conclusion
Let $A \in \mathbb{F}^{m, n}$ be an arbitrary $m$-by-$n$ matrix over $\mathbb{F}$. For each $k \in \{1, \dots, n\}$, define the target vector $y_k \in W$ by:
$$
\begin{gather}
y_k := \sum_{j=1}^m A_{j, k} w_j \tag{3}
\end{gather}
$$
Applying the [[Proof of the Linear Map Lemma|Linear Map Lemma]] to the basis $v_1, \dots, v_n$ of $V$ and the target list $y_1, \dots, y_n \in W$ yields a linear map $T \in \mathcal{L}(V, W)$ satisfying $T v_k = y_k = \sum_{j=1}^m A_{j, k} w_j$ for every $k \in \{1, \dots, n\}$. Because $w_1, \dots, w_m$ is a basis of $W$, the [[Proof of the Unique Representation Criterion for a Basis|unique representation criterion for a basis]] implies that the $(j, k)$-entry of $\mathcal{M}(T)$ equals $A_{j, k}$ for all $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, n\}$, whence $\mathcal{M}(T) = A$. Thus $\operatorname{range} \mathcal{M} = \mathbb{F}^{m, n}$, proving that $\mathcal{M}$ is [[Chapter 2 - Null Spaces and Ranges|surjective]].

Because $\mathcal{M} \in \mathcal{L}(\mathcal{L}(V, W), \mathbb{F}^{m, n})$ is both injective and surjective, the [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|equivalence of invertibility and bijectivity for linear maps]] certifies that $\mathcal{M}$ is invertible and is therefore an [[Chapter 4 - Invertibility and Isomorphisms|isomorphism]] between $\mathcal{L}(V, W)$ and $\mathbb{F}^{m, n}$.
$$\textbf{Q.E.D.}$$