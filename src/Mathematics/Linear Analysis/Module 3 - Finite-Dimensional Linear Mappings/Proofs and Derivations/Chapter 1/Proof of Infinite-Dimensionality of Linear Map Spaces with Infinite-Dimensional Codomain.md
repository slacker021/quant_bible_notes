---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with $\dim V > 0$ and [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, let $W$ be an infinite-dimensional vector space over $\mathbb{F}$ with unique additive identity $0_W \in W$, and let $\mathcal{L}(V, W)$ denote the [[Proof of Vector Space Structure of the Space of Linear Maps|vector space of linear maps]] from $V$ to $W$. Taking $V = \mathbb{F}$ [[Proof of Algebraic Properties of Fn|over itself]] ($\dim \mathbb{F} = 1 > 0$) and $W = \mathcal{P}(\mathbb{F})$ (which is [[Proof of Structure and Dimensionality of Polynomial Spaces|infinite-dimensional]])—where the maps $T_k(c) := c z^{k-1}$ for $k \in \mathbb{N}$ form an infinite linearly independent sequence in $\mathcal{L}(\mathbb{F}, \mathcal{P}(\mathbb{F}))$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Basis Selection and Contradiction Setup
Because $V$ is finite-dimensional, $V$ [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|has a basis]] $v_1, \dots, v_n$, and by [[Proof of Invariance of Basis Length|invariance of basis length]], its length satisfies $n = \dim V > 0$, whence $n \ge 1$.

Proceed by contradiction and assume that $\mathcal{L}(V, W)$ is finite-dimensional. By definition, there exists a finite list $T_1, \dots, T_m$ of length $m \ge 0$ in $\mathcal{L}(V, W)$ such that:
$$
\begin{gather}
\operatorname{span}(T_1, \dots, T_m) = \mathcal{L}(V, W) \tag{1}
\end{gather}
$$

---
### Boundary Case ($m = 0$)
Suppose first that $m = 0$, so the spanning list in step 1 is the empty list $()$. Because [[Proof that Span is the Smallest Containing Subspace|the span of the empty list is the zero subspace]], step 1 forces $\mathcal{L}(V, W) = \operatorname{span}(()) = \{0_{\mathcal{L}(V, W)}\}$.

On the other hand, because $W$ is infinite-dimensional, $W \neq \{0_W\}$ (otherwise $W = \{0_W\} = \operatorname{span}(())$ would be [[Proof that Span is the Smallest Containing Subspace|spanned by the empty list]], making $W$ finite-dimensional). Choose a nonzero vector $w \in W \setminus \{0_W\}$. Applying the [[Proof of the Linear Map Lemma|Linear Map Lemma]] to the basis $v_1, \dots, v_n$ ($n \ge 1$) of $V$ with target list $w_1 := w$ and (when $n \ge 2$) $w_k := 0_W$ for $2 \le k \le n$ yields a linear map $T \in \mathcal{L}(V, W)$ satisfying $T v_1 = w \neq 0_W = 0_{\mathcal{L}(V, W)}(v_1)$. Thus $T \neq 0_{\mathcal{L}(V, W)}$, contradicting $\mathcal{L}(V, W) = \{0_{\mathcal{L}(V, W)}\}$.

---
### General Case ($m \ge 1$)
Assume now that $m \ge 1$, and form the finite list of $m$ vectors in $W$:
$$
\begin{gather}
T_1 v_1, T_2 v_1, \dots, T_m v_1 \tag{2}
\end{gather}
$$
Because every entry of step 2 lies in $W$ and [[Proof that Span is the Smallest Containing Subspace|the span is the smallest containing subspace]], $\operatorname{span}(T_1 v_1, \dots, T_m v_1) \subseteq W$.

For the reverse inclusion, let $w \in W$ be arbitrary. Applying the [[Proof of the Linear Map Lemma|Linear Map Lemma]] to the basis $v_1, \dots, v_n$ ($n \ge 1$) of $V$ with target vectors $w_1 := w$ and (when $n \ge 2$) $w_k := 0_W$ for $2 \le k \le n$ guarantees the existence of a linear map $T \in \mathcal{L}(V, W)$ such that:
$$
\begin{gather}
T v_1 = w \tag{3}
\end{gather}
$$
By step 1, $T \in \operatorname{span}(T_1, \dots, T_m)$, so there exist scalars $c_1, \dots, c_m \in \mathbb{F}$ satisfying $T = \sum_{j=1}^m c_j T_j$. By the definitions of [[Chapter 1 - Vector Space of Linear Maps|pointwise addition and scalar multiplication]] on $\mathcal{L}(V, W)$ (extended to $m$-term sums via [[Proof that Induction Works|induction]]) and step 3:
$$
\begin{gather}
w = T v_1 = \left(\sum_{j=1}^m c_j T_j\right)(v_1) = \sum_{j=1}^m c_j (T_j v_1) \in \operatorname{span}(T_1 v_1, \dots, T_m v_1) \tag{4}
\end{gather}
$$
Because $w \in W$ is arbitrary, step 4 establishes $W \subseteq \operatorname{span}(T_1 v_1, \dots, T_m v_1)$, and hence $\operatorname{span}(T_1 v_1, \dots, T_m v_1) = W$. Thus $W$ is spanned by the finite list in step 2, contradicting the hypothesis that $W$ is infinite-dimensional.

Therefore $\mathcal{L}(V, W)$ is infinite-dimensional.
$$\textbf{Q.E.D.}$$
