---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, let $U$ be a subspace of $V$, let $W$ be a vector space over $\mathbb{F}$ with unique additive identity $0_W \in W$, and let $S \in \mathcal{L}(U, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. Taking the [[Proof of Algebraic Properties of Fn|vector spaces]] $V = \mathbb{F}^2$ and $W = \mathbb{F}$ over $\mathbb{F}$ with the [[Proof of the Subspace Criterion|subspace]] $U = \{(x, 0_{\mathbb{F}}) : x \in \mathbb{F}\}$ and $S(x, 0_{\mathbb{F}}) := x$—extended by $T(x, y) := x$ in $\mathcal{L}(\mathbb{F}^2, \mathbb{F})$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($U = \{0_V\}$ and $U = V$)
1. **Boundary Case $U = \{0_V\}$:** Because [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linear maps preserve zero]], $S(0_V) = 0_W$. Define $T : V \to W$ to be the zero linear map $T v := 0_W$ for all $v \in V$ (which belongs to $\mathcal{L}(V, W)$ because $T(u + v) = 0_W = 0_W + 0_W = T u + T v$ and $T(\lambda v) = 0_W = \lambda 0_W = \lambda T v$ since [[Proof of Elementary Arithmetic Properties of Vector Spaces|scaling the zero vector yields zero]]). Then $T(0_V) = 0_W = S(0_V)$, so $T u = S u$ for all $u \in U$.
2. **Boundary Case $U = V$:** Here $\mathcal{L}(U, W) = \mathcal{L}(V, W)$, so setting $T := S \in \mathcal{L}(V, W)$ satisfies $T u = S u$ for every $u \in U$.

Assume henceforth that $U \neq \{0_V\}$ and $U \neq V$.

---
### General Case ($U \neq \{0_V\}$ and $U \neq V$)
Because $V$ is finite-dimensional and $U$ is a subspace of $V$, $U$ is also [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|finite-dimensional]]. Hence $U$ admits a [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|basis]] $u_1, \dots, u_m$ of length $m \ge 0$. Because $U \neq \{0_V\}$ and [[Proof that Span is the Smallest Containing Subspace|the span of the empty list]] is $\{0_V\}$, necessarily $m \ge 1$.

Because the addition and scalar multiplication on $U$ are [[Proof of the Subspace Criterion|inherited from]] $V$, the linear independence of $u_1, \dots, u_m$ in $U$ coincides with linear independence of $u_1, \dots, u_m$ in $V$. Because $V$ is finite-dimensional, this linearly independent list [[Proof that Every Linearly Independent List Extends to a Basis|extends to a basis]] of $V$ by adjoining vectors $v_{m+1}, \dots, v_n \in V$ (with $n > m$ because $U \neq V$, for if $n = m$ then $V = \operatorname{span}(u_1, \dots, u_m) = U$) such that:
$$
\begin{gather}
u_1, \dots, u_m, v_{m+1}, \dots, v_n \quad \text{is a basis of } V \tag{1}
\end{gather}
$$
Define $n$ target vectors $w_1, \dots, w_n \in W$ by:
$$
\begin{gather}
w_k := S u_k \quad (1 \le k \le m), \qquad w_j := 0_W \quad (m + 1 \le j \le n) \tag{2}
\end{gather}
$$
Applying the [[Proof of the Linear Map Lemma|Linear Map Lemma]] to the basis of $V$ in step 1 and the target list in step 2 produces a (unique) linear map $T \in \mathcal{L}(V, W)$ satisfying:
$$
\begin{gather}
T u_k = S u_k \quad (1 \le k \le m), \qquad T v_j = 0_W \quad (m + 1 \le j \le n) \tag{3}
\end{gather}
$$

To verify that $T$ extends $S$, let $u \in U$ be arbitrary. Because $u_1, \dots, u_m$ is a basis of $U$, $u$ has a [[Proof of the Unique Representation Criterion for a Basis|unique representation]] $u = \sum_{k=1}^m c_k u_k$ with scalars $c_1, \dots, c_m \in \mathbb{F}$. Using [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of linear combinations]] for both $T \in \mathcal{L}(V, W)$ and $S \in \mathcal{L}(U, W)$ and substituting step 3 yields:
$$
\begin{align}
T u &= T\left(\sum_{k=1}^m c_k u_k\right) \\[2mm]
&= \sum_{k=1}^m c_k (T u_k) \\[2mm]
&= \sum_{k=1}^m c_k (S u_k) \\[2mm]
&= S\left(\sum_{k=1}^m c_k u_k\right) = S u \tag{4}
\end{align}
$$
Because $u \in U$ is arbitrary, step 4 proves that $T u = S u$ for all $u \in U$.
$$\textbf{Q.E.D.}$$
