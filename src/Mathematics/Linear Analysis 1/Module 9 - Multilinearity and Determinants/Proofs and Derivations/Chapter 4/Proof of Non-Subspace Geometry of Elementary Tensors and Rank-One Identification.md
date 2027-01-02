---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], and let $V$ and $W$ be [[Chapter 3 - Dimension|finite-dimensional]] vector spaces over $\mathbb{F}$. Denote by $\mathcal{E}(V, W) := \{v \otimes w : (v, w) \in V \times W\} \subseteq V \otimes W$ the set of elementary tensors in $V \otimes W$.

Taking $V = \mathbb{F}^2$ with standard basis $(e_1, e_2)$ and $W = \mathbb{F}^2$ with standard basis $(f_1, f_2)$ supplies an explicit **Non-Vacuity Witness**: $e_1 \otimes f_1, e_2 \otimes f_2 \in \mathcal{E}(\mathbb{F}^2, \mathbb{F}^2)$, whereas $e_1 \otimes f_1 + e_2 \otimes f_2 \notin \mathcal{E}(\mathbb{F}^2, \mathbb{F}^2)$, and under the identification $\mathbb{F}^2 \otimes \mathbb{F}^2 \cong \mathbb{F}^{2, 2}$ this sum corresponds to the identity matrix $I_2 = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$ of rank $2$.

---
### Non-Subspace Geometry of Elementary Tensors
Suppose $\dim V > 1$ and $\dim W > 1$. Then $V$ contains a [[Chapter 3 - Dimension|linearly independent list]] $(e_1, e_2)$ of length $2$ and $W$ contains a linearly independent list $(f_1, f_2)$ of length $2$. By definition, $e_1 \otimes f_1 \in \mathcal{E}(V, W)$ and $e_2 \otimes f_2 \in \mathcal{E}(V, W)$.

Suppose for contradiction that $\mathcal{E}(V, W)$ is a subspace of $V \otimes W$. By [[Chapter 3 - Subspaces, Sums, and Direct Sums|closure under addition]], $e_1 \otimes f_1 + e_2 \otimes f_2 \in \mathcal{E}(V, W)$, so there exist $v \in V$ and $w \in W$ such that
$$
e_1 \otimes f_1 + e_2 \otimes f_2 = v \otimes w. \tag{1}
$$
[[Chapter 2 - Bases|Extend]] $(e_1, e_2)$ to a basis of $V$ and $(f_1, f_2)$ to a basis of $W$. By the [[Chapter 1 - Vector Space of Linear Maps|Linear Map Lemma]], there exist [[Chapter 6 - Duality|dual functionals]] $\varphi_1, \varphi_2 \in V'$ and $\tau_1, \tau_2 \in W'$ satisfying $\varphi_r(e_j) = \delta_{r, j}$ and $\tau_s(f_k) = \delta_{s, k}$ for all $r, j, s, k \in \{1, 2\}$, where $\delta_{p, q} := 1$ if $p = q$ and $0$ otherwise. Evaluating both sides of step 1 at $(\varphi_1, \tau_1)$, $(\varphi_2, \tau_2)$, $(\varphi_1, \tau_2)$, and $(\varphi_2, \tau_1)$ gives
$$
\varphi_1(v)\tau_1(w) = 1, \qquad \varphi_2(v)\tau_2(w) = 1, \qquad \varphi_1(v)\tau_2(w) = 0, \qquad \varphi_2(v)\tau_1(w) = 0.
$$
Multiplying the first two equalities yields $\varphi_1(v)\tau_1(w)\varphi_2(v)\tau_2(w) = 1$, whereas multiplying the last two equalities yields
$$
\varphi_1(v)\tau_1(w)\varphi_2(v)\tau_2(w) = \bigl(\varphi_1(v)\tau_2(w)\bigr)\bigl(\varphi_2(v)\tau_1(w)\bigr) = 0 \cdot 0 = 0.
$$
Because $1 \neq 0$ in $\mathbb{F}$, this is a contradiction. Therefore $\mathcal{E}(V, W)$ is not closed under addition and hence is not a subspace of $V \otimes W$ (in particular, $\mathcal{E}(V, W) \neq V \otimes W$).

---
### Rank-One Identification of $\mathbb{F}^m \otimes \mathbb{F}^n$ with $\mathbb{F}^{m, n}$
Let $m, n \ge 1$ be positive integers, let $(e_1, \dots, e_m)$ denote the [[Chapter 2 - Bases|standard basis]] of $\mathbb{F}^m$, and let $(f_1, \dots, f_n)$ denote the standard basis of $\mathbb{F}^n$. By [[Proof of Tensor-Product Basis and Linear Independence Preservation|the tensor-product basis theorem]], $\{e_j \otimes f_k\}_{j = 1, \dots, m;\, k = 1, \dots, n}$ is a basis of $\mathbb{F}^m \otimes \mathbb{F}^n$. Define the [[Chapter 4 - Invertibility and Isomorphisms|coordinate isomorphism]] $\Theta : \mathbb{F}^m \otimes \mathbb{F}^n \to \mathbb{F}^{m, n}$ into the [[Chapter 3 - Matrices|matrix space]] by
$$
\Theta\!\left(\sum_{k=1}^n \sum_{j=1}^m A_{j, k} (e_j \otimes f_k)\right) := A = (A_{j, k})_{1 \le j \le m,\, 1 \le k \le n} \in \mathbb{F}^{m, n}.
$$
Because $\{e_j \otimes f_k\}_{j = 1, \dots, m;\, k = 1, \dots, n}$ is a basis of $\mathbb{F}^m \otimes \mathbb{F}^n$, $\Theta$ is well-defined and linear, and because it maps this basis bijectively onto the [[Chapter 3 - Matrices|standard matrix-unit basis]] $\{E_{j, k}\}_{1 \le j \le m,\, 1 \le k \le n}$ of $\mathbb{F}^{m, n}$, $\Theta$ is a linear isomorphism.
For any $v = (v_1, \dots, v_m) = \sum_{j=1}^m v_j e_j \in \mathbb{F}^m$ and $w = (w_1, \dots, w_n) = \sum_{k=1}^n w_k f_k \in \mathbb{F}^n$, [[Proof of Bilinearity and Zero-Vanishing Criterion for Elementary Tensors|bilinearity of the tensor product]] gives
$$
v \otimes w = \left(\sum_{j=1}^m v_j e_j\right) \otimes \left(\sum_{k=1}^n w_k f_k\right) = \sum_{k=1}^n \sum_{j=1}^m (v_j w_k)(e_j \otimes f_k),
$$
so $\Theta(v \otimes w)$ is the matrix $A \in \mathbb{F}^{m, n}$ with entries $A_{j, k} = v_j w_k$ for all $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, n\}$.

Prove that $\Theta\bigl(\mathcal{E}(\mathbb{F}^m, \mathbb{F}^n)\bigr) = \{A \in \mathbb{F}^{m, n} : \operatorname{rank} A \le 1\}$:

1. **Inclusion ($\subseteq$).** Let $A = \Theta(v \otimes w)$ with $v = (v_1, \dots, v_m) \in \mathbb{F}^m$ and $w = (w_1, \dots, w_n) \in \mathbb{F}^n$, and let $u \in \mathbb{F}^{m, 1}$ be the column matrix with entries $u_{j, 1} := v_j$ for $1 \le j \le m$. Because $A_{j, k} = v_j w_k = w_k u_{j, 1}$ for all $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, n\}$, the $k$-th column of $A$ is $A_{\cdot, k} = w_k u \in \mathbb{F}^{m, 1}$ for each $k \in \{1, \dots, n\}$. Consequently,
   $$
   \operatorname{span}(A_{\cdot, 1}, \dots, A_{\cdot, n}) \subseteq \operatorname{span}(u) \subseteq \mathbb{F}^{m, 1}.
   $$
   Because $\dim \operatorname{span}(u) \le 1$, it follows that the [[Chapter 3 - Matrices|matrix rank]] satisfies $\operatorname{rank} A = \dim \operatorname{span}(A_{\cdot, 1}, \dots, A_{\cdot, n}) \le 1$ by [[Chapter 3 - Dimension|dimension monotonicity]].

2. **Reverse inclusion ($\supseteq$).** Conversely, let $A \in \mathbb{F}^{m, n}$ satisfy $\operatorname{rank} A \le 1$.
   - If $\operatorname{rank} A = 0$, then $\operatorname{span}(A_{\cdot, 1}, \dots, A_{\cdot, n}) = \{0_{m, 1}\}$, so $A_{\cdot, k} = 0_{m, 1}$ for all $k \in \{1, \dots, n\}$, hence $A = 0_{m, n} = \Theta(0_{\mathbb{F}^m} \otimes 0_{\mathbb{F}^n}) \in \Theta\bigl(\mathcal{E}(\mathbb{F}^m, \mathbb{F}^n)\bigr)$.
   - If $\operatorname{rank} A = 1$, then the column space $\operatorname{span}(A_{\cdot, 1}, \dots, A_{\cdot, n}) \subseteq \mathbb{F}^{m, 1}$ has dimension $1$, so there exists a nonzero column matrix $u \in \mathbb{F}^{m, 1}$ forming a [[Chapter 2 - Bases|basis]] of this column space. Hence, for each $k \in \{1, \dots, n\}$, there exists a unique scalar $w_k \in \mathbb{F}$ such that $A_{\cdot, k} = w_k u$, meaning $A_{j, k} = w_k u_{j, 1} = u_{j, 1} w_k$ for all $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, n\}$. Setting $v := (u_{1, 1}, \dots, u_{m, 1}) \in \mathbb{F}^m$ and $w := (w_1, \dots, w_n) \in \mathbb{F}^n$ yields $A_{j, k} = v_j w_k$ for all $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, n\}$, so $A = \Theta(v \otimes w) \in \Theta\bigl(\mathcal{E}(\mathbb{F}^m, \mathbb{F}^n)\bigr)$.

Therefore, under the identification $\Theta : \mathbb{F}^m \otimes \mathbb{F}^n \to \mathbb{F}^{m, n}$, the set of elementary tensors $\mathcal{E}(\mathbb{F}^m, \mathbb{F}^n)$ corresponds precisely to the set of $m$-by-$n$ matrices over $\mathbb{F}$ of rank at most $1$.
$$
\textbf{Q.E.D.}
$$
