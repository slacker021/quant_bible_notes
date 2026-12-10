---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], noting that $\operatorname{char}(\mathbb{F}) \neq 2$ so that $\frac{1}{2} \in \mathbb{F}$ exists. Let $V$ be a finite-dimensional nonzero vector space over $\mathbb{F}$ of [[Chapter 3 - Dimension|dimension]] $n := \dim V \ge 1$. Let $V^{(2)}$ denote the vector space of bilinear forms on $V$ under pointwise addition and scalar multiplication, and let $V^{(2)}_{\mathrm{sym}}$ and $V^{(2)}_{\mathrm{alt}}$ denote the sets of [[Chapter 1 - Bilinear Forms and Quadratic Forms|symmetric and alternating bilinear forms]] on $V$, respectively.

As an explicit **Non-Vacuity Witness**, choosing a [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|basis]] $(e_1, \dots, e_n)$ of $V$ with [[Chapter 6 - Duality|dual basis]] $(\varphi_1, \dots, \varphi_n)$ of $V'$, the bilinear form $\rho_0(u, w) := \varphi_1(u)\varphi_1(w)$ belongs to $V^{(2)}_{\mathrm{sym}}$ with $\rho_0(e_1, e_1) = 1 \neq 0$; if $n \ge 2$, $\alpha_0(u, w) := \varphi_1(u)\varphi_2(w) - \varphi_2(u)\varphi_1(w)$ belongs to $V^{(2)}_{\mathrm{alt}}$ with $\alpha_0(e_1, e_2) = 1 \neq 0$, whereas if $n = 1$, $V^{(2)}_{\mathrm{alt}} = \{0_{V^{(2)}}\}$.

---
### Verification that $V^{(2)}_{\mathrm{sym}}$ and $V^{(2)}_{\mathrm{alt}}$ are Subspaces of $V^{(2)}$
Each set is verified to be a subspace of $V^{(2)}$ via the [[Proof of the Subspace Criterion|subspace criterion]]:
1. For $V^{(2)}_{\mathrm{sym}}$:
   - The zero bilinear form $0_{V^{(2)}}$ satisfies $0_{V^{(2)}}(u, w) = 0 = 0_{V^{(2)}}(w, u)$ for all $u, w \in V$, so $0_{V^{(2)}} \in V^{(2)}_{\mathrm{sym}}$.
   - If $\rho_1, \rho_2 \in V^{(2)}_{\mathrm{sym}}$, then $\rho_1 + \rho_2 \in V^{(2)}$ and, for all $u, w \in V$,
     $$(\rho_1 + \rho_2)(u, w) = \rho_1(u, w) + \rho_2(u, w) = \rho_1(w, u) + \rho_2(w, u) = (\rho_1 + \rho_2)(w, u),$$
     so $\rho_1 + \rho_2 \in V^{(2)}_{\mathrm{sym}}$.
   - If $\rho \in V^{(2)}_{\mathrm{sym}}$ and $\lambda \in \mathbb{F}$, then $\lambda \rho \in V^{(2)}$ and, for all $u, w \in V$,
     $$(\lambda \rho)(u, w) = \lambda \rho(u, w) = \lambda \rho(w, u) = (\lambda \rho)(w, u),$$
     so $\lambda \rho \in V^{(2)}_{\mathrm{sym}}$.
2. For $V^{(2)}_{\mathrm{alt}}$:
   - The zero bilinear form $0_{V^{(2)}}$ satisfies $0_{V^{(2)}}(v, v) = 0$ for all $v \in V$, so $0_{V^{(2)}} \in V^{(2)}_{\mathrm{alt}}$.
   - If $\alpha_1, \alpha_2 \in V^{(2)}_{\mathrm{alt}}$, then $\alpha_1 + \alpha_2 \in V^{(2)}$ and, for all $v \in V$,
     $$(\alpha_1 + \alpha_2)(v, v) = \alpha_1(v, v) + \alpha_2(v, v) = 0 + 0 = 0,$$
     so $\alpha_1 + \alpha_2 \in V^{(2)}_{\mathrm{alt}}$.
   - If $\alpha \in V^{(2)}_{\mathrm{alt}}$ and $\lambda \in \mathbb{F}$, then $\lambda \alpha \in V^{(2)}$ and, for all $v \in V$,
     $$(\lambda \alpha)(v, v) = \lambda \alpha(v, v) = \lambda \cdot 0 = 0,$$
     so $\lambda \alpha \in V^{(2)}_{\mathrm{alt}}$.

Thus both $V^{(2)}_{\mathrm{sym}}$ and $V^{(2)}_{\mathrm{alt}}$ are subspaces of $V^{(2)}$.

---
### Direct-Sum Decomposition $V^{(2)} = V^{(2)}_{\mathrm{sym}} \oplus V^{(2)}_{\mathrm{alt}}$
First, to establish $V^{(2)} = V^{(2)}_{\mathrm{sym}} + V^{(2)}_{\mathrm{alt}}$, let $\beta \in V^{(2)}$ be arbitrary. Define $\tilde{\beta} : V \times V \to \mathbb{F}$ by $\tilde{\beta}(u, w) := \beta(w, u)$. Because $\beta \in V^{(2)}$, holding either slot of $\tilde{\beta}$ fixed yields a linear functional in the other slot, so $\tilde{\beta} \in V^{(2)}$. Because $V^{(2)}$ is a vector space and $\operatorname{char}(\mathbb{F}) \neq 2$, the functions $\rho, \alpha : V \times V \to \mathbb{F}$ defined by
$$
\begin{gather}
\rho := \frac{1}{2}(\beta + \tilde{\beta}), \qquad \alpha := \frac{1}{2}(\beta - \tilde{\beta}) \tag{1}
\end{gather}
$$
both belong to $V^{(2)}$. For all $u, w \in V$,
$$\rho(w, u) = \frac{\beta(w, u) + \beta(u, w)}{2} = \rho(u, w),$$
so $\rho \in V^{(2)}_{\mathrm{sym}}$, and for all $v \in V$,
$$\alpha(v, v) = \frac{\beta(v, v) - \beta(v, v)}{2} = 0,$$
so $\alpha \in V^{(2)}_{\mathrm{alt}}$. Furthermore, step 1 yields $\rho + \alpha = \frac{1}{2}(\beta + \tilde{\beta}) + \frac{1}{2}(\beta - \tilde{\beta}) = \beta$. Hence $V^{(2)} \subseteq V^{(2)}_{\mathrm{sym}} + V^{(2)}_{\mathrm{alt}}$; the reverse inclusion holds because $V^{(2)}_{\mathrm{sym}}$ and $V^{(2)}_{\mathrm{alt}}$ are subspaces of $V^{(2)}$, giving $V^{(2)} = V^{(2)}_{\mathrm{sym}} + V^{(2)}_{\mathrm{alt}}$.

Second, to establish $V^{(2)}_{\mathrm{sym}} \cap V^{(2)}_{\mathrm{alt}} = \{0_{V^{(2)}}\}$, let $\beta \in V^{(2)}_{\mathrm{sym}} \cap V^{(2)}_{\mathrm{alt}}$. For all $u, w \in V$, symmetry gives $\beta(u, w) = \beta(w, u)$, while [[Proof of Antisymmetry Characterization of Alternating Bilinear Forms|antisymmetry of alternating bilinear forms]] gives $\beta(u, w) = -\beta(w, u)$. Adding these two equations yields $2\beta(u, w) = 0$; multiplying by $\frac{1}{2}$ gives $\beta(u, w) = 0$ for all $u, w \in V$, so $\beta = 0_{V^{(2)}}$.

By the [[Proof of Intersection Criterion for Direct Sums of Two Subspaces|intersection criterion for direct sums of two subspaces]], it follows that
$$
\begin{gather}
V^{(2)} = V^{(2)}_{\mathrm{sym}} \oplus V^{(2)}_{\mathrm{alt}}. \tag{2}
\end{gather}
$$

---
### Dimensions of $V^{(2)}_{\mathrm{sym}}$ and $V^{(2)}_{\mathrm{alt}}$
Fix a basis $(e_1, \dots, e_n)$ of $V$. The [[Chapter 1 - Bilinear Forms and Quadratic Forms|matrix representation map]] $\Phi : V^{(2)} \to \mathbb{F}^{n \times n}$ defined by $\Phi(\beta) := \mathcal{M}(\beta, (e_1, \dots, e_n))$ is a linear isomorphism.

Let $\mathcal{S}_n(\mathbb{F}) := \{A \in \mathbb{F}^{n \times n} : A^{\mathsf{T}} = A\}$ denote the subspace of symmetric $n \times n$ matrices. A bilinear form $\rho \in V^{(2)}$ belongs to $V^{(2)}_{\mathrm{sym}}$ if and only if $\Phi(\rho) \in \mathcal{S}_n(\mathbb{F})$: indeed, if $\rho \in V^{(2)}_{\mathrm{sym}}$, then $\Phi(\rho)_{j, k} = \rho(e_j, e_k) = \rho(e_k, e_j) = \Phi(\rho)_{k, j}$ for all $1 \le j, k \le n$; conversely, if $\Phi(\rho) \in \mathcal{S}_n(\mathbb{F})$, then for any $u = \sum_{j=1}^n a_j e_j$ and $w = \sum_{k=1}^n b_k e_k$ in $V$, bilinearity gives
$$\rho(u, w) = \sum_{j=1}^n \sum_{k=1}^n a_j b_k \rho(e_j, e_k) = \sum_{j=1}^n \sum_{k=1}^n a_j b_k \rho(e_k, e_j) = \rho(w, u).$$
For each pair $(j, k)$ with $1 \le j \le k \le n$, define $S^{(j, k)} \in \mathcal{S}_n(\mathbb{F})$ by $(S^{(j, k)})_{j, k} = (S^{(j, k)})_{k, j} = 1$ and all other entries equal to $0$. Every $A \in \mathcal{S}_n(\mathbb{F})$ satisfies $A = \sum_{1 \le j \le k \le n} A_{j, k} S^{(j, k)}$; moreover, if $\sum_{1 \le j \le k \le n} c_{j, k} S^{(j, k)} = 0$, evaluating the $(j, k)$-entry for each $1 \le j \le k \le n$ yields $c_{j, k} = 0$. Thus $(S^{(j, k)})_{1 \le j \le k \le n}$ is a basis of $\mathcal{S}_n(\mathbb{F})$ of length $\sum_{k=1}^n k = \frac{n(n+1)}{2}$. Because $\Phi$ restricts to an isomorphism from $V^{(2)}_{\mathrm{sym}}$ onto $\mathcal{S}_n(\mathbb{F})$,
$$
\begin{gather}
\dim V^{(2)}_{\mathrm{sym}} = \dim \mathcal{S}_n(\mathbb{F}) = \frac{n(n+1)}{2}. \tag{3}
\end{gather}
$$

Similarly, let $\mathcal{A}_n(\mathbb{F}) := \{A \in \mathbb{F}^{n \times n} : A^{\mathsf{T}} = -A\}$ denote the subspace of skew-symmetric $n \times n$ matrices (note that $A_{j, j} = -A_{j, j}$ implies $A_{j, j} = 0$ because $\operatorname{char}(\mathbb{F}) \neq 2$). By the [[Proof of Antisymmetry Characterization of Alternating Bilinear Forms|antisymmetry characterization of alternating bilinear forms]], $\alpha \in V^{(2)}_{\mathrm{alt}}$ implies $\Phi(\alpha)_{j, k} = \alpha(e_j, e_k) = -\alpha(e_k, e_j) = -\Phi(\alpha)_{k, j}$ for all $1 \le j, k \le n$, so $\Phi(\alpha) \in \mathcal{A}_n(\mathbb{F})$. Conversely, if $\Phi(\alpha) \in \mathcal{A}_n(\mathbb{F})$, then for any $u = \sum_{j=1}^n a_j e_j$ and $w = \sum_{k=1}^n b_k e_k$ in $V$, bilinearity gives
$$\alpha(u, w) = \sum_{j=1}^n \sum_{k=1}^n a_j b_k \alpha(e_j, e_k) = -\sum_{j=1}^n \sum_{k=1}^n a_j b_k \alpha(e_k, e_j) = -\alpha(w, u),$$
so $\alpha \in V^{(2)}_{\mathrm{alt}}$ by the [[Proof of Antisymmetry Characterization of Alternating Bilinear Forms|antisymmetry characterization of alternating bilinear forms]]. For each pair $(j, k)$ with $1 \le j < k \le n$, define $K^{(j, k)} \in \mathcal{A}_n(\mathbb{F})$ by $(K^{(j, k)})_{j, k} = 1$, $(K^{(j, k)})_{k, j} = -1$, and all other entries equal to $0$ (when $n = 1$, this index set is empty and $\mathcal{A}_1(\mathbb{F}) = \{0\}$). Every $A \in \mathcal{A}_n(\mathbb{F})$ satisfies $A = \sum_{1 \le j < k \le n} A_{j, k} K^{(j, k)}$ because $A_{j, j} = 0$ for all $j$, and if $\sum_{1 \le j < k \le n} c_{j, k} K^{(j, k)} = 0$, evaluating the $(j, k)$-entry for each $1 \le j < k \le n$ gives $c_{j, k} = 0$. Thus $(K^{(j, k)})_{1 \le j < k \le n}$ is a basis of $\mathcal{A}_n(\mathbb{F})$ of length $\sum_{k=1}^n (k - 1) = \frac{n(n-1)}{2}$. Because $\Phi$ restricts to an isomorphism from $V^{(2)}_{\mathrm{alt}}$ onto $\mathcal{A}_n(\mathbb{F})$,
$$
\begin{gather}
\dim V^{(2)}_{\mathrm{alt}} = \dim \mathcal{A}_n(\mathbb{F}) = \frac{n(n-1)}{2}. \tag{4}
\end{gather}
$$
In particular, steps 2, 3, and 4 are consistent with [[Proof of Subadditivity of Dimension and Direct-Sum Equality Criterion|subadditivity of dimension and the direct-sum equality criterion]], as $\frac{n(n+1)}{2} + \frac{n(n-1)}{2} = n^2 = \dim V^{(2)}$.

$$
\textbf{Q.E.D.}
$$
