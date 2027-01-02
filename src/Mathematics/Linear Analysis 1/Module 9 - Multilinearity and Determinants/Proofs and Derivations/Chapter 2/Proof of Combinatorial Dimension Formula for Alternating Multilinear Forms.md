---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], noting that $\operatorname{char}(\mathbb{F}) \neq 2$ (so $2$ is invertible in $\mathbb{F}$). Let $V$ be a finite-dimensional nonzero vector space over $\mathbb{F}$ with [[Chapter 3 - Dimension|dimension]] $n := \dim V \ge 1$, and let $m \ge 1$ be a positive integer. If $m > n$, then [[Proof of Triviality of Alternating Multilinear Forms Above Ambient Dimension|triviality of alternating multilinear forms above ambient dimension]] yields $V^{(m)}_{\mathrm{alt}} = \{0\}$ and $\dim V^{(m)}_{\mathrm{alt}} = 0$. Assume therefore that $1 \le m \le n$. Let $(e_1, \dots, e_n)$ be a [[Chapter 2 - Bases|basis]] of $V$ and let $(\varphi_1, \dots, \varphi_n)$ be its [[Chapter 6 - Duality|dual basis]] in $V'$, so that $\varphi_j(e_k) = \delta_{j,k}$ for all $j, k \in \{1, \dots, n\}$ and $v = \sum_{j=1}^n \varphi_j(v) e_j$ for every $v \in V$.

Let $\mathcal{I}_{n,m} := \{I = (i_1, \dots, i_m) \in \{1, \dots, n\}^m : 1 \le i_1 < i_2 < \cdots < i_m \le n\}$ denote the set of strictly increasing $m$-tuples from $\{1, \dots, n\}$; because each $m$-element subset of $\{1, \dots, n\}$ admits a unique strictly increasing ordering, $|\mathcal{I}_{n,m}| = \binom{n}{m}$. For each $\pi = (\pi_1, \dots, \pi_m) \in \operatorname{perm}_m$, write $\pi(r) := \pi_r$ ($1 \le r \le m$), and for each $I = (i_1, \dots, i_m) \in \mathcal{I}_{n,m}$ define $\alpha_I : V^m \to \mathbb{F}$ by
$$
\alpha_I(v_1, \dots, v_m) := \sum_{\pi \in \operatorname{perm}_m} \operatorname{sign}(\pi) \prod_{r=1}^m \varphi_{i_{\pi(r)}}(v_r). \tag{1}
$$

Taking $V = \mathbb{F}^3$ ($n = 3$) and $m = 2$ with standard basis $(e_1, e_2, e_3)$ and dual basis $(\varphi_1, \varphi_2, \varphi_3)$ supplies an explicit **Non-Vacuity Witness**: $\mathcal{I}_{3,2} = \{(1, 2), (1, 3), (2, 3)\}$ has cardinality $\binom{3}{2} = 3$, and the forms $\alpha_{(1,2)}, \alpha_{(1,3)}, \alpha_{(2,3)} \in (\mathbb{F}^3)^{(2)}_{\mathrm{alt}}$ satisfy $\alpha_I(e_{k_1}, e_{k_2}) = \delta_{I, (k_1, k_2)}$ for all $I, (k_1, k_2) \in \mathcal{I}_{3,2}$, giving $\dim (\mathbb{F}^3)^{(2)}_{\mathrm{alt}} = 3 = \binom{3}{2}$.

---
### Subspace Structure of $V^{(m)}_{\mathrm{alt}}$ and Membership of $\alpha_I$
First, $V^{(m)}_{\mathrm{alt}}$ is a [[Chapter 3 - Subspaces, Sums, and Direct Sums|subspace]] of the vector space $V^{(m)}$: the zero $m$-linear form $0_{V^{(m)}}$ vanishes on all tuples with repeated entries, and if $\beta_1, \beta_2 \in V^{(m)}_{\mathrm{alt}}$ and $\lambda \in \mathbb{F}$, then for any $v_1, \dots, v_m \in V$ with $v_a = v_b$ ($a \neq b$),
$$
(\beta_1 + \beta_2)(v_1, \dots, v_m) = 0 + 0 = 0 \qquad \text{and} \qquad (\lambda\beta_1)(v_1, \dots, v_m) = \lambda \cdot 0 = 0.
$$

Next, fix $I = (i_1, \dots, i_m) \in \mathcal{I}_{n,m}$ and verify that $\alpha_I \in V^{(m)}_{\mathrm{alt}}$:
1. *Multilinearity*: Fix $s \in \{1, \dots, m\}$ and $u_1, \dots, u_{s-1}, u_{s+1}, \dots, u_m \in V$. For $v_s \in V$, step 1 expands as
   $$
   \alpha_I(u_1, \dots, u_{s-1}, v_s, u_{s+1}, \dots, u_m) = \sum_{\pi \in \operatorname{perm}_m} \left(\operatorname{sign}(\pi) \prod_{r \neq s} \varphi_{i_{\pi(r)}}(u_r)\right) \varphi_{i_{\pi(s)}}(v_s),
   $$
   which is a finite linear combination of the linear functionals $\varphi_{i_{\pi(s)}} \in V'$, hence a [[Chapter 1 - Vector Space of Linear Maps|linear functional]] on $V$. Thus $\alpha_I \in V^{(m)}$.
2. *Alternating property*: Suppose $v_1, \dots, v_m \in V$ satisfy $v_a = v_b$ for some $1 \le a < b \le m$ (if $m = 1$, this condition holds vacuously). Define $\tau : \operatorname{perm}_m \to \operatorname{perm}_m$ by swapping the entries at positions $a$ and $b$: $\tau(\pi)(a) := \pi(b)$, $\tau(\pi)(b) := \pi(a)$, and $\tau(\pi)(r) := \pi(r)$ for $r \notin \{a, b\}$. Then $\tau$ is a bijection on $\operatorname{perm}_m$, [[Chapter 2 - Alternating Multilinear Forms|$\operatorname{sign}(\tau(\pi)) = -\operatorname{sign}(\pi)$]], and since $v_a = v_b$,
   $$
   \varphi_{i_{\tau(\pi)(a)}}(v_a)\varphi_{i_{\tau(\pi)(b)}}(v_b) = \varphi_{i_{\pi(b)}}(v_b)\varphi_{i_{\pi(a)}}(v_a),
   $$
   whence $\prod_{r=1}^m \varphi_{i_{\tau(\pi)(r)}}(v_r) = \prod_{r=1}^m \varphi_{i_{\pi(r)}}(v_r)$. Reindexing step 1 by $\tau$ yields $\alpha_I(v_1, \dots, v_m) = -\alpha_I(v_1, \dots, v_m)$, so $2\alpha_I(v_1, \dots, v_m) = 0$ and (since $\operatorname{char}(\mathbb{F}) \neq 2$) $\alpha_I(v_1, \dots, v_m) = 0$. Thus $\alpha_I \in V^{(m)}_{\mathrm{alt}}$.

---
### Dual Evaluation and Linear Independence
Let $I = (i_1, \dots, i_m) \in \mathcal{I}_{n,m}$ and $K = (k_1, \dots, k_m) \in \mathcal{I}_{n,m}$. Evaluating step 1 at $(e_{k_1}, \dots, e_{k_m})$ gives
$$
\alpha_I(e_{k_1}, \dots, e_{k_m}) = \sum_{\pi \in \operatorname{perm}_m} \operatorname{sign}(\pi) \prod_{r=1}^m \delta_{i_{\pi(r)}, k_r}.
$$
A summand $\prod_{r=1}^m \delta_{i_{\pi(r)}, k_r}$ is nonzero if and only if $i_{\pi(r)} = k_r$ for every $r \in \{1, \dots, m\}$. If this holds, then $\{i_1, \dots, i_m\} = \{k_1, \dots, k_m\}$ as subsets of $\{1, \dots, n\}$; because both $I$ and $K$ are strictly increasing, this forces $I = K$ and $i_{\pi(r)} = i_r$ for all $r \in \{1, \dots, m\}$, which in turn forces $\pi = (1, \dots, m)$ (since $i_1 < \cdots < i_m$ are distinct). Because $\operatorname{sign}(1, \dots, m) = 1$,
$$
\alpha_I(e_{k_1}, \dots, e_{k_m}) = \begin{cases} 1 & \text{if } I = K, \\ 0 & \text{if } I \neq K. \end{cases} \tag{2}
$$

To prove linear independence of $(\alpha_I)_{I \in \mathcal{I}_{n,m}}$, suppose $\sum_{I \in \mathcal{I}_{n,m}} c_I \alpha_I = 0_{V^{(m)}}$ for scalars $c_I \in \mathbb{F}$. For any $K = (k_1, \dots, k_m) \in \mathcal{I}_{n,m}$, evaluating both sides on $(e_{k_1}, \dots, e_{k_m})$ and applying step 2 yields
$$
0 = \sum_{I \in \mathcal{I}_{n,m}} c_I \alpha_I(e_{k_1}, \dots, e_{k_m}) = c_K.
$$
Hence $c_K = 0$ for every $K \in \mathcal{I}_{n,m}$, so $(\alpha_I)_{I \in \mathcal{I}_{n,m}}$ is linearly independent in $V^{(m)}_{\mathrm{alt}}$.

---
### Spanning Property and Dimension Count
Let $\alpha \in V^{(m)}_{\mathrm{alt}}$ be arbitrary, and define
$$
\gamma := \alpha - \sum_{I \in \mathcal{I}_{n,m}} \alpha(e_{i_1}, \dots, e_{i_m})\,\alpha_I \in V^{(m)}_{\mathrm{alt}},
$$
where $I = (i_1, \dots, i_m)$. For every $K = (k_1, \dots, k_m) \in \mathcal{I}_{n,m}$, step 2 gives
$$
\gamma(e_{k_1}, \dots, e_{k_m}) = \alpha(e_{k_1}, \dots, e_{k_m}) - \alpha(e_{k_1}, \dots, e_{k_m}) = 0. \tag{3}
$$

Now let $(j_1, \dots, j_m) \in \{1, \dots, n\}^m$ be an arbitrary $m$-tuple of indices:
- If $j_a = j_b$ for some distinct $a, b \in \{1, \dots, m\}$, then $\gamma(e_{j_1}, \dots, e_{j_m}) = 0$ because $\gamma \in V^{(m)}_{\mathrm{alt}}$.
- If $j_1, \dots, j_m$ are pairwise distinct, let $K = (k_1, \dots, k_m) \in \mathcal{I}_{n,m}$ be the unique strictly increasing ordering of $\{j_1, \dots, j_m\}$. Then there exists $\sigma \in \operatorname{perm}_m$ such that $(j_1, \dots, j_m) = (k_{\sigma(1)}, \dots, k_{\sigma(m)})$. By [[Proof of Permutation Equivariance of Alternating Multilinear Forms|permutation equivariance of alternating multilinear forms]] and step 3,
  $$
  \gamma(e_{j_1}, \dots, e_{j_m}) = \gamma(e_{k_{\sigma(1)}}, \dots, e_{k_{\sigma(m)}}) = \operatorname{sign}(\sigma)\,\gamma(e_{k_1}, \dots, e_{k_m}) = \operatorname{sign}(\sigma)\cdot 0 = 0.
  $$

Thus $\gamma(e_{j_1}, \dots, e_{j_m}) = 0$ for all $(j_1, \dots, j_m) \in \{1, \dots, n\}^m$. For arbitrary $v_1, \dots, v_m \in V$, expanding each $v_r = \sum_{j_r=1}^n \varphi_{j_r}(v_r) e_{j_r}$ ($1 \le r \le m$) and applying $m$-linearity of $\gamma$ yields
$$
\gamma(v_1, \dots, v_m) = \sum_{j_1=1}^n \cdots \sum_{j_m=1}^n \varphi_{j_1}(v_1)\cdots \varphi_{j_m}(v_m)\,\gamma(e_{j_1}, \dots, e_{j_m}) = 0.
$$
Hence $\gamma = 0_{V^{(m)}}$, so $\alpha = \sum_{I \in \mathcal{I}_{n,m}} \alpha(e_{i_1}, \dots, e_{i_m})\,\alpha_I$. Therefore $(\alpha_I)_{I \in \mathcal{I}_{n,m}}$ spans $V^{(m)}_{\mathrm{alt}}$ and is a [[Chapter 2 - Bases|basis]] of $V^{(m)}_{\mathrm{alt}}$. Consequently,
$$
\dim V^{(m)}_{\mathrm{alt}} = |\mathcal{I}_{n,m}| = \binom{n}{m} = \binom{\dim V}{m}.
$$

$$
\textbf{Q.E.D.}
$$
