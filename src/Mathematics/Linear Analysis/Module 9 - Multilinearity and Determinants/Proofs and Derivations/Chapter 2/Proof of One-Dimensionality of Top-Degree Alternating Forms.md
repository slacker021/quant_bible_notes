---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], noting that $\operatorname{char}(\mathbb{F}) \neq 2$ (so $2$ is invertible in $\mathbb{F}$). Let $V$ be a finite-dimensional nonzero vector space over $\mathbb{F}$ with [[Chapter 3 - Dimension|dimension]] $n := \dim V \ge 1$. Recall that [[Chapter 2 - Alternating Multilinear Forms|$V^{(n)}$ is a vector space]] over $\mathbb{F}$ under pointwise addition and scalar multiplication.

Taking $V = \mathbb{F}^2$ ($n = 2$) with standard basis $(e_1, e_2)$ and [[Chapter 6 - Duality|dual basis]] $(\varphi_1, \varphi_2)$ supplies an explicit **Non-Vacuity Witness**: the form $\alpha_0(u, v) := \varphi_1(u)\varphi_2(v) - \varphi_2(u)\varphi_1(v)$ belongs to $(\mathbb{F}^2)^{(2)}_{\mathrm{alt}}$ and satisfies $\alpha_0(e_1, e_2) = 1 \neq 0$, and $\dim (\mathbb{F}^2)^{(2)}_{\mathrm{alt}} = 1$.

---
### Subspace Verification for $V^{(n)}_{\mathrm{alt}}$
Verify that $V^{(n)}_{\mathrm{alt}}$ is a [[Chapter 3 - Subspaces, Sums, and Direct Sums|subspace]] of $V^{(n)}$:
1. *Additive identity*: The zero $n$-linear form $0_{V^{(n)}}$ maps every $(v_1, \dots, v_n) \in V^n$ to $0 \in \mathbb{F}$. In particular, whenever $v_a = v_b$ for distinct $a, b \in \{1, \dots, n\}$, $0_{V^{(n)}}(v_1, \dots, v_n) = 0$, so $0_{V^{(n)}} \in V^{(n)}_{\mathrm{alt}}$.
2. *Closure under addition*: Let $\alpha_1, \alpha_2 \in V^{(n)}_{\mathrm{alt}}$. For any $v_1, \dots, v_n \in V$ with $v_a = v_b$ for some distinct $a, b \in \{1, \dots, n\}$, both $\alpha_1(v_1, \dots, v_n) = 0$ and $\alpha_2(v_1, \dots, v_n) = 0$, so
   $$
   (\alpha_1 + \alpha_2)(v_1, \dots, v_n) = \alpha_1(v_1, \dots, v_n) + \alpha_2(v_1, \dots, v_n) = 0 + 0 = 0.
   $$
   Hence $\alpha_1 + \alpha_2 \in V^{(n)}_{\mathrm{alt}}$.
3. *Closure under scalar multiplication*: Let $\alpha \in V^{(n)}_{\mathrm{alt}}$ and $\lambda \in \mathbb{F}$. For any $v_1, \dots, v_n \in V$ with $v_a = v_b$ for some distinct $a, b \in \{1, \dots, n\}$, $\alpha(v_1, \dots, v_n) = 0$, so
   $$
   (\lambda\alpha)(v_1, \dots, v_n) = \lambda\,\alpha(v_1, \dots, v_n) = \lambda \cdot 0 = 0.
   $$
   Hence $\lambda\alpha \in V^{(n)}_{\mathrm{alt}}$.

Thus $V^{(n)}_{\mathrm{alt}}$ is a subspace of $V^{(n)}$.

---
### Upper Bound $\dim V^{(n)}_{\mathrm{alt}} \le 1$
Let $\alpha, \alpha' \in V^{(n)}_{\mathrm{alt}}$ with $\alpha \neq 0_{V^{(n)}}$. Because $\alpha$ is not the zero function on $V^n$, there exist $e_1, \dots, e_n \in V$ such that $\alpha(e_1, \dots, e_n) \neq 0$. Because [[Chapter 2 - Alternating Multilinear Forms|alternating multilinear forms vanish on linearly dependent lists]], the list $(e_1, \dots, e_n)$ is linearly independent. Since $n = \dim V$, $(e_1, \dots, e_n)$ is a [[Chapter 3 - Dimension|basis of $V$]].

Set $c := \frac{\alpha'(e_1, \dots, e_n)}{\alpha(e_1, \dots, e_n)} \in \mathbb{F}$, so that $\alpha'(e_1, \dots, e_n) = c\,\alpha(e_1, \dots, e_n)$. For arbitrary $v_1, \dots, v_n \in V$, write $v_k = \sum_{j=1}^n b_{j,k} e_j$ ($b_{j,k} \in \mathbb{F}$) for each $k \in \{1, \dots, n\}$. Applying the [[Proof of Coordinate Expansion Formula for Top-Degree Alternating Forms|coordinate expansion formula for top-degree alternating forms]] to both $\alpha'$ and $\alpha$ gives
$$
\begin{aligned}
\alpha'(v_1, \dots, v_n) &= \alpha'(e_1, \dots, e_n) \sum_{(j_1, \dots, j_n) \in \operatorname{perm}_n} \operatorname{sign}(j_1, \dots, j_n)\, b_{j_1, 1} \cdots b_{j_n, n} \\
&= c\,\alpha(e_1, \dots, e_n) \sum_{(j_1, \dots, j_n) \in \operatorname{perm}_n} \operatorname{sign}(j_1, \dots, j_n)\, b_{j_1, 1} \cdots b_{j_n, n} \\
&= c\,\alpha(v_1, \dots, v_n).
\end{aligned} \tag{1}
$$
Since $v_1, \dots, v_n \in V$ were arbitrary, step 1 shows $\alpha' = c\alpha$. Consequently, every pair of vectors in $V^{(n)}_{\mathrm{alt}}$ is linearly dependent (if one vector is $0_{V^{(n)}}$ the pair is linearly dependent, and otherwise $\alpha' - c\alpha = 0_{V^{(n)}}$). No linearly independent list in $V^{(n)}_{\mathrm{alt}}$ can therefore have length greater than $1$, so $\dim V^{(n)}_{\mathrm{alt}} \le 1$.

---
### Explicit Construction of a Nonzero Element in $V^{(n)}_{\mathrm{alt}}$
Let $(e_1, \dots, e_n)$ be any [[Chapter 2 - Bases|basis of $V$]] and let $(\varphi_1, \dots, \varphi_n)$ be its [[Chapter 6 - Duality|dual basis]] in $V'$, satisfying $\varphi_j(e_k) = \delta_{j,k}$ for all $j, k \in \{1, \dots, n\}$. Define $\alpha : V^n \to \mathbb{F}$ by
$$
\alpha(v_1, \dots, v_n) := \sum_{(j_1, \dots, j_n) \in \operatorname{perm}_n} \operatorname{sign}(j_1, \dots, j_n)\,\varphi_{j_1}(v_1)\cdots \varphi_{j_n}(v_n). \tag{2}
$$

1. *Multilinearity*: Fix $k \in \{1, \dots, n\}$ and $u_1, \dots, u_{k-1}, u_{k+1}, \dots, u_n \in V$. For $v_k \in V$,
   $$
   \alpha(u_1, \dots, u_{k-1}, v_k, u_{k+1}, \dots, u_n) = \sum_{(j_1, \dots, j_n) \in \operatorname{perm}_n} \left(\operatorname{sign}(j_1, \dots, j_n) \prod_{r \neq k} \varphi_{j_r}(u_r)\right) \varphi_{j_k}(v_k),
   $$
   which is a finite linear combination of the linear functionals $\varphi_{j_k} \in V'$, hence a [[Chapter 1 - Vector Space of Linear Maps|linear functional on $V$]]. Thus $\alpha \in V^{(n)}$.

2. *Alternating property*: Suppose $v_1, \dots, v_n \in V$ satisfy $v_a = v_b$ for some $1 \le a < b \le n$ (if $n = 1$, this condition holds vacuously). Define $\tau : \operatorname{perm}_n \to \operatorname{perm}_n$ by swapping the entries at positions $a$ and $b$: $\tau(j_1, \dots, j_n)$ replaces $j_a$ with $j_b$ and $j_b$ with $j_a$ while leaving all other entries unchanged. Then $\tau$ is a bijection on $\operatorname{perm}_n$, [[Chapter 2 - Alternating Multilinear Forms|$\operatorname{sign}(\tau(j_1, \dots, j_n)) = -\operatorname{sign}(j_1, \dots, j_n)$]], and because $v_a = v_b$,
   $$
   \varphi_{j_b}(v_a)\varphi_{j_a}(v_b) = \varphi_{j_b}(v_b)\varphi_{j_a}(v_a),
   $$
   so the product $\prod_{r=1}^n \varphi_{\tau(j)_r}(v_r)$ equals $\prod_{r=1}^n \varphi_{j_r}(v_r)$. Reindexing step 2 by $\tau$ gives $\alpha(v_1, \dots, v_n) = -\alpha(v_1, \dots, v_n)$, so $2\alpha(v_1, \dots, v_n) = 0$. Because $\operatorname{char}(\mathbb{F}) \neq 2$, $\alpha(v_1, \dots, v_n) = 0$. Hence $\alpha \in V^{(n)}_{\mathrm{alt}}$.

3. *Nonzeroness*: Evaluating step 2 at $(v_1, \dots, v_n) = (e_1, \dots, e_n)$ and using $\varphi_{j_r}(e_r) = \delta_{j_r, r}$ shows that $\varphi_{j_1}(e_1)\cdots \varphi_{j_n}(e_n) = 0$ for every $(j_1, \dots, j_n) \in \operatorname{perm}_n \setminus \{(1, \dots, n)\}$, while for $(j_1, \dots, j_n) = (1, \dots, n)$ the product equals $1$ and $\operatorname{sign}(1, \dots, n) = 1$. Therefore
   $$
   \alpha(e_1, \dots, e_n) = 1 \neq 0.
   $$

Because $\alpha \in V^{(n)}_{\mathrm{alt}}$ is nonzero, $\dim V^{(n)}_{\mathrm{alt}} \ge 1$. Combining this with $\dim V^{(n)}_{\mathrm{alt}} \le 1$ yields $\dim V^{(n)}_{\mathrm{alt}} = 1$.

$$
\textbf{Q.E.D.}
$$
