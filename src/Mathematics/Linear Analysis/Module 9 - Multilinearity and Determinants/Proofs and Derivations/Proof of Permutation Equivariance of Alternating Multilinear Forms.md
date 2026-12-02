---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional nonzero vector space over $\mathbb{F}$ ([[Chapter 3 - Dimension]]), and let $m \ge 1$ be a positive integer. Let $\alpha \in V^{(m)}_{\mathrm{alt}}$ be an alternating $m$-linear form on $V$, let $v_1, \dots, v_m \in V$, and let $(j_1, \dots, j_m) \in \operatorname{perm}_m$ be a permutation of $(1, \dots, m)$ ([[Chapter 2 - Alternating Multilinear Forms]]).

Taking $V = \mathbb{F}^2$ with standard basis $(e_1, e_2)$, $m = 2$, $\alpha_0((x_1, x_2), (y_1, y_2)) := x_1 y_2 - x_2 y_1 \in (\mathbb{F}^2)^{(2)}_{\mathrm{alt}}$, $(v_1, v_2) = (e_1, e_2)$, and $(j_1, j_2) = (2, 1) \in \operatorname{perm}_2$ supplies an explicit **Non-Vacuity Witness**: $\operatorname{sign}(2, 1) = -1$ and $\alpha_0(e_2, e_1) = -1 = \operatorname{sign}(2, 1)\alpha_0(e_1, e_2) \neq 0$.

---
### Sorting a Permutation by Transpositions
Construct a finite sequence of permutations $\pi^{(0)}, \pi^{(1)}, \dots, \pi^{(m)} \in \operatorname{perm}_m$ inductively as follows. Set $\pi^{(0)} := (j_1, \dots, j_m)$. For each $k \in \{1, \dots, m\}$, suppose $\pi^{(k-1)} = (p_1, \dots, p_m) \in \operatorname{perm}_m$ has been constructed so that $p_r = r$ for all $1 \le r < k$ (for $k = 1$, this condition is vacuous). Because $\pi^{(k-1)} \in \operatorname{perm}_m$ contains each integer in $\{1, \dots, m\}$ exactly once, there exists a unique index $\ell \in \{1, \dots, m\}$ such that $p_\ell = k$. Since $p_r = r < k$ for every $1 \le r < k$, necessarily $\ell \ge k$.
- If $\ell = k$, set $\pi^{(k)} := \pi^{(k-1)}$.
- If $\ell > k$, define $\pi^{(k)}$ from $\pi^{(k-1)}$ by a single transposition swapping the entries at positions $k$ and $\ell$.

In either case, $\pi^{(k)} \in \operatorname{perm}_m$ satisfies $\pi^{(k)}_r = r$ for all $1 \le r \le k$. By finite induction on $k$, $\pi^{(m)} = (1, \dots, m)$. Discarding the steps where $\ell = k$ leaves a finite sequence of $t \ge 0$ transpositions
$$
(j_1, \dots, j_m) = \sigma^{(0)} \to \sigma^{(1)} \to \cdots \to \sigma^{(t)} = (1, \dots, m), \tag{1}
$$
where each $\sigma^{(s)}$ ($1 \le s \le t$) is obtained from $\sigma^{(s-1)}$ by swapping two entries in distinct positions.

---
### Tracking Value and Sign Across Transpositions
For each $s \in \{1, \dots, t\}$, $\sigma^{(s)}$ is obtained from $\sigma^{(s-1)}$ by swapping two distinct slots, say positions $a$ and $b$ with $1 \le a < b \le m$. Consequently:
1. On the vector tuple $(v_{\sigma^{(s-1)}_1}, \dots, v_{\sigma^{(s-1)}_m})$, passing to $(v_{\sigma^{(s)}_1}, \dots, v_{\sigma^{(s)}_m})$ swaps the vectors in slots $a$ and $b$. Because $\alpha \in V^{(m)}_{\mathrm{alt}}$, swapping two slots multiplies the value of $\alpha$ by $-1$ ([[Chapter 2 - Alternating Multilinear Forms]]), so
   $$
   \alpha(v_{\sigma^{(s)}_1}, \dots, v_{\sigma^{(s)}_m}) = -\alpha(v_{\sigma^{(s-1)}_1}, \dots, v_{\sigma^{(s-1)}_m}).
   $$
2. On the permutation, swapping two entries multiplies the sign by $-1$ ([[Chapter 2 - Alternating Multilinear Forms]]), so
   $$
   \operatorname{sign}(\sigma^{(s)}) = -\operatorname{sign}(\sigma^{(s-1)}).
   $$

Applying these two relations inductively across all $s = 1, \dots, t$ in step 1 yields
$$
\alpha(v_1, \dots, v_m) = \alpha(v_{\sigma^{(t)}_1}, \dots, v_{\sigma^{(t)}_m}) = (-1)^t \alpha(v_{j_1}, \dots, v_{j_m}) \tag{2}
$$
and
$$
\operatorname{sign}(1, \dots, m) = \operatorname{sign}(\sigma^{(t)}) = (-1)^t \operatorname{sign}(j_1, \dots, j_m). \tag{3}
$$
In the identity permutation $(1, \dots, m)$, no pair $(k, \ell)$ with $1 \le k < \ell \le m$ has $k$ appearing after $\ell$, so $\operatorname{sign}(1, \dots, m) = (-1)^0 = 1$. Substituting $\operatorname{sign}(1, \dots, m) = 1$ into step 3 and multiplying both sides by $(-1)^t$ (using $(-1)^{2t} = 1$) gives $(-1)^t = \operatorname{sign}(j_1, \dots, j_m)$. Multiplying step 2 by $(-1)^t$ therefore produces
$$
\alpha(v_{j_1}, \dots, v_{j_m}) = (-1)^t \alpha(v_1, \dots, v_m) = \operatorname{sign}(j_1, \dots, j_m)\alpha(v_1, \dots, v_m).
$$

$$
\textbf{Q.E.D.}
$$
