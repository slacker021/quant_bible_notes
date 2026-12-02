---
dg-publish: true
---
Let $m \ge 2$ be an integer (for $m = 1$, there are no two distinct entries in $(1) \in \operatorname{perm}_1$, so the statement holds vacuously). Let $\sigma = (j_1, \dots, j_m) \in \operatorname{perm}_m$ be a permutation of $(1, \dots, m)$, and let $p, q \in \{1, \dots, m\}$ be two distinct positions with $p < q$. Let $\tau = (k_1, \dots, k_m) \in \operatorname{perm}_m$ be the permutation obtained from $\sigma$ by swapping the entries at positions $p$ and $q$, so that
$$
k_p = j_q, \qquad k_q = j_p, \qquad \text{and} \qquad k_r = j_r \quad \text{for all } r \in \{1, \dots, m\} \setminus \{p, q\}.
$$

Taking $m = 4$, $\sigma = (1, 3, 2, 4) \in \operatorname{perm}_4$, and swapping positions $p = 1$ and $q = 4$ yields $\tau = (4, 3, 2, 1) \in \operatorname{perm}_4$ and supplies an explicit **Non-Vacuity Witness**: in $\sigma$, only the pair $(2, 3)$ is out of natural order, so $\operatorname{sign}(\sigma) = (-1)^1 = -1$; in $\tau$, all $\binom{4}{2} = 6$ pairs $(a, b)$ with $1 \le a < b \le 4$ are out of natural order, so $\operatorname{sign}(\tau) = (-1)^6 = 1 = -\operatorname{sign}(\sigma)$.

---
### Inversion-Pair Decomposition
Let $\mathcal{P} := \{(r, s) \in \{1, \dots, m\}^2 : r < s\}$ denote the set of all ordered pairs of positions. Because any $\pi = (\pi_1, \dots, \pi_m) \in \operatorname{perm}_m$ contains each integer $1, \dots, m$ exactly once, an ordered pair of values $(a, b)$ with $1 \le a < b \le m$ appears with $a$ after $b$ in $\pi$ if and only if $a = \pi_s$ and $b = \pi_r$ for a unique position pair $(r, s) \in \mathcal{P}$ with $\pi_r > \pi_s$. Thus the inversion count $N(\pi)$ in $\operatorname{sign}(\pi) = (-1)^{N(\pi)}$ is given by
$$
N(\pi) = \bigl|\{(r, s) \in \mathcal{P} : \pi_r > \pi_s\}\bigr|.
$$

Partition $\mathcal{P}$ into four mutually disjoint subsets:
1. $\mathcal{P}_0 := \{(r, s) \in \mathcal{P} : r \notin \{p, q\} \text{ and } s \notin \{p, q\}\}$,
2. $\mathcal{P}_{\mathrm{ext}} := \{(r, s) \in \mathcal{P} : r < p \text{ and } s \in \{p, q\}\} \cup \{(r, s) \in \mathcal{P} : r \in \{p, q\} \text{ and } s > q\}$,
3. $\mathcal{P}_{\mathrm{mid}} := \{(p, t) : p < t < q\} \cup \{(t, q) : p < t < q\}$,
4. $\mathcal{P}_{p,q} := \{(p, q)\}$.

For any subset $\mathcal{S} \subseteq \mathcal{P}$ and $\pi \in \{\sigma, \tau\}$, write $N_{\mathcal{S}}(\pi) := |\{(r, s) \in \mathcal{S} : \pi_r > \pi_s\}|$, so that
$$
N(\tau) - N(\sigma) = \bigl(N_{\mathcal{P}_0}(\tau) - N_{\mathcal{P}_0}(\sigma)\bigr) + \bigl(N_{\mathcal{P}_{\mathrm{ext}}}(\tau) - N_{\mathcal{P}_{\mathrm{ext}}}(\sigma)\bigr) + \bigl(N_{\mathcal{P}_{\mathrm{mid}}}(\tau) - N_{\mathcal{P}_{\mathrm{mid}}}(\sigma)\bigr) + \bigl(N_{\mathcal{P}_{p,q}}(\tau) - N_{\mathcal{P}_{p,q}}(\sigma)\bigr).
$$

---
### Parity Analysis on Each Subset
Evaluate the difference $N_{\mathcal{S}}(\tau) - N_{\mathcal{S}}(\sigma)$ on each of the four subsets:

1. **Pairs disjoint from $\{p, q\}$ ($\mathcal{P}_0$).** For every $(r, s) \in \mathcal{P}_0$, $k_r = j_r$ and $k_s = j_s$, so $k_r > k_s$ if and only if $j_r > j_s$. Hence
   $$
   N_{\mathcal{P}_0}(\tau) - N_{\mathcal{P}_0}(\sigma) = 0.
   $$

2. **Pairs with one exterior position ($\mathcal{P}_{\mathrm{ext}}$).**
   - For each $r \in \{1, \dots, p-1\}$, the pair of positions $\{(r, p), (r, q)\}$ is contained in $\mathcal{P}_{\mathrm{ext}}$. Because $k_r = j_r$, $k_p = j_q$, and $k_q = j_p$, the condition $k_r > k_p$ holds if and only if $j_r > j_q$, and $k_r > k_q$ holds if and only if $j_r > j_p$. Thus the number of inversions among $\{(r, p), (r, q)\}$ is identical in $\tau$ and $\sigma$.
   - Similarly, for each $s \in \{q+1, \dots, m\}$, the pair of positions $\{(p, s), (q, s)\}$ is contained in $\mathcal{P}_{\mathrm{ext}}$, and $k_p > k_s \iff j_q > j_s$ while $k_q > k_s \iff j_p > j_s$. Thus the number of inversions among $\{(p, s), (q, s)\}$ is identical in $\tau$ and $\sigma$.

   Summing over all $r < p$ and $s > q$ gives
   $$
   N_{\mathcal{P}_{\mathrm{ext}}}(\tau) - N_{\mathcal{P}_{\mathrm{ext}}}(\sigma) = 0.
   $$

3. **Pairs with one intermediate position ($\mathcal{P}_{\mathrm{mid}}$).** Group $\mathcal{P}_{\mathrm{mid}}$ by each intermediate index $t \in \{p+1, \dots, q-1\}$, pairing $(p, t)$ and $(t, q)$. For $\pi \in \{\sigma, \tau\}$, let $c_\pi(t) := |\{(r, s) \in \{(p, t), (t, q)\} : \pi_r > \pi_s\}| \in \{0, 1, 2\}$. Because $j_p, j_q, j_t$ are pairwise distinct integers and $k_t = j_t$:
   - If $j_p < j_t < j_q$, then $c_\sigma(t) = 0$ (since $j_p < j_t$ and $j_t < j_q$) and $c_\tau(t) = 2$ (since $k_p = j_q > j_t = k_t$ and $k_t = j_t > j_p = k_q$), so $c_\tau(t) - c_\sigma(t) = 2$.
   - If $j_q < j_t < j_p$, then $c_\sigma(t) = 2$ and $c_\tau(t) = 0$, so $c_\tau(t) - c_\sigma(t) = -2$.
   - If $j_t < \min(j_p, j_q)$, then $j_p > j_t$, $j_t < j_q$, $k_p > k_t$, and $k_t < k_q$, so $c_\sigma(t) = 1$ and $c_\tau(t) = 1$, giving $c_\tau(t) - c_\sigma(t) = 0$.
   - If $j_t > \max(j_p, j_q)$, then $j_p < j_t$, $j_t > j_q$, $k_p < k_t$, and $k_t > k_q$, so $c_\sigma(t) = 1$ and $c_\tau(t) = 1$, giving $c_\tau(t) - c_\sigma(t) = 0$.

   In every case, $c_\tau(t) - c_\sigma(t) \in \{-2, 0, 2\}$ is an even integer. Summing over all $t \in \{p+1, \dots, q-1\}$ (taking $0$ if $q = p + 1$), there exists an integer $M \in \mathbb{Z}$ such that
   $$
   N_{\mathcal{P}_{\mathrm{mid}}}(\tau) - N_{\mathcal{P}_{\mathrm{mid}}}(\sigma) = 2M.
   $$

4. **The swapped pair ($\mathcal{P}_{p,q}$).** Because $j_p \neq j_q$, either $j_p < j_q$ (so $N_{\mathcal{P}_{p,q}}(\sigma) = 0$ and $N_{\mathcal{P}_{p,q}}(\tau) = 1$, giving difference $+1$) or $j_p > j_q$ (so $N_{\mathcal{P}_{p,q}}(\sigma) = 1$ and $N_{\mathcal{P}_{p,q}}(\tau) = 0$, giving difference $-1$). Thus
   $$
   N_{\mathcal{P}_{p,q}}(\tau) - N_{\mathcal{P}_{p,q}}(\sigma) = \pm 1.
   $$

Combining the four contributions yields
$$
N(\tau) - N(\sigma) = 2M \pm 1,
$$
which is an odd integer. Therefore,
$$
\operatorname{sign}(\tau) = (-1)^{N(\tau)} = (-1)^{N(\sigma) + 2M \pm 1} = (-1)^{N(\sigma)} (-1)^{2M \pm 1} = -\operatorname{sign}(\sigma).
$$
$$
\textbf{Q.E.D.}
$$