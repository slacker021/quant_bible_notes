---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], noting that $\operatorname{char}(\mathbb{F}) \neq 2$ (so $2$ is invertible in $\mathbb{F}$). Let $V$ be a [[Chapter 3 - Dimension|finite-dimensional]] nonzero vector space over $\mathbb{F}$, let $m \ge 1$ be a positive integer, and let $\beta \in V^{(m)}$ be an [[Chapter 2 - Alternating Multilinear Forms|$m$-linear form]] on $V$. For each $\pi = (\pi_1, \dots, \pi_m) \in \operatorname{perm}_m$ and $v_1, \dots, v_m \in V$, define
$$
\operatorname{Alt}(\beta)(v_1, \dots, v_m) := \sum_{\pi \in \operatorname{perm}_m} \operatorname{sign}(\pi)\,\beta(v_{\pi_1}, \dots, v_{\pi_m}), \qquad \operatorname{Sym}(\beta)(v_1, \dots, v_m) := \sum_{\pi \in \operatorname{perm}_m} \beta(v_{\pi_1}, \dots, v_{\pi_m}).
$$

Taking $V = \mathbb{F}^2$ with standard basis $(e_1, e_2)$, [[Chapter 6 - Duality|dual basis]] $(\varphi_1, \varphi_2)$, $m = 2$, and $\beta_0(v_1, v_2) := \varphi_1(v_1)\varphi_2(v_2) \in (\mathbb{F}^2)^{(2)}$ supplies an explicit **Non-Vacuity Witness**: $\operatorname{Alt}(\beta_0)(e_1, e_2) = 1 \neq 0$ with $\operatorname{Alt}(\beta_0)(v, v) = 0$ for all $v \in \mathbb{F}^2$, while $\operatorname{Sym}(\beta_0)(e_1, e_2) = 1 = \operatorname{Sym}(\beta_0)(e_2, e_1)$.

---
### Multilinearity of $\operatorname{Alt}(\beta)$ and $\operatorname{Sym}(\beta)$
Fix $k \in \{1, \dots, m\}$ and vectors $u_1, \dots, u_{k-1}, u_{k+1}, \dots, u_m \in V$. For each $\pi = (\pi_1, \dots, \pi_m) \in \operatorname{perm}_m$, there is a unique index $r_\pi \in \{1, \dots, m\}$ such that $\pi_{r_\pi} = k$. When the $k$-th argument $v_k \in V$ varies while $v_j = u_j$ for all $j \neq k$, the function $v_k \mapsto \beta(v_{\pi_1}, \dots, v_{\pi_m})$ holds $u_{\pi_s}$ fixed in every slot $s \neq r_\pi$ and places $v_k$ in slot $r_\pi$. Because $\beta \in V^{(m)}$, this function is a linear functional on $V$. Since a [[Chapter 1 - Vector Space of Linear Maps|finite linear combination of linear functionals on $V$]] is again a linear functional on $V$, both
$$
v_k \mapsto \operatorname{Alt}(\beta)(u_1, \dots, u_{k-1}, v_k, u_{k+1}, \dots, u_m) \qquad \text{and} \qquad v_k \mapsto \operatorname{Sym}(\beta)(u_1, \dots, u_{k-1}, v_k, u_{k+1}, \dots, u_m)
$$
are linear functionals on $V$. Hence $\operatorname{Alt}(\beta) \in V^{(m)}$ and $\operatorname{Sym}(\beta) \in V^{(m)}$.

---
### Alternating Property of $\operatorname{Alt}(\beta)$
Suppose $v_1, \dots, v_m \in V$ satisfy $v_a = v_b$ for two distinct indices $a, b \in \{1, \dots, m\}$ with $a < b$ (if $m = 1$, no two distinct indices exist in $\{1\}$, so the alternating condition holds vacuously). Define $\tau : \operatorname{perm}_m \to \operatorname{perm}_m$ as follows: for $\pi = (\pi_1, \dots, \pi_m) \in \operatorname{perm}_m$, let $r, s \in \{1, \dots, m\}$ be the unique indices with $\pi_r = a$ and $\pi_s = b$, and let $\tau(\pi)$ be obtained from $\pi$ by swapping the entries at positions $r$ and $s$ (equivalently, $\tau(\pi)_r = b$, $\tau(\pi)_s = a$, and $\tau(\pi)_t = \pi_t$ for $t \notin \{r, s\}$).

Then $\tau$ satisfies three properties:
1. $\tau(\tau(\pi)) = \pi$ for every $\pi \in \operatorname{perm}_m$, so $\tau$ is a bijection on $\operatorname{perm}_m$.
2. Because $\tau(\pi)$ is obtained from $\pi$ by swapping two entries in distinct positions $r$ and $s$, [[Chapter 2 - Alternating Multilinear Forms|$\operatorname{sign}(\tau(\pi)) = -\operatorname{sign}(\pi)$]].
3. Because $v_a = v_b$, $v_{\tau(\pi)_r} = v_b = v_a = v_{\pi_r}$, $v_{\tau(\pi)_s} = v_a = v_b = v_{\pi_s}$, and $v_{\tau(\pi)_t} = v_{\pi_t}$ for all $t \notin \{r, s\}$, whence $\beta(v_{\tau(\pi)_1}, \dots, v_{\tau(\pi)_m}) = \beta(v_{\pi_1}, \dots, v_{\pi_m})$.

Reindexing the finite sum over $\operatorname{perm}_m$ by the bijection $\pi \mapsto \tau(\pi)$ gives
$$
\begin{aligned}
\operatorname{Alt}(\beta)(v_1, \dots, v_m) &= \sum_{\pi \in \operatorname{perm}_m} \operatorname{sign}(\tau(\pi))\,\beta(v_{\tau(\pi)_1}, \dots, v_{\tau(\pi)_m}) \\
&= -\sum_{\pi \in \operatorname{perm}_m} \operatorname{sign}(\pi)\,\beta(v_{\pi_1}, \dots, v_{\pi_m}) = -\operatorname{Alt}(\beta)(v_1, \dots, v_m).
\end{aligned} \tag{1}
$$
Adding $\operatorname{Alt}(\beta)(v_1, \dots, v_m)$ to both sides of step 1 yields $2\operatorname{Alt}(\beta)(v_1, \dots, v_m) = 0$. Because $\operatorname{char}(\mathbb{F}) \neq 2$, multiplying by $\frac{1}{2}$ gives $\operatorname{Alt}(\beta)(v_1, \dots, v_m) = 0$. Therefore $\operatorname{Alt}(\beta) \in V^{(m)}_{\mathrm{alt}}$.

---
### Action of $\operatorname{Alt}$ on $V^{(m)}_{\mathrm{alt}}$
Now suppose $\alpha \in V^{(m)}_{\mathrm{alt}}$ and let $v_1, \dots, v_m \in V$. By [[Proof of Permutation Equivariance of Alternating Multilinear Forms|permutation equivariance of alternating multilinear forms]], $\alpha(v_{\pi_1}, \dots, v_{\pi_m}) = \operatorname{sign}(\pi)\,\alpha(v_1, \dots, v_m)$ for every $\pi \in \operatorname{perm}_m$. Because $(\operatorname{sign}(\pi))^2 = (\pm 1)^2 = 1$ and $|\operatorname{perm}_m| = m!$,
$$
\operatorname{Alt}(\alpha)(v_1, \dots, v_m) = \sum_{\pi \in \operatorname{perm}_m} (\operatorname{sign}(\pi))^2\,\alpha(v_1, \dots, v_m) = \sum_{\pi \in \operatorname{perm}_m} \alpha(v_1, \dots, v_m) = m!\,\alpha(v_1, \dots, v_m).
$$
Since $v_1, \dots, v_m \in V$ were arbitrary, $\operatorname{Alt}(\alpha) = m!\,\alpha$.

---
### Permutation Invariance of $\operatorname{Sym}(\beta)$
Let $v_1, \dots, v_m \in V$ and let $\sigma = (\sigma_1, \dots, \sigma_m) \in \operatorname{perm}_m$. Set $w_r := v_{\sigma_r}$ for $r \in \{1, \dots, m\}$, so that
$$
\operatorname{Sym}(\beta)(v_{\sigma_1}, \dots, v_{\sigma_m}) = \operatorname{Sym}(\beta)(w_1, \dots, w_m) = \sum_{\pi \in \operatorname{perm}_m} \beta(w_{\pi_1}, \dots, w_{\pi_m}) = \sum_{\pi \in \operatorname{perm}_m} \beta(v_{\sigma_{\pi_1}}, \dots, v_{\sigma_{\pi_m}}). \tag{2}
$$
Define $\Phi_\sigma : \operatorname{perm}_m \to \operatorname{perm}_m$ by $\Phi_\sigma(\pi) := (\sigma_{\pi_1}, \dots, \sigma_{\pi_m})$. Because $\pi$ and $\sigma$ each contain every integer in $\{1, \dots, m\}$ exactly once, $\Phi_\sigma(\pi)$ also contains every integer in $\{1, \dots, m\}$ exactly once, so $\Phi_\sigma(\pi) \in \operatorname{perm}_m$. Moreover, if $\Phi_\sigma(\pi) = \Phi_\sigma(\pi')$, then $\sigma_{\pi_r} = \sigma_{\pi'_r}$ for all $r \in \{1, \dots, m\}$; since the entries of $\sigma$ are pairwise distinct, this forces $\pi_r = \pi'_r$ for all $r \in \{1, \dots, m\}$, so $\pi = \pi'$. Thus $\Phi_\sigma$ is an injective map from the finite set $\operatorname{perm}_m$ to itself, hence a bijection. Reindexing step 2 by $\rho = \Phi_\sigma(\pi)$ yields
$$
\operatorname{Sym}(\beta)(v_{\sigma_1}, \dots, v_{\sigma_m}) = \sum_{\rho \in \operatorname{perm}_m} \beta(v_{\rho_1}, \dots, v_{\rho_m}) = \operatorname{Sym}(\beta)(v_1, \dots, v_m).
$$

$$
\textbf{Q.E.D.}
$$
