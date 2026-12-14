---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ and $W$ be finite-dimensional inner product spaces over $\mathbb{F}$ with additive identities $0_V \in V$ and $0_W \in W$, inner products $\langle \cdot, \cdot \rangle_V$ and $\langle \cdot, \cdot \rangle_W$ (written $\langle \cdot, \cdot \rangle$ when unambiguous), and [[Chapter 1 - Inner Products and Norms|induced norms]] $\|\cdot\|$, and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. Recall that $T$ preserves orthogonality if $\langle Tu, Tv \rangle = 0$ for all $u, v \in V$ satisfying $\langle u, v \rangle = 0$. Taking $V = W = \mathbb{R}^2$ with the Euclidean inner product and $T(x_1, x_2) := 3(x_1, -x_2) = 3S(x_1, x_2)$, where $S(x_1, x_2) := (x_1, -x_2)$ is an isometry, gives a map that is a nonzero scalar multiple of an isometry and satisfies $\langle Tu, Tv \rangle = 9\langle u, v \rangle = 0$ whenever $\langle u, v \rangle = 0$, supplying an explicit **Non-Vacuity Witness** satisfying all hypotheses.

---
### Sufficiency: Scalar Multiples of Isometries Preserve Orthogonality
Suppose there exist $c \in \mathbb{F}$ and an isometry $S \in \mathcal{L}(V, W)$ such that $T = cS$. By the [[Proof of Equivalent Characterizations of Isometries|characterization of isometries]], $\langle Su, Sv \rangle = \langle u, v \rangle$ for all $u, v \in V$. Consequently, for all $u, v \in V$ satisfying $\langle u, v \rangle = 0$, sesquilinearity of the inner product yields:
$$
\langle Tu, Tv \rangle = \langle cSu, cSv \rangle = c\overline{c} \langle Su, Sv \rangle = |c|^2 \langle u, v \rangle = 0.
$$
Thus $T$ preserves orthogonality.

---
### Necessity: Orthogonality-Preserving Maps as Scalar Multiples of Isometries
Suppose $T \in \mathcal{L}(V, W)$ preserves orthogonality. Note that if $T = 0_{\mathcal{L}(V, W)}$ and $\dim V \le \dim W$, then mapping an orthonormal basis of $V$ to an orthonormal list of length $\dim V$ in $W$ produces an [[Proof of Equivalent Characterizations of Isometries|isometry]] $S \in \mathcal{L}(V, W)$ such that $T = 0 \cdot S$; if $\dim V > \dim W$, no isometry exists in $\mathcal{L}(V, W)$ because every isometry is injective, so $T = 0_{\mathcal{L}(V, W)}$ is the sole orthogonality-preserving map and is not a scalar multiple of an isometry. Assuming $\dim V \le \dim W$ (or $T \neq 0_{\mathcal{L}(V, W)}$, which forces $\dim V \le \dim W$ below), the argument proceeds by cases on $n := \dim V$.

1. **Zero-Dimensional Case ($n = 0$):** Here $V = \{0_V\}$ and $T = 0_{\mathcal{L}(\{0_V\}, W)} = 0 \cdot S$ for the unique isometry $S = 0_{\mathcal{L}(\{0_V\}, W)}$.

2. **One-Dimensional Case ($n = 1$):** By the [[Proof of Existence of an Orthonormal Basis in Finite-Dimensional Spaces|existence of orthonormal bases in finite-dimensional spaces]], $V$ admits an orthonormal basis $(e_1)$. Set $c := \|Te_1\| \ge 0$. If $c = 0$, then $Te_1 = 0_W$, so $T = 0_{\mathcal{L}(V, W)}$ (and if $\dim W \ge 1$, any unit vector $w_1 \in W$ defines an isometry $S \in \mathcal{L}(V, W)$ via $Se_1 = w_1$, giving $T = 0 \cdot S$). If $c > 0$, define $S := c^{-1} T \in \mathcal{L}(V, W)$. Then $\|Se_1\| = c^{-1} \|Te_1\| = 1$, so $(Se_1)$ is an orthonormal list in $W$. By the [[Proof of Equivalent Characterizations of Isometries|characterization of isometries]], $S$ is an isometry, and $T = cS$.

3. **Higher-Dimensional Case ($n \ge 2$):** By the [[Proof of Existence of an Orthonormal Basis in Finite-Dimensional Spaces|existence of orthonormal bases in finite-dimensional spaces]], $V$ admits an orthonormal basis $(e_1, \dots, e_n)$. For all $j, k \in \{1, \dots, n\}$ with $j \neq k$, orthonormality gives $\langle e_j, e_k \rangle = 0$, so orthogonality preservation of $T$ implies:
$$
\begin{gather}
\langle Te_j, Te_k \rangle = 0 \qquad \forall j, k \in \{1, \dots, n\} \text{ with } j \neq k. \tag{1}
\end{gather}
$$
   Furthermore, for any distinct $j, k \in \{1, \dots, n\}$,
$$
\langle e_j + e_k, e_j - e_k \rangle = \|e_j\|^2 - \langle e_j, e_k \rangle + \langle e_k, e_j \rangle - \|e_k\|^2 = 1 - 0 + 0 - 1 = 0.
$$
   Because $T$ preserves orthogonality, $\langle T(e_j + e_k), T(e_j - e_k) \rangle = 0$. Expanding by linearity of $T$, sesquilinearity of the inner product, and step 1 yields:
$$
0 = \langle Te_j + Te_k, Te_j - Te_k \rangle = \|Te_j\|^2 - \langle Te_j, Te_k \rangle + \langle Te_k, Te_j \rangle - \|Te_k\|^2 = \|Te_j\|^2 - \|Te_k\|^2.
$$
   Hence $\|Te_j\| = \|Te_k\|$ for all $j, k \in \{1, \dots, n\}$. Set $c := \|Te_1\| \ge 0$, so $\|Te_k\| = c$ for every $k \in \{1, \dots, n\}$.
   - If $c = 0$, then $Te_k = 0_W$ for every $k \in \{1, \dots, n\}$, so $T = 0_{\mathcal{L}(V, W)}$.
   - If $c > 0$, define $S := c^{-1} T \in \mathcal{L}(V, W)$. By step 1 and $\|Te_k\| = c$, for all $j, k \in \{1, \dots, n\}$:
$$
\langle Se_j, Se_k \rangle = c^{-2} \langle Te_j, Te_k \rangle = \begin{cases} c^{-2} \|Te_j\|^2 = 1 & \text{if } j = k, \\ 0 & \text{if } j \neq k. \end{cases}
$$
     Thus $(Se_1, \dots, Se_n)$ is an orthonormal list in $W$, which also forces $n \le \dim W$ by the [[Proof of Linear Independence of Orthonormal Lists|linear independence of orthonormal lists]]. By the [[Proof of Equivalent Characterizations of Isometries|characterization of isometries]], $S$ is an isometry, and $T = cS$.
$$\textbf{Q.E.D.}$$