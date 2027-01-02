---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ and $W$ be [[Chapter 3 - Dimension|finite-dimensional]] nonzero vector spaces over $\mathbb{F}$, let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]], and let $S \in \mathcal{L}(W, V)$ be an [[Chapter 4 - Invertibility and Isomorphisms|invertible linear map]]. Because $S : W \to V$ is an isomorphism, $n := \dim W = \dim V \ge 1$ and $S^{-1} \in \mathcal{L}(V, W)$ exists, so $S^{-1} T S \in \mathcal{L}(W)$ is a well-defined linear operator on $W$ (without assuming $W = V$).

Taking $W = \mathbb{F}^2$, $V = \mathcal{P}_1(\mathbb{F})$, $S(a, b) := a + bx$ (invertible with $S^{-1}(a + bx) = (a, b)$), and $T(p) := p' + 2p$ on $\mathcal{P}_1(\mathbb{F})$ supplies an explicit **Non-Vacuity Witness**: $W \neq V$, $(S^{-1}TS)(a, b) = (2a + b, 2b)$, and $\det(S^{-1}TS) = 4 = \det T$.

---
### Pullback of Alternating Top-Degree Forms
Let $\tau \in W^{(n)}_{\mathrm{alt}}$ be an arbitrary [[Chapter 2 - Alternating Multilinear Forms|alternating multilinear form]] of degree $n$ on $W$. Define $\alpha : V^n \to \mathbb{F}$ by
$$
\alpha(v_1, \dots, v_n) := \tau(S^{-1}v_1, \dots, S^{-1}v_n) \qquad (v_1, \dots, v_n \in V). \tag{1}
$$
To verify that $\alpha \in V^{(n)}_{\mathrm{alt}}$, fix $k \in \{1, \dots, n\}$, $u_1, \dots, u_{k-1}, u_{k+1}, \dots, u_n \in V$, $v, v' \in V$, and $c \in \mathbb{F}$. By linearity of $S^{-1}$ and $k$-th slot linearity of $\tau$,
$$
\begin{aligned}
\alpha(u_1, \dots, u_{k-1}, cv + v', u_{k+1}, \dots, u_n)
&= \tau(S^{-1}u_1, \dots, cS^{-1}v + S^{-1}v', \dots, S^{-1}u_n) \\
&= c\,\tau(S^{-1}u_1, \dots, S^{-1}v, \dots, S^{-1}u_n) + \tau(S^{-1}u_1, \dots, S^{-1}v', \dots, S^{-1}u_n) \\
&= c\,\alpha(u_1, \dots, u_{k-1}, v, u_{k+1}, \dots, u_n) + \alpha(u_1, \dots, u_{k-1}, v', u_{k+1}, \dots, u_n),
\end{aligned}
$$
so $\alpha \in V^{(n)}$. Moreover, if $v_j = v_k$ for some distinct $j, k \in \{1, \dots, n\}$, then $S^{-1}v_j = S^{-1}v_k$, whence $\alpha(v_1, \dots, v_n) = \tau(S^{-1}v_1, \dots, S^{-1}v_n) = 0$ because $\tau \in W^{(n)}_{\mathrm{alt}}$. Thus $\alpha \in V^{(n)}_{\mathrm{alt}}$.

---
### Equality of Operator Determinants
For any $w_1, \dots, w_n \in W$, applying the [[Chapter 3 - Determinants|definition of the pullback]] $\tau_{S^{-1}TS}$, step 1, the definition of $\alpha_T$, the defining relation $\alpha_T = (\det T)\alpha$ of $\det T$, and $S^{-1}(Sw_k) = w_k$ ($1 \le k \le n$) yields
$$
\begin{aligned}
\tau_{S^{-1}TS}(w_1, \dots, w_n)
&= \tau(S^{-1}TSw_1, \dots, S^{-1}TSw_n) \\
&= \alpha(TSw_1, \dots, TSw_n) \\
&= \alpha_T(Sw_1, \dots, Sw_n) \\
&= (\det T)\,\alpha(Sw_1, \dots, Sw_n) \\
&= (\det T)\,\tau(S^{-1}Sw_1, \dots, S^{-1}Sw_n) \\
&= (\det T)\,\tau(w_1, \dots, w_n).
\end{aligned}
$$
Hence $\tau_{S^{-1}TS} = (\det T)\tau$ for every $\tau \in W^{(n)}_{\mathrm{alt}}$. Because [[Proof of One-Dimensionality of Top-Degree Alternating Forms|the space of top-degree alternating forms is one-dimensional]], $\dim W^{(n)}_{\mathrm{alt}} = 1$, so a nonzero $\tau \in W^{(n)}_{\mathrm{alt}}$ exists; thus the unique scalar characterizing $S^{-1}TS$ in the [[Chapter 3 - Determinants|definition of the operator determinant]] is $\det(S^{-1}TS) = \det T$.

$$
\textbf{Q.E.D.}
$$
