---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]] with additive identity $0_{\mathbb{F}}$, let $V$ and $W$ be finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product spaces]] over $\mathbb{F}$ with additive identities $0_V \in V$ and $0_W \in W$, inner products $\langle \cdot, \cdot \rangle_V$ and $\langle \cdot, \cdot \rangle_W$, and induced norms $\|\cdot\|_V$ and $\|\cdot\|_W$, and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. Suppose the positive singular values of $T$ are $s_1 \ge \dots \ge s_m > 0$ (where $m := \dim \operatorname{range} T \ge 0$), and suppose $(e_1, \dots, e_m)$ is an orthonormal list in $V$ and $(f_1, \dots, f_m)$ is an orthonormal list in $W$ such that
$$
Tv = \sum_{k=1}^m s_k \langle v, e_k \rangle_V f_k \qquad (\forall v \in V).
$$
Taking $V = \mathbb{F}^2$ and $W = \mathbb{F}^2$ with the [[Proof of Algebraic Properties of Fn|Euclidean inner product]], standard orthonormal basis $(u_1, u_2)$, and $T(z_1, z_2) := (2 z_1, 0_{\mathbb{F}})$—which has $m = 1$, positive singular value $s_1 = 2$, $e_1 = u_1$, $f_1 = u_1$, adjoint $T^*(w_1, w_2) = (2 w_1, 0_{\mathbb{F}})$, pseudoinverse $T^\dagger(w_1, w_2) = (\frac{1}{2} w_1, 0_{\mathbb{F}})$, and $(T^*)^\dagger(v_1, v_2) = (\frac{1}{2} v_1, 0_{\mathbb{F}}) = (T^\dagger)^*(v_1, v_2)$—supplies an explicit non-degenerate **Non-Vacuity Witness** satisfying all hypotheses simultaneously.

---
### Boundary Case ($m = 0$, i.e., $T = 0_{\mathcal{L}(V, W)}$)
If $m = 0$, then $T = 0_{\mathcal{L}(V, W)}$, so $T^* = 0_{\mathcal{L}(W, V)}$ and [[Proof of Algebraic Properties of the Pseudoinverse|$T^\dagger = 0_{\mathcal{L}(W, V)}$]]. Both formulas below reduce to empty sums equal to $0_{\mathcal{L}(W, V)}$, and $(T^*)^\dagger = (0_{\mathcal{L}(W, V)})^\dagger = 0_{\mathcal{L}(V, W)} = (0_{\mathcal{L}(W, V)})^* = (T^\dagger)^*$. Assume henceforth that $m \ge 1$.

---
### Part 1: Singular Value Decomposition of the Adjoint $T^*$
For every $v \in V$ and every $w \in W$, linearity in the first slot and conjugate-linearity in the second slot of $\langle \cdot, \cdot \rangle_W$ give:
$$
\langle Tv, w \rangle_W = \left\langle \sum_{k=1}^m s_k \langle v, e_k \rangle_V f_k, \, w \right\rangle_W = \sum_{k=1}^m s_k \langle v, e_k \rangle_V \langle f_k, w \rangle_W.
$$
Because each $s_k$ is a positive real number ($\overline{s_k} = s_k$), conjugate symmetry of $\langle \cdot, \cdot \rangle_W$ and linearity in the first slot together with conjugate-linearity in the second slot of $\langle \cdot, \cdot \rangle_V$ yield:
$$
\langle Tv, w \rangle_W = \sum_{k=1}^m \langle v, s_k \overline{\langle f_k, w \rangle_W} e_k \rangle_V = \left\langle v, \, \sum_{k=1}^m s_k \langle w, f_k \rangle_W e_k \right\rangle_V.
$$
Because the [[Proof of Linearity of the Adjoint Map|adjoint]] $T^* \in \mathcal{L}(W, V)$ is uniquely characterized by the identity $\langle Tv, w \rangle_W = \langle v, T^* w \rangle_V$ for all $v \in V$ and $w \in W$, it follows that:
$$
\begin{gather}
T^* w = \sum_{k=1}^m s_k \langle w, f_k \rangle_W e_k \qquad (\forall w \in W). \tag{1}
\end{gather}
$$

---
### Part 2: Singular Value Decomposition of the Pseudoinverse $T^\dagger$
Fix $w \in W$ and define:
$$
\begin{gather}
v := \sum_{k=1}^m \frac{\langle w, f_k \rangle_W}{s_k} e_k \in V. \tag{2}
\end{gather}
$$
By [[Proof of Fundamental Subspace Bases and Uniqueness of Singular Values from an SVD|the fundamental subspace bases from an SVD]], $(e_1, \dots, e_m)$ is an orthonormal basis of $(\operatorname{null} T)^\perp$ and $(f_1, \dots, f_m)$ is an orthonormal basis of $\operatorname{range} T$. In particular, step 2 implies $v \in \operatorname{span}(e_1, \dots, e_m) = (\operatorname{null} T)^\perp$.

Applying $T$ to $v$ and using the SVD expansion of $T$ together with the orthonormality relation $\langle e_k, e_j \rangle_V = \delta_{kj}$ yields:
$$
Tv = \sum_{j=1}^m s_j \left\langle \sum_{k=1}^m \frac{\langle w, f_k \rangle_W}{s_k} e_k, \, e_j \right\rangle_V f_j = \sum_{j=1}^m s_j \left( \sum_{k=1}^m \frac{\langle w, f_k \rangle_W}{s_k} \langle e_k, e_j \rangle_V \right) f_j = \sum_{j=1}^m \langle w, f_j \rangle_W f_j.
$$
Because $\operatorname{range} T$ is a finite-dimensional subspace of $W$ with orthonormal basis $(f_1, \dots, f_m)$, [[Proof of Algebraic and Metric Properties of Orthogonal Projections|the orthogonal projection formula]] gives $P_{\operatorname{range} T} w = \sum_{j=1}^m \langle w, f_j \rangle_W f_j$, so:
$$
Tv = P_{\operatorname{range} T} w.
$$
The restriction [[Proof of Bijective Restriction of a Linear Map to the Orthogonal Complement of Its Null Space|$T|_{(\operatorname{null} T)^\perp} : (\operatorname{null} T)^\perp \to \operatorname{range} T$ is invertible]]. Since $v \in (\operatorname{null} T)^\perp$ satisfies $T|_{(\operatorname{null} T)^\perp} v = P_{\operatorname{range} T} w$, applying $(T|_{(\operatorname{null} T)^\perp})^{-1}$ and invoking the [[Proof of Algebraic Properties of the Pseudoinverse|definition of the pseudoinverse]] $T^\dagger \in \mathcal{L}(W, V)$ yields:
$$
\begin{gather}
T^\dagger w = (T|_{(\operatorname{null} T)^\perp})^{-1}(P_{\operatorname{range} T} w) = v = \sum_{k=1}^m \frac{\langle w, f_k \rangle_W}{s_k} e_k \qquad (\forall w \in W). \tag{3}
\end{gather}
$$

---
### Part 3: Commutation of Adjoint and Pseudoinverse: $(T^*)^\dagger = (T^\dagger)^*$
In step 1, $T^* \in \mathcal{L}(W, V)$ is expressed as $T^* w = \sum_{k=1}^m s_k \langle w, f_k \rangle_W e_k$, where $s_1 \ge \dots \ge s_m > 0$, $(f_1, \dots, f_m)$ is an orthonormal list in $W$, and $(e_1, \dots, e_m)$ is an orthonormal list in $V$. By [[Proof of Fundamental Subspace Bases and Uniqueness of Singular Values from an SVD|the uniqueness of singular values from an SVD]] applied to $T^*$, the scalars $s_1, \dots, s_m$ are the positive singular values of $T^*$. Applying Part 2 (step 3) to $T^*$ with the roles of $(e_1, \dots, e_m)$ and $(f_1, \dots, f_m)$ interchanged therefore gives:
$$
\begin{gather}
(T^*)^\dagger v = \sum_{k=1}^m \frac{\langle v, e_k \rangle_V}{s_k} f_k \qquad (\forall v \in V). \tag{4}
\end{gather}
$$
On the other hand, for every $w \in W$ and $v \in V$, step 3 and the reality of $s_k^{-1} > 0$ yield:
$$
\langle T^\dagger w, v \rangle_V = \left\langle \sum_{k=1}^m \frac{\langle w, f_k \rangle_W}{s_k} e_k, \, v \right\rangle_V = \sum_{k=1}^m \frac{\langle w, f_k \rangle_W}{s_k} \langle e_k, v \rangle_V = \left\langle w, \, \sum_{k=1}^m \frac{\langle v, e_k \rangle_V}{s_k} f_k \right\rangle_W.
$$
By the [[Proof of Linearity of the Adjoint Map|uniqueness of the adjoint]] $(T^\dagger)^* \in \mathcal{L}(V, W)$, it follows that:
$$
(T^\dagger)^* v = \sum_{k=1}^m \frac{\langle v, e_k \rangle_V}{s_k} f_k \qquad (\forall v \in V).
$$
Comparing this identity with step 4 for every $v \in V$ establishes $(T^*)^\dagger = (T^\dagger)^*$.
$$\textbf{Q.E.D.}$$