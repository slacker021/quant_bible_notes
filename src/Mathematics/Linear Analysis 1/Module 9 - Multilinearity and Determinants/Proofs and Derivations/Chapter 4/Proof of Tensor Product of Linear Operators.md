---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]], and let $V$ and $W$ be [[Chapter 3 - Dimension|finite-dimensional]] nonzero vector spaces over $\mathbb{F}$ with $m := \dim V \ge 1$ and $n := \dim W \ge 1$. Let $S, S_1, S_2 \in \mathcal{L}(V)$ and $T, T_1, T_2 \in \mathcal{L}(W)$ be [[Chapter 1 - Vector Space of Linear Maps|linear operators]]. For the adjoint identity, assume further that $V$ and $W$ are equipped with [[Chapter 1 - Inner Products and Norms|inner products]] $\langle \cdot, \cdot \rangle$ and that $V \otimes W$ is equipped with the [[Proof of Existence and Uniqueness of the Tensor-Product Inner Product|unique tensor-product inner product]] satisfying $\langle v \otimes w, u \otimes x \rangle = \langle v, u \rangle \langle w, x \rangle$.

Taking $V = W = \mathbb{C}^2$ with the standard inner product, $S(z_1, z_2) := (iz_1, 2z_2)$, and $T(w_1, w_2) := (3w_1 + w_2, w_2)$ supplies an explicit **Non-Vacuity Witness**: $S$ and $T$ are invertible with $S^{-1}(z_1, z_2) = (-iz_1, \frac{1}{2}z_2)$ and $T^{-1}(w_1, w_2) = (\frac{1}{3}(w_1 - w_2), w_2)$, $(S \otimes T)^{-1} = S^{-1} \otimes T^{-1}$, and $(S \otimes T)^* = S^* \otimes T^*$ where $S^*(z_1, z_2) = (-iz_1, 2z_2)$ and $T^*(w_1, w_2) = (3w_1, w_1 + w_2)$.

---
### Part (a): Existence and Uniqueness of $S \otimes T$
Define $\Gamma : V \times W \to V \otimes W$ by
$$
\Gamma(v, w) := (Sv) \otimes (Tw) \qquad (v \in V,\; w \in W). \tag{1}
$$
Verify that $\Gamma$ is bilinear using the linearity of $S$ and $T$ and the [[Chapter 4 - Tensor Products|bilinearity of the tensor product]]:
- For $v_1, v_2 \in V$, $\lambda \in \mathbb{F}$, and $w \in W$,
  $$
  \Gamma(v_1 + \lambda v_2, w) = \bigl(S(v_1 + \lambda v_2)\bigr) \otimes (Tw) = (Sv_1 + \lambda Sv_2) \otimes (Tw) = (Sv_1) \otimes (Tw) + \lambda \bigl((Sv_2) \otimes (Tw)\bigr) = \Gamma(v_1, w) + \lambda \Gamma(v_2, w).
  $$
- For $v \in V$, $w_1, w_2 \in W$, and $\lambda \in \mathbb{F}$,
  $$
  \Gamma(v, w_1 + \lambda w_2) = (Sv) \otimes \bigl(T(w_1 + \lambda w_2)\bigr) = (Sv) \otimes (Tw_1 + \lambda Tw_2) = (Sv) \otimes (Tw_1) + \lambda \bigl((Sv) \otimes (Tw_2)\bigr) = \Gamma(v, w_1) + \lambda \Gamma(v, w_2).
  $$

By the [[Chapter 4 - Tensor Products|universal property of the tensor product]], there exists a unique linear operator $S \otimes T := \widehat{\Gamma} \in \mathcal{L}(V \otimes W)$ such that
$$
(S \otimes T)(v \otimes w) = (Sv) \otimes (Tw) \qquad (v \in V,\; w \in W). \tag{2}
$$

---
### Part (b): Multiplicativity Under Composition
Both $(S_1 \otimes T_1)(S_2 \otimes T_2)$ and $(S_1 S_2) \otimes (T_1 T_2)$ belong to $\mathcal{L}(V \otimes W)$. For all $v \in V$ and $w \in W$, repeated application of step 2 yields
$$
\bigl((S_1 \otimes T_1)(S_2 \otimes T_2)\bigr)(v \otimes w) = (S_1 \otimes T_1)\bigl((S_2 v) \otimes (T_2 w)\bigr) = (S_1 S_2 v) \otimes (T_1 T_2 w) = \bigl((S_1 S_2) \otimes (T_1 T_2)\bigr)(v \otimes w).
$$
By the uniqueness clause of Part (a) applied to the operator pair $(S_1 S_2, T_1 T_2)$,
$$
(S_1 \otimes T_1)(S_2 \otimes T_2) = (S_1 S_2) \otimes (T_1 T_2). \tag{3}
$$

---
### Part (c): Invertibility Characterization
First observe that $I_{V \otimes W}(v \otimes w) = v \otimes w = (I_V v) \otimes (I_W w)$ for all $v \in V$ and $w \in W$, so uniqueness in Part (a) gives $I_V \otimes I_W = I_{V \otimes W}$.

Suppose first that $S$ and $T$ are invertible. By step 3,
$$
(S \otimes T)(S^{-1} \otimes T^{-1}) = (S S^{-1}) \otimes (T T^{-1}) = I_V \otimes I_W = I_{V \otimes W}
$$
and
$$
(S^{-1} \otimes T^{-1})(S \otimes T) = (S^{-1} S) \otimes (T^{-1} T) = I_V \otimes I_W = I_{V \otimes W}.
$$
Hence $S \otimes T$ is [[Chapter 4 - Invertibility and Isomorphisms|invertible]] with $(S \otimes T)^{-1} = S^{-1} \otimes T^{-1}$.

Conversely, suppose that $S \otimes T$ is invertible. Assume for contradiction that $S$ is not invertible. Because $V$ is finite-dimensional, non-invertibility of $S$ implies that $S$ is [[Chapter 4 - Invertibility and Isomorphisms|not injective]], so there exists $v \in V \setminus \{0\}$ such that $Sv = 0$. Since $W$ is nonzero, there exists $w \in W \setminus \{0\}$. By [[Proof of Separation by Linear Functionals and Null-Space Proportionality|separation of vectors by linear functionals]], choose $\varphi \in V'$ with $\varphi(v) = 1$ and $\tau \in W'$ with $\tau(w) = 1$. Then $(v \otimes w)(\varphi, \tau) = \varphi(v)\tau(w) = 1 \neq 0$, so $v \otimes w \neq 0$. However, by step 2 and bilinearity of $\otimes$,
$$
(S \otimes T)(v \otimes w) = (Sv) \otimes (Tw) = 0 \otimes (Tw) = (0 \cdot 0) \otimes (Tw) = 0 \cdot \bigl(0 \otimes (Tw)\bigr) = 0,
$$
contradicting the injectivity of $S \otimes T$. Therefore $S$ is invertible. By the symmetric argument (if $T$ is not invertible, choose $w \in W \setminus \{0\}$ with $Tw = 0$ and $v \in V \setminus \{0\}$ to obtain $v \otimes w \neq 0$ in $\operatorname{null}(S \otimes T)$), $T$ is also invertible.

---
### Part (d): Adjoint Identity
Assume $V$ and $W$ are inner product spaces. Let $(e_1, \dots, e_m)$ be a [[Chapter 2 - Bases|basis]] of $V$ and $(f_1, \dots, f_n)$ be a basis of $W$, so that $\{e_j \otimes f_k\}_{j=1,\dots,m;\, k=1,\dots,n}$ is a [[Chapter 4 - Tensor Products|basis]] of $V \otimes W$.

For any simple tensors $v \otimes w$ and $u \otimes x$ in $V \otimes W$, step 2 and the [[Proof of Existence and Uniqueness of the Tensor-Product Inner Product|defining property of the tensor-product inner product]] together with the [[Chapter 1 - Self-Adjoint and Normal Operators|definition of the adjoints]] $S^*$ and $T^*$ yield
$$
\begin{aligned}
\langle (S \otimes T)(v \otimes w),\, u \otimes x \rangle &= \langle (Sv) \otimes (Tw),\, u \otimes x \rangle \\
&= \langle Sv, u \rangle \langle Tw, x \rangle \\
&= \langle v, S^* u \rangle \langle w, T^* x \rangle \\
&= \langle v \otimes w,\, (S^* u) \otimes (T^* x) \rangle \\
&= \langle v \otimes w,\, (S^* \otimes T^*)(u \otimes x) \rangle.
\end{aligned}
\tag{4}
$$

Now let $z, \zeta \in V \otimes W$ be arbitrary. Expanding $z$ and $\zeta$ in the basis $\{e_j \otimes f_k\}$ gives
$$
z = \sum_{k=1}^n \sum_{j=1}^m a_{j,k} (e_j \otimes f_k), \qquad \zeta = \sum_{s=1}^n \sum_{r=1}^m b_{r,s} (e_r \otimes f_s)
$$
for scalars $a_{j,k}, b_{r,s} \in \mathbb{F}$. Using linearity of $S \otimes T$ and $S^* \otimes T^*$, linearity of the inner product in the first slot, conjugate-linearity in the second slot, and step 4 on each basis pair $(e_j \otimes f_k, e_r \otimes f_s)$ gives
$$
\begin{aligned}
\langle (S \otimes T) z,\, \zeta \rangle &= \sum_{s=1}^n \sum_{r=1}^m \sum_{k=1}^n \sum_{j=1}^m a_{j,k} \overline{b_{r,s}} \langle (S \otimes T)(e_j \otimes f_k),\, e_r \otimes f_s \rangle \\
&= \sum_{s=1}^n \sum_{r=1}^m \sum_{k=1}^n \sum_{j=1}^m a_{j,k} \overline{b_{r,s}} \langle e_j \otimes f_k,\, (S^* \otimes T^*)(e_r \otimes f_s) \rangle \\
&= \langle z,\, (S^* \otimes T^*) \zeta \rangle.
\end{aligned}
$$
Because the [[Chapter 1 - Self-Adjoint and Normal Operators|adjoint of an operator]] on a finite-dimensional inner product space is uniquely characterized by this identity, it follows that $(S \otimes T)^* = S^* \otimes T^*$.
$$
\textbf{Q.E.D.}
$$
