---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ be a finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product space]] over $\mathbb{F}$ with $n := \dim V \ge 0$ and additive identity $0_V \in V$, and let $T \in \mathcal{L}(V)$ be a linear operator with [[Proof of Linearity of the Adjoint Map|adjoint]] $T^* \in \mathcal{L}(V)$. By [[Proof of Structural Properties of the Gram Operator|part (a) of the structural properties of the Gram operator]], both $T^*T$ and $TT^*$ are positive operators on $V$, so their positive square roots $\sqrt{T^*T}$ and $\sqrt{TT^*}$ are [[Proof of Uniqueness of the Positive Square Root|well-defined positive operators]] on $V$. Taking $V = \mathbb{R}^2$ with the Euclidean inner product and $T(x_1, x_2) := (3x_2, -4x_1)$ gives an invertible non-normal operator with $\sqrt{T^*T}(x_1, x_2) = (4x_1, 3x_2)$, $\sqrt{TT^*}(x_1, x_2) = (3x_1, 4x_2)$, and the unique unitary operator $S(x_1, x_2) = (x_2, -x_1)$ satisfying both $T = S\sqrt{T^*T}$ and $T = \sqrt{TT^*}S$, providing an explicit **Non-Vacuity Witness**.

---
### Boundary Case ($n = 0$)
If $n = \dim V = 0$, then [[Proof of Uniqueness of Basis Classification|$V = \{0_V\}$]], and $T = \sqrt{T^*T} = \sqrt{TT^*} = I_V$ is the unique operator in $\mathcal{L}(V)$. Thus $S := I_V$ is the unique unitary operator on $V$, $T$ is invertible, and $T = S\sqrt{T^*T} = \sqrt{TT^*}S$. Assume henceforth that $n \ge 1$.

---
### Existence of the Right Polar Decomposition ($T = S\sqrt{T^*T}$)
Let $s_1 \ge \dots \ge s_m > 0$ (with $m \in \{0, 1, \dots, n\}$) be the positive singular values of $T$. By [[Proof of Singular Value Decomposition for Linear Maps|the singular value decomposition]], there exist orthonormal lists $(e_1, \dots, e_m)$ and $(f_1, \dots, f_m)$ in $V$ (empty if $m = 0$) such that
$$
\begin{gather}
Tv = \sum_{k=1}^m s_k \langle v, e_k \rangle_V f_k \qquad \forall v \in V. \tag{1}
\end{gather}
$$
[[Proof of Orthonormal Basis Extension and Dimensionality|Extend]] $(e_1, \dots, e_m)$ and $(f_1, \dots, f_m)$ to orthonormal bases $(e_1, \dots, e_n)$ and $(f_1, \dots, f_n)$ of $V$. Define $S \in \mathcal{L}(V)$ by
$$
\begin{gather}
Sv := \sum_{k=1}^n \langle v, e_k \rangle_V f_k \qquad \forall v \in V. \tag{2}
\end{gather}
$$
Linearity of $S$ follows from linearity of the inner product in its first slot. For every $v \in V$, orthonormality of $(f_1, \dots, f_n)$ and [[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates|Parseval's identity]] for $(e_1, \dots, e_n)$ yield
$$
\|Sv\|_V^2 = \sum_{k=1}^n |\langle v, e_k \rangle_V|^2 = \|v\|_V^2.
$$
Because $V$ is finite-dimensional and $S$ preserves norms, $S$ is [[Proof of Equivalent Characterizations of Unitary Operators|unitary]].

By [[Proof of Singular Value Decomposition of the Adjoint and the Pseudoinverse|the singular value decomposition of the adjoint]], $T^*w = \sum_{k=1}^m s_k \langle w, f_k \rangle_V e_k$ for all $w \in V$. Substituting step 1 and using orthonormality of $(f_1, \dots, f_m)$ gives
$$
(T^*T)v = T^*(Tv) = \sum_{k=1}^m s_k^2 \langle v, e_k \rangle_V e_k \qquad \forall v \in V.
$$
Define $P \in \mathcal{L}(V)$ by $Pv := \sum_{k=1}^m s_k \langle v, e_k \rangle_V e_k$ for all $v \in V$. For all $v, w \in V$,
$$
\langle Pv, w \rangle_V = \sum_{k=1}^m s_k \langle v, e_k \rangle_V \overline{\langle w, e_k \rangle_V} = \left\langle v, \sum_{k=1}^m s_k \langle w, e_k \rangle_V e_k \right\rangle_V = \langle v, Pw \rangle_V,
$$
and $\langle Pv, v \rangle_V = \sum_{k=1}^m s_k |\langle v, e_k \rangle_V|^2 \ge 0$ because $s_k > 0$. Hence $P$ is a positive operator on $V$, and orthonormality of $(e_1, \dots, e_m)$ gives $P^2 v = \sum_{k=1}^m s_k^2 \langle v, e_k \rangle_V e_k = (T^*T)v$ for all $v \in V$. By [[Proof of Uniqueness of the Positive Square Root|uniqueness of the positive square root]], $P = \sqrt{T^*T}$. Applying $S$ from step 2 and using orthonormality of $(e_1, \dots, e_n)$ alongside step 1 yields
$$
S\sqrt{T^*T}v = S(Pv) = \sum_{k=1}^m s_k \langle v, e_k \rangle_V Se_k = \sum_{k=1}^m s_k \langle v, e_k \rangle_V f_k = Tv \qquad \forall v \in V.
$$

---
### Uniqueness of the Positive Factor
Suppose $S_0 \in \mathcal{L}(V)$ is unitary and $R \in \mathcal{L}(V)$ is positive such that $T = S_0 R$. Because $R$ is positive, $R$ is self-adjoint ($R^* = R$), and because $S_0$ is unitary, [[Proof of Equivalent Characterizations of Unitary Operators|$S_0^* S_0 = I_V$]]. Using [[Proof of Algebraic Properties of the Adjoint|$(S_0 R)^* = R^* S_0^*$]],
$$
T^*T = (S_0 R)^* (S_0 R) = R^* S_0^* S_0 R = R I_V R = R^2.
$$
Because $R$ is a positive operator satisfying $R^2 = T^*T$, [[Proof of Uniqueness of the Positive Square Root|uniqueness of the positive square root]] implies $R = \sqrt{T^*T}$.

---
### Uniqueness of the Unitary Factor $\iff$ Invertibility
Suppose first that $T$ is invertible. If $v \in \operatorname{null}\sqrt{T^*T}$, then $(T^*T)v = \sqrt{T^*T}(\sqrt{T^*T}v) = 0_V$. By [[Proof of Structural Properties of the Gram Operator|part (b) of the structural properties of the Gram operator]], $\operatorname{null}(T^*T) = \operatorname{null} T = \{0_V\}$, so $v = 0_V$. Because $V$ is finite-dimensional, injectivity of $\sqrt{T^*T}$ implies that $\sqrt{T^*T}$ is invertible. If $S_1, S_2 \in \mathcal{L}(V)$ are unitary operators satisfying $S_1\sqrt{T^*T} = T = S_2\sqrt{T^*T}$, multiplying on the right by $(\sqrt{T^*T})^{-1}$ gives $S_1 = S_2$. Thus the unitary factor $S$ is unique.

Conversely, suppose that $T$ is not invertible. Because $V$ is finite-dimensional, $T$ is not injective, so [[Proof of Rank, Injectivity, and Surjectivity via Positive Singular Values|the singular value characterization of injectivity]] implies $m < n$. In the orthonormal basis constructions $(e_1, \dots, e_n)$ and $(f_1, \dots, f_n)$ above, define $\widetilde{S} \in \mathcal{L}(V)$ by
$$
\widetilde{S}v := \sum_{k=1}^{n-1} \langle v, e_k \rangle_V f_k - \langle v, e_n \rangle_V f_n \qquad \forall v \in V.
$$
For every $v \in V$, orthonormality of $(f_1, \dots, f_n)$ and Parseval's identity yield $\|\widetilde{S}v\|_V^2 = \sum_{k=1}^{n-1} |\langle v, e_k \rangle_V|^2 + |{-}\langle v, e_n \rangle_V|^2 = \|v\|_V^2$, so $\widetilde{S}$ is [[Proof of Equivalent Characterizations of Unitary Operators|unitary]]. Because $m \le n - 1$, $\widetilde{S}e_k = f_k = Se_k$ for all $k \in \{1, \dots, m\}$, whence
$$
\widetilde{S}\sqrt{T^*T}v = \sum_{k=1}^m s_k \langle v, e_k \rangle_V \widetilde{S}e_k = \sum_{k=1}^m s_k \langle v, e_k \rangle_V f_k = Tv \qquad \forall v \in V.
$$
However, $\widetilde{S}e_n = -f_n \neq f_n = Se_n$ because $\|f_n\|_V = 1 \neq 0$, so $\widetilde{S} \neq S$. Therefore, the unitary operator in $T = S\sqrt{T^*T}$ is not unique.

---
### Existence of the Left Polar Decomposition ($T = \sqrt{TT^*}S$)
Applying the right polar decomposition established above to the operator $T^* \in \mathcal{L}(V)$ yields a unitary operator $U \in \mathcal{L}(V)$ such that
$$
T^* = U\sqrt{(T^*)^* T^*} = U\sqrt{TT^*}.
$$
Taking adjoints of both sides and using $(T^*)^* = T$, [[Proof of Algebraic Properties of the Adjoint|$(U\sqrt{TT^*})^* = (\sqrt{TT^*})^* U^*$]], and self-adjointness of the positive operator $\sqrt{TT^*}$ gives
$$
T = \sqrt{TT^*} U^*.
$$
Because $U$ is unitary, $S := U^* \in \mathcal{L}(V)$ is [[Proof of Group Structure of the Unitary Group|unitary]], establishing $T = \sqrt{TT^*}S$.
$$\textbf{Q.E.D.}$$
