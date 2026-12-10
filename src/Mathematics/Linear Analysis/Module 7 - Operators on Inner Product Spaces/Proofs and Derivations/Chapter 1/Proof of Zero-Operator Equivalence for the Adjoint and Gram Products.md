---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$, let $V$ and $W$ be nonzero finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product spaces]] over $\mathbb{F}$ with additive identities $0_V \in V$ and $0_W \in W$, and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. By [[Proof of Linearity of the Adjoint Map|linearity of the adjoint]], the adjoint satisfies $T^* \in \mathcal{L}(W, V)$, so the compositions $T^*T \in \mathcal{L}(V)$ and $TT^* \in \mathcal{L}(W)$ are well-defined operators. Taking $V = W = \mathbb{R}^2$ with the Euclidean inner product, the zero map $T = 0_{\mathcal{L}(\mathbb{R}^2)}$ satisfies $T = 0$, $T^* = 0$, $T^*T = 0$, and $TT^* = 0$ simultaneously, whereas $T = I_{\mathbb{R}^2}$ satisfies none of them, providing an explicit **Non-Vacuity Witness**.

---
### Equivalence of $T = 0$, $T^* = 0$, and $T^*T = 0$
Suppose first that $T = 0_{\mathcal{L}(V, W)}$. Then for every $w \in W$ and every $v \in V$:
$$
\begin{gather}
\langle v, T^*w \rangle = \langle Tv, w \rangle = \langle 0_W, w \rangle = 0_{\mathbb{F}}. \tag{1}
\end{gather}
Setting $v = T^*w \in V$ in step 1 yields $\|T^*w\|^2 = \langle T^*w, T^*w \rangle = 0_{\mathbb{F}}$. By [[Chapter 1 - Inner Products and Norms|positive-definiteness of the inner product]] on $V$, $T^*w = 0_V$ for all $w \in W$, so $T^* = 0_{\mathcal{L}(W, V)}$.

Suppose next that $T^* = 0_{\mathcal{L}(W, V)}$. Then for every $v \in V$:
$$
\begin{gather}
(T^*T)v = T^*(Tv) = 0_V, \tag{2}
\end{gather}
whence $T^*T = 0_{\mathcal{L}(V)}$.

Suppose now that $T^*T = 0_{\mathcal{L}(V)}$. For every $v \in V$, the defining property of $T^*$ gives:
$$
\begin{gather}
\|Tv\|^2 = \langle Tv, Tv \rangle = \langle v, T^*(Tv) \rangle = \langle v, (T^*T)v \rangle = \langle v, 0_V \rangle = 0_{\mathbb{F}}. \tag{3}
\end{gather}
By [[Chapter 1 - Inner Products and Norms|positive-definiteness of the inner product]] on $W$, step 3 forces $Tv = 0_W$ for every $v \in V$, so $T = 0_{\mathcal{L}(V, W)}$. Combining the three cyclic implications establishes:
$$
\begin{gather}
T = 0 \iff T^* = 0 \iff T^*T = 0. \tag{4}
\end{gather}

---
### Equivalence with $TT^* = 0$
Because $T^* \in \mathcal{L}(W, V)$ is a linear map between finite-dimensional inner product spaces by [[Proof of Linearity of the Adjoint Map|linearity of the adjoint]], step 4 may be applied to $T^*$ in place of $T$. Combined with the involution identity $(T^*)^* = T$ from [[Proof of Algebraic Properties of the Adjoint|part (c) of the algebraic properties of the adjoint]], this yields:
$$
\begin{gather}
T^* = 0 \iff (T^*)^* T^* = 0 \iff TT^* = 0. \tag{5}
\end{gather}
Combining step 4 and step 5 establishes $T = 0 \iff T^* = 0 \iff T^*T = 0 \iff TT^* = 0$.
$$\textbf{Q.E.D.}$$