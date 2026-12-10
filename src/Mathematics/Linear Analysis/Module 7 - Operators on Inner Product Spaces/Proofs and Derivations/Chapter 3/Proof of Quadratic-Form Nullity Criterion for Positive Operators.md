---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ be a finite-dimensional inner product space over $\mathbb{F}$ with additive identity $0_V \in V$, inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$, and [[Chapter 1 - Inner Products and Norms|induced norm]] $\|v\| := \sqrt{\langle v, v \rangle}$, let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|positive operator]], and let $v \in V$ satisfy $\langle Tv, v \rangle = 0$. Taking $V = \mathbb{R}^2$ with the Euclidean inner product, $T(x_1, x_2) := (x_1, 0)$ (which is self-adjoint with $\langle T(x_1, x_2), (x_1, x_2) \rangle = x_1^2 \ge 0$), and $v = (0, 1) \neq 0_{\mathbb{R}^2}$—which satisfies $\langle Tv, v \rangle = 0$ and $Tv = (0, 0) = 0_{\mathbb{R}^2}$—supplies an explicit **Non-Vacuity Witness** satisfying all hypotheses simultaneously.

---
### Boundary Case ($\dim V = 0$)
If $\dim V = 0$, then $V = \{0_V\}$ [[Proof of Uniqueness of Basis Classification|by uniqueness of basis classification]], so $v = 0_V$ and $Tv = T(0_V) = 0_V$ by linearity of $T$. Assume henceforth that $\dim V \ge 1$.

---
### Proof via the Unique Positive Square Root
Because $T$ is a positive operator on the finite-dimensional inner product space $V$, the [[Proof of Equivalent Characterizations of Positive Operators|equivalent characterizations of positive operators]] and [[Proof of Uniqueness of the Positive Square Root|uniqueness of the positive square root]] guarantee that $T$ admits a unique positive square root $\sqrt{T} \in \mathcal{L}(V)$. By definition of a positive operator, $\sqrt{T}$ is self-adjoint ($(\sqrt{T})^* = \sqrt{T}$), and by definition of a square root, $(\sqrt{T})^2 = T$.

Using the hypothesis $\langle Tv, v \rangle = 0$, the identity $T = \sqrt{T} \sqrt{T}$, and self-adjointness of $\sqrt{T}$ yields:
$$
\begin{gather}
0 = \langle Tv, v \rangle = \langle \sqrt{T}(\sqrt{T} v), v \rangle = \langle \sqrt{T} v, (\sqrt{T})^* v \rangle = \langle \sqrt{T} v, \sqrt{T} v \rangle = \|\sqrt{T} v\|^2. \tag{1}
\end{gather}
$$
By [[Chapter 1 - Inner Products and Norms|positive-definiteness of the norm]] induced by the inner product, step 1 implies $\sqrt{T} v = 0_V$. Applying $\sqrt{T}$ to both sides and using linearity of $\sqrt{T}$ gives:
$$
Tv = \sqrt{T}(\sqrt{T} v) = \sqrt{T}(0_V) = 0_V.
$$
$$\textbf{Q.E.D.}$$