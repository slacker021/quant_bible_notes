---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], and let $V$ and $W$ be finite-dimensional inner product spaces over $\mathbb{F}$ with additive identities $0_V \in V$ and $0_W \in W$ and [[Chapter 1 - Inner Products and Norms|inner products]] $\langle \cdot, \cdot \rangle_V$ and $\langle \cdot, \cdot \rangle_W$. Denote by $\mathcal{L}_{\mathrm{sa}}(V) := \{A \in \mathcal{L}(V) : A^* = A\}$ the set of [[Chapter 1 - Self-Adjoint and Normal Operators|self-adjoint operators]] on $V$ (within [[Chapter 1 - Vector Space of Linear Maps|the space of linear maps]]), and by $\mathcal{L}_+(V) := \{A \in \mathcal{L}_{\mathrm{sa}}(V) : \langle Av, v \rangle_V \ge 0 \ \forall v \in V\}$ the set of positive operators on $V$. For $A, B \in \mathcal{L}_{\mathrm{sa}}(V)$, define the Loewner relation $A \preceq B$ by $B - A \in \mathcal{L}_+(V)$. Taking $V = W = \mathbb{R}^2$ with the Euclidean inner product, $S(x_1, x_2) := (x_1, 2x_2)$, $A(x_1, x_2) := (x_1, x_2)$ (eigenvalues $1, 1$), $B(x_1, x_2) := (2x_1, 3x_2)$ (eigenvalues $2, 3$), and $\alpha = 1 \le 2$ gives $A, B \in \mathcal{L}_+(V)$, $B - A \in \mathcal{L}_+(V)$ ($A \preceq B$), $S^* A S \preceq S^* B S$, $B - \alpha I_V \in \mathcal{L}_+(V)$, and $\operatorname{null}(A + B) = \operatorname{null} A \cap \operatorname{null} B = \{0_{\mathbb{R}^2}\}$, supplying an explicit **Non-Vacuity Witness** satisfying all hypotheses simultaneously.

---
### Convex Cone Structure, Pointedness, and Kernel of a Sum
Let $S, T \in \mathcal{L}_+(V)$ and let $c \in \mathbb{R}$ with $c \ge 0$.

1. **Nonnegative Scalar Closure:** Because $c \in \mathbb{R}$ satisfies $\overline{c} = c$ and $T^* = T$, the [[Proof of Algebraic Properties of the Adjoint|algebraic properties of the adjoint]] give $(cT)^* = \overline{c} T^* = cT$. For every $v \in V$, $c \ge 0$ and $\langle Tv, v \rangle_V \ge 0$ give $\langle (cT)v, v \rangle_V = c \langle Tv, v \rangle_V \ge 0$. Hence $cT \in \mathcal{L}_+(V)$.
2. **Additive Closure:** By the [[Proof of Algebraic Properties of the Adjoint|algebraic properties of the adjoint]] and $S^* = S$, $T^* = T$,
   $$
   (S + T)^* = S^* + T^* = S + T.
   $$
   For every $v \in V$, $\langle (S + T)v, v \rangle_V = \langle Sv, v \rangle_V + \langle Tv, v \rangle_V \ge 0 + 0 = 0$. Hence $S + T \in \mathcal{L}_+(V)$. Together with nonnegative scalar closure, $\mathcal{L}_+(V)$ is a convex cone in $\mathcal{L}_{\mathrm{sa}}(V)$.
3. **Pointedness ($T \in \mathcal{L}_+(V)$ and $-T \in \mathcal{L}_+(V) \implies T = 0_{\mathcal{L}(V)}$):** Suppose $T \in \mathcal{L}_+(V)$ and $-T \in \mathcal{L}_+(V)$. For every $v \in V$, $0 \le \langle Tv, v \rangle_V$ and $0 \le \langle (-T)v, v \rangle_V = -\langle Tv, v \rangle_V$, which forces:
   $$
   \begin{gather}
   \langle Tv, v \rangle_V = 0 \qquad \forall v \in V. \tag{1}
   \end{gather}
   $$
   Because $T \in \mathcal{L}_+(V)$ and step 1 holds for every $v \in V$, the [[Proof of Quadratic-Form Nullity Criterion for Positive Operators|quadratic-form nullity criterion for positive operators]] yields $Tv = 0_V$ for every $v \in V$. Hence $T = 0_{\mathcal{L}(V)}$.
4. **Kernel of a Sum ($\operatorname{null}(S + T) = \operatorname{null} S \cap \operatorname{null} T$):** If $v \in \operatorname{null} S \cap \operatorname{null} T$, then $(S + T)v = Sv + Tv = 0_V + 0_V = 0_V$, so $v \in \operatorname{null}(S + T)$. Conversely, suppose $v \in \operatorname{null}(S + T)$, so $(S + T)v = 0_V$. Then:
   $$
   0 = \langle (S + T)v, v \rangle_V = \langle Sv, v \rangle_V + \langle Tv, v \rangle_V.
   $$
   Because $S, T \in \mathcal{L}_+(V)$, both $\langle Sv, v \rangle_V \ge 0$ and $\langle Tv, v \rangle_V \ge 0$. Since their sum is $0$, $\langle Sv, v \rangle_V = 0$ and $\langle Tv, v \rangle_V = 0$. Applying the [[Proof of Quadratic-Form Nullity Criterion for Positive Operators|quadratic-form nullity criterion for positive operators]] to $S$ and $T$ yields $Sv = 0_V$ and $Tv = 0_V$, so $v \in \operatorname{null} S \cap \operatorname{null} T$. Thus $\operatorname{null}(S + T) = \operatorname{null} S \cap \operatorname{null} T$.

---
### Congruence Invariance ($T \in \mathcal{L}_+(V)$ and $S \in \mathcal{L}(W, V) \implies S^* T S \in \mathcal{L}_+(W)$)
Let $T \in \mathcal{L}_+(V)$ and $S \in \mathcal{L}(W, V)$. Then $S^* \in \mathcal{L}(V, W)$, so $S^* T S \in \mathcal{L}(W)$. By the [[Proof of Algebraic Properties of the Adjoint|algebraic properties of the adjoint]] and $T^* = T$,
$$
(S^* T S)^* = S^* T^* (S^*)^* = S^* T S,
$$
so $S^* T S$ is self-adjoint. Furthermore, for every $w \in W$, the vector $Sw$ lies in $V$, so positivity of $T$ on $V$ and the defining property of the adjoint yield:
$$
\langle (S^* T S)w, w \rangle_W = \langle T(Sw), (S^*)^* w \rangle_V = \langle T(Sw), Sw \rangle_V \ge 0.
$$
Thus $S^* T S \in \mathcal{L}_+(W)$.

---
### Spectral Ordering for Self-Adjoint Operators
Let $T \in \mathcal{L}_{\mathrm{sa}}(V)$ and $\alpha \in \mathbb{R}$. Because $\alpha \in \mathbb{R}$ satisfies $\overline{\alpha} = \alpha$ and $I_V^* = I_V$ by the [[Proof of Algebraic Properties of the Adjoint|algebraic properties of the adjoint]], both $T - \alpha I_V$ and $\alpha I_V - T$ are self-adjoint:
$$
(T - \alpha I_V)^* = T^* - \alpha I_V^* = T - \alpha I_V, \qquad (\alpha I_V - T)^* = \alpha I_V - T.
$$
If $\dim V = 0$, then $V = \{0_V\}$, $T - \alpha I_V = \alpha I_V - T = 0_{\mathcal{L}(\{0_V\})} \in \mathcal{L}_+(\{0_V\})$, and $T$ has no eigenvalues, so the universal eigenvalue conditions hold vacuously. Assume $\dim V \ge 1$.

1. **Lower Spectral Bound ($T - \alpha I_V \in \mathcal{L}_+(V) \iff \alpha \le \lambda$ for every eigenvalue $\lambda$ of $T$):** By the [[Proof of Equivalent Characterizations of Positive Operators|equivalent characterizations of positive operators]] ((a) $\iff$ (b)), $T - \alpha I_V \in \mathcal{L}_+(V)$ if and only if every eigenvalue $\mu \in \mathbb{F}$ of $T - \alpha I_V$ satisfies $\mu \ge 0$. A scalar $\mu \in \mathbb{F}$ is an eigenvalue of $T - \alpha I_V$ if and only if there exists $v \in V \setminus \{0_V\}$ such that $(T - \alpha I_V)v = \mu v$, which is equivalent to $Tv = (\mu + \alpha)v$, i.e., $\lambda := \mu + \alpha$ is an eigenvalue of $T$. Hence every eigenvalue $\mu$ of $T - \alpha I_V$ is nonnegative if and only if $\lambda - \alpha \ge 0$ (equivalently, $\alpha \le \lambda$) for every eigenvalue $\lambda$ of $T$.
2. **Upper Spectral Bound ($\alpha I_V - T \in \mathcal{L}_+(V) \iff \alpha \ge \lambda$ for every eigenvalue $\lambda$ of $T$):** Similarly, $\mu \in \mathbb{F}$ is an eigenvalue of $\alpha I_V - T$ if and only if $(\alpha I_V - T)v = \mu v$ for some $v \in V \setminus \{0_V\}$, which is equivalent to $Tv = (\alpha - \mu)v$, i.e., $\lambda := \alpha - \mu$ is an eigenvalue of $T$. By the [[Proof of Equivalent Characterizations of Positive Operators|equivalent characterizations of positive operators]] ((a) $\iff$ (b)), $\alpha I_V - T \in \mathcal{L}_+(V)$ if and only if $\mu = \alpha - \lambda \ge 0$ (equivalently, $\alpha \ge \lambda$) for every eigenvalue $\lambda$ of $T$.

---
### Loewner Partial Order and Congruence Preservation
Let $A, B, C \in \mathcal{L}_{\mathrm{sa}}(V)$.

1. **Reflexivity ($A \preceq A$):** The operator $A - A = 0_{\mathcal{L}(V)}$ satisfies $(0_{\mathcal{L}(V)})^* = 0_{\mathcal{L}(V)}$ and $\langle 0_{\mathcal{L}(V)} v, v \rangle_V = 0 \ge 0$ for all $v \in V$, so $0_{\mathcal{L}(V)} \in \mathcal{L}_+(V)$, whence $A \preceq A$.
2. **Antisymmetry ($A \preceq B$ and $B \preceq A \implies A = B$):** If $A \preceq B$ and $B \preceq A$, then both $B - A \in \mathcal{L}_+(V)$ and $-(B - A) = A - B \in \mathcal{L}_+(V)$. By Pointedness established above, $B - A = 0_{\mathcal{L}(V)}$, so $A = B$.
3. **Transitivity ($A \preceq B$ and $B \preceq C \implies A \preceq C$):** If $A \preceq B$ and $B \preceq C$, then $B - A \in \mathcal{L}_+(V)$ and $C - B \in \mathcal{L}_+(V)$. By Additive Closure established above,
   $$
   C - A = (C - B) + (B - A) \in \mathcal{L}_+(V),
   $$
   so $A \preceq C$. Thus $\preceq$ is a partial order on $\mathcal{L}_{\mathrm{sa}}(V)$.
4. **Congruence Preservation ($A \preceq B$ and $S \in \mathcal{L}(W, V) \implies S^* A S \preceq S^* B S$):** Let $A, B \in \mathcal{L}_{\mathrm{sa}}(V)$ satisfy $A \preceq B$, and let $S \in \mathcal{L}(W, V)$. By the [[Proof of Algebraic Properties of the Adjoint|algebraic properties of the adjoint]], $(S^* A S)^* = S^* A S$ and $(S^* B S)^* = S^* B S$, so $S^* A S, S^* B S \in \mathcal{L}_{\mathrm{sa}}(W)$. Because $B - A \in \mathcal{L}_+(V)$, Congruence Invariance established above yields:
   $$
   S^* B S - S^* A S = S^* (B - A) S \in \mathcal{L}_+(W).
   $$
   Hence $S^* A S \preceq S^* B S$ in $\mathcal{L}_{\mathrm{sa}}(W)$.
$$\textbf{Q.E.D.}$$