---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]] with additive identity $0_{\mathbb{F}}$, and let $V$ and $W$ be finite-dimensional inner product spaces over $\mathbb{F}$ with additive identities $0_V \in V$ and $0_W \in W$, [[Chapter 1 - Inner Products and Norms|inner products]] $\langle \cdot, \cdot \rangle_V$ and $\langle \cdot, \cdot \rangle_W$, and induced norms $\|\cdot\|_V$ and $\|\cdot\|_W$. For any [[Chapter 1 - Vector Space of Linear Maps|linear map]] $T \in \mathcal{L}(V, W)$, the operator norm is defined by:
$$
\begin{gather}
\|T\|_{\mathrm{op}} := \max\{\|Tv\|_W : v \in V \text{ and } \|v\|_V \le 1\}. \tag{1}
\end{gather}
$$
To verify that the maximum in step 1 always exists: if $T = 0_{\mathcal{L}(V, W)}$ (including the case $\dim V = 0$), the set equals $\{0\}$ and has maximum $0$; if $T \neq 0_{\mathcal{L}(V, W)}$, let $s_1 > 0$ be its largest singular value and $(e_1, \dots, e_m)$, $(f_1, \dots, f_m)$ be [[Proof of Singular Value Decomposition for Linear Maps|singular value decomposition lists]], so that the [[Proof of Largest Singular Value Upper Bound|largest singular value upper bound]] gives $\|Tv\|_W \le s_1 \|v\|_V \le s_1$ for all $v \in V$ with $\|v\|_V \le 1$, while $e_1$ satisfies $\|e_1\|_V = 1 \le 1$ and $\|Te_1\|_W = \|s_1 f_1\|_W = s_1$, showing that the maximum is attained and equals $s_1$.

Taking $V = W = \mathbb{R}^2$ with the [[Proof of Algebraic Properties of Fn|Euclidean inner product]] and the linear maps $S(x_1, x_2) := (2x_1, 0)$ and $T(x_1, x_2) := (x_1, 3x_2)$—for which $\|S\|_{\mathrm{op}} = 2$, $\|T\|_{\mathrm{op}} = 3$, $\|S + T\|_{\mathrm{op}} = 3 \le 2 + 3$, $|\|S\|_{\mathrm{op}} - \|T\|_{\mathrm{op}}| = 1 \le 3 = \|S - T\|_{\mathrm{op}}$, and $d(S, T) = \|S - T\|_{\mathrm{op}} = 3$—supplies an explicit non-degenerate **Non-Vacuity Witness** satisfying all claims simultaneously.

---
### Part 1: Norm Axioms on $\mathcal{L}(V, W)$
Let $S, T \in \mathcal{L}(V, W)$ and $\lambda \in \mathbb{F}$.

1. **Nonnegativity ($\|T\|_{\mathrm{op}} \ge 0$):** By [[Proof of Elementary Properties of the Induced Norm|nonnegativity of the induced norm]], $\|Tv\|_W \ge 0$ for every $v \in V$. Since $0_V \in V$ satisfies $\|0_V\|_V = 0 \le 1$, the set in step 1 is nonempty and consists entirely of nonnegative real numbers; hence $\|T\|_{\mathrm{op}} \ge 0$.
2. **Definiteness ($\|T\|_{\mathrm{op}} = 0 \iff T = 0_{\mathcal{L}(V, W)}$):** If $T = 0_{\mathcal{L}(V, W)}$, then $Tv = 0_W$ for every $v \in V$, so the set in step 1 is $\{0\}$ and $\|T\|_{\mathrm{op}} = 0$. Conversely, suppose $\|T\|_{\mathrm{op}} = 0$. Then $0 \le \|Tv\|_W \le \|T\|_{\mathrm{op}} = 0$ for every $v \in V$ with $\|v\|_V \le 1$, so $Tv = 0_W$ whenever $\|v\|_V \le 1$. Let $u \in V$ be arbitrary. If $u = 0_V$, then $Tu = 0_W$ by linearity. If $u \neq 0_V$, then $\|u\|_V > 0$, so $v := \frac{1}{\|u\|_V} u$ satisfies $\|v\|_V = 1 \le 1$ by [[Proof of Elementary Properties of the Induced Norm|homogeneity of the induced norm]], whence:
   $$
   Tu = \|u\|_V T\!\left(\frac{u}{\|u\|_V}\right) = \|u\|_V \, 0_W = 0_W.
   $$
   Thus $Tu = 0_W$ for all $u \in V$, proving $T = 0_{\mathcal{L}(V, W)}$.
3. **Absolute Homogeneity ($\|\lambda T\|_{\mathrm{op}} = |\lambda| \|T\|_{\mathrm{op}}$):** For every $v \in V$, linearity of $T$ and [[Proof of Elementary Properties of the Induced Norm|absolute homogeneity]] of $\|\cdot\|_W$ give $\|(\lambda T)v\|_W = \|\lambda (Tv)\|_W = |\lambda| \|Tv\|_W$. Because $|\lambda| \ge 0$, scaling every element of the nonempty bounded-above set $\{\|Tv\|_W : v \in V, \|v\|_V \le 1\}$ by $|\lambda|$ preserves order and scales its maximum by $|\lambda|$:
   $$
   \|\lambda T\|_{\mathrm{op}} = \max\{|\lambda| \|Tv\|_W : v \in V \text{ and } \|v\|_V \le 1\} = |\lambda| \max\{\|Tv\|_W : v \in V \text{ and } \|v\|_V \le 1\} = |\lambda| \|T\|_{\mathrm{op}}.
   $$
4. **Triangle Inequality ($\|S + T\|_{\mathrm{op}} \le \|S\|_{\mathrm{op}} + \|T\|_{\mathrm{op}}$):** Because the maximum defining $\|S + T\|_{\mathrm{op}}$ in step 1 is attained, there exists $v \in V$ with $\|v\|_V \le 1$ such that $\|S + T\|_{\mathrm{op}} = \|(S + T)v\|_W$. Applying the [[Proof of the Triangle Inequality and Reverse Triangle Inequality|triangle inequality]] on $W$ and step 1 to $S$ and $T$ yields:
   $$
   \begin{gather}
   \|S + T\|_{\mathrm{op}} = \|(S + T)v\|_W = \|Sv + Tv\|_W \le \|Sv\|_W + \|Tv\|_W \le \|S\|_{\mathrm{op}} + \|T\|_{\mathrm{op}}. \tag{2}
   \end{gather}
   $$

---
### Part 2: Reverse Triangle Inequality
Let $S, T \in \mathcal{L}(V, W)$. Writing $S = (S - T) + T$ and applying step 2 gives:
$$
\|S\|_{\mathrm{op}} = \|(S - T) + T\|_{\mathrm{op}} \le \|S - T\|_{\mathrm{op}} + \|T\|_{\mathrm{op}},
$$
so $\|S\|_{\mathrm{op}} - \|T\|_{\mathrm{op}} \le \|S - T\|_{\mathrm{op}}$. Interchanging $S$ and $T$ and applying Part 1(3) with $\lambda = -1$ gives:
$$
\|T\|_{\mathrm{op}} - \|S\|_{\mathrm{op}} \le \|T - S\|_{\mathrm{op}} = \|(-1)(S - T)\|_{\mathrm{op}} = |-1| \|S - T\|_{\mathrm{op}} = \|S - T\|_{\mathrm{op}}.
$$
Because both $\|S\|_{\mathrm{op}} - \|T\|_{\mathrm{op}}$ and $-(\|S\|_{\mathrm{op}} - \|T\|_{\mathrm{op}})$ are bounded above by $\|S - T\|_{\mathrm{op}}$, it follows that:
$$
\left| \|S\|_{\mathrm{op}} - \|T\|_{\mathrm{op}} \right| \le \|S - T\|_{\mathrm{op}}.
$$

---
### Part 3: Metric Structure on $\mathcal{L}(V, W)$
Define $d : \mathcal{L}(V, W) \times \mathcal{L}(V, W) \to \mathbb{R}$ by $d(S, T) := \|S - T\|_{\mathrm{op}}$ for all $S, T \in \mathcal{L}(V, W)$. All four metric axioms hold for every $R, S, T \in \mathcal{L}(V, W)$:

1. **Nonnegativity:** $d(S, T) = \|S - T\|_{\mathrm{op}} \ge 0$ by Part 1(1).
2. **Identity of Indiscernibles:** By Part 1(2), $d(S, T) = 0 \iff \|S - T\|_{\mathrm{op}} = 0 \iff S - T = 0_{\mathcal{L}(V, W)} \iff S = T$.
3. **Symmetry:** By Part 1(3) with $\lambda = -1$, $d(S, T) = \|S - T\|_{\mathrm{op}} = \|(-1)(T - S)\|_{\mathrm{op}} = |-1| \|T - S\|_{\mathrm{op}} = d(T, S)$.
4. **Triangle Inequality:** Writing $R - T = (R - S) + (S - T)$ and applying step 2 gives:
   $$
   d(R, T) = \|(R - S) + (S - T)\|_{\mathrm{op}} \le \|R - S\|_{\mathrm{op}} + \|S - T\|_{\mathrm{op}} = d(R, S) + d(S, T).
   $$
Hence $(\mathcal{L}(V, W), d)$ is a metric space.
$$\textbf{Q.E.D.}$$