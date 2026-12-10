---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$, let $V$ be a finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product space]] over $\mathbb{F}$ with additive identity $0_V \in V$, inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$, and induced norm $\|\cdot\|$, let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Self-Adjoint and Normal Operators|self-adjoint operator]] ($T^* = T$), and let $b, c \in \mathbb{R}$ be real scalars satisfying $b^2 < 4c$. Taking $V = \mathbb{R}^2$ with the Euclidean inner product, $T(x_1, x_2) := (x_1, -x_2)$ (which satisfies $T^* = T$), $b = 0$, and $c = 1$ (so $b^2 = 0 < 4 = 4c$)—for which $T^2 + 0T + I_{\mathbb{R}^2} = 2I_{\mathbb{R}^2}$ is invertible—supplies an explicit **Non-Vacuity Witness** satisfying all hypotheses simultaneously.

---
### Boundary Case ($\dim V = 0$)
If $\dim V = 0$, then [[Proof of Uniqueness of Basis Classification|$V = \{0_V\}$]] and $T^2 + bT + cI_V = 0_{\mathcal{L}(\{0_V\})}$ is the unique operator on $\{0_V\}$, which is bijective and therefore [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|invertible]]. Assume henceforth that $V \neq \{0_V\}$.

---
### Positivity of the Quadratic Form and Invertibility
Let $v \in V$ be an arbitrary nonzero vector ($v \neq 0_V$). Because $v \neq 0_V$, [[Chapter 1 - Inner Products and Norms|positive-definiteness of the inner product]] on $V$ guarantees $\|v\|^2 = \langle v, v \rangle > 0$. Using linearity in the first slot of the inner product, the reality of $b$ and $c$, the defining property of the adjoint $T^*$, and self-adjointness $T^* = T$ yields:
$$
\begin{gather}
\langle (T^2 + bT + cI_V)v, v \rangle = \langle T^2v, v \rangle + b\langle Tv, v \rangle + c\langle v, v \rangle = \langle Tv, T^*v \rangle + b\langle Tv, v \rangle + c\|v\|^2 = \|Tv\|^2 + b\langle Tv, v \rangle + c\|v\|^2. \tag{1}
\end{gather}
$$
By the [[Proof of the Cauchy-Schwarz Inequality|Cauchy-Schwarz Inequality]], $|\langle Tv, v \rangle| \le \|Tv\|\|v\|$. Since $b \in \mathbb{R}$, it follows that $b\langle Tv, v \rangle \ge -|b|\,|\langle Tv, v \rangle| \ge -|b|\|Tv\|\|v\|$. Substituting this lower bound into step 1 and completing the square in $\|Tv\|$ gives:
$$
\begin{gather}
\langle (T^2 + bT + cI_V)v, v \rangle \ge \|Tv\|^2 - |b|\|Tv\|\|v\| + c\|v\|^2 = \left(\|Tv\| - \frac{|b|}{2}\|v\|\right)^2 + \left(c - \frac{b^2}{4}\right)\|v\|^2. \tag{2}
\end{gather}
$$
In step 2, $\left(\|Tv\| - \frac{|b|}{2}\|v\|\right)^2 \ge 0$ as the square of a real number, $c - \frac{b^2}{4} = \frac{4c - b^2}{4} > 0$ by the hypothesis $b^2 < 4c$, and $\|v\|^2 > 0$. Consequently, $\langle (T^2 + bT + cI_V)v, v \rangle > 0$, and in particular $\langle (T^2 + bT + cI_V)v, v \rangle \neq 0_{\mathbb{F}}$.

Because $\langle 0_V, v \rangle = 0_{\mathbb{F}}$, this forces $(T^2 + bT + cI_V)v \neq 0_V$. Since $v \in V \setminus \{0_V\}$ was arbitrary, $\operatorname{null}(T^2 + bT + cI_V) = \{0_V\}$, so $T^2 + bT + cI_V$ is injective. Because $V$ is finite-dimensional and $T^2 + bT + cI_V \in \mathcal{L}(V)$ maps $V$ to $V$ (equidimensional spaces), the [[Proof of Equivalence of Invertibility Injectivity and Surjectivity on Equidimensional Spaces|equivalence of invertibility, injectivity, and surjectivity on equidimensional spaces]] implies that $T^2 + bT + cI_V$ is invertible.
$$\textbf{Q.E.D.}$$
