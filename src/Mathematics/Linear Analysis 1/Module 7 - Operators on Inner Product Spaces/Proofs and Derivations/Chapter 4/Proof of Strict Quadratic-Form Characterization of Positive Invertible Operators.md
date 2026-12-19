---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ be a finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product space]] over $\mathbb{F}$ with additive identity $0_V \in V$ and inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Self-Adjoint and Normal Operators|self-adjoint operator]] ($T^* = T$).

Taking $V = \mathbb{R}^2$ with the Euclidean inner product and $T(x_1, x_2) := (2x_1, 3x_2)$—which is self-adjoint, positive (since $\langle T(x_1, x_2), (x_1, x_2) \rangle = 2x_1^2 + 3x_2^2 \ge 0$), and invertible (with $T^{-1}(y_1, y_2) = (\frac{1}{2}y_1, \frac{1}{3}y_2)$), and satisfies $\langle Tv, v \rangle > 0$ for every nonzero $v \in \mathbb{R}^2$—supplies an explicit **Non-Vacuity Witness** satisfying both sides of the equivalence simultaneously.

---
### Boundary Case ($\dim V = 0$)
If $\dim V = 0$, then [[Proof of Uniqueness of Basis Classification|$V = \{0_V\}$]] and $T = 0_{\mathcal{L}(\{0_V\})}$. Then $T$ is self-adjoint, $\langle T 0_V, 0_V \rangle = 0 \ge 0$, and $T$ is invertible with $T^{-1} = T$, so $T$ is a positive invertible operator; simultaneously, there exist no nonzero vectors $v \in V$, so $\langle Tv, v \rangle > 0$ for every nonzero $v \in V$ holds vacuously. Thus both sides of the equivalence hold. Assume henceforth that $\dim V \ge 1$.

---
### Forward Direction ($\implies$): Positive Invertibility Implies Strict Positivity of the Quadratic Form
Suppose $T$ is a positive invertible operator. By definition of a [[Chapter 3 - Positive Operators|positive operator]], $\langle Tv, v \rangle \ge 0$ for every $v \in V$. Fix an arbitrary nonzero vector $v \in V \setminus \{0_V\}$. Because $T$ is invertible, $T$ is injective, so $v \neq 0_V$ implies $Tv \neq 0_V$.

Because $T$ is a positive operator on the finite-dimensional inner product space $V$ and $Tv \neq 0_V$, the contrapositive of the [[Proof of Quadratic-Form Nullity Criterion for Positive Operators|Quadratic-Form Nullity Criterion for Positive Operators]] (whose preconditions are satisfied) yields
$$
\langle Tv, v \rangle \neq 0.
$$
Combined with $\langle Tv, v \rangle \ge 0$ (which in particular ensures $\langle Tv, v \rangle \in \mathbb{R}$), this gives $\langle Tv, v \rangle > 0$.

---
### Reverse Direction ($\Longleftarrow$): Strict Positivity of the Quadratic Form Implies Positive Invertibility
Suppose $\langle Tv, v \rangle > 0$ for every $v \in V \setminus \{0_V\}$.

1. **Positivity of $T$:** For $v = 0_V$, linearity of $T$ and homogeneity of the inner product give $\langle T 0_V, 0_V \rangle = \langle 0_V, 0_V \rangle = 0 \ge 0$. Combined with $\langle Tv, v \rangle > 0$ for all $v \in V \setminus \{0_V\}$, every $v \in V$ satisfies $\langle Tv, v \rangle \ge 0$. Because $T$ is self-adjoint by standing assumption, $T$ is a positive operator.
2. **Invertibility of $T$:** Let $v \in \ker(T)$, so $Tv = 0_V$. Then
   $$
   \langle Tv, v \rangle = \langle 0_V, v \rangle = 0.
   $$
   If $v \neq 0_V$, this contradicts the hypothesis $\langle Tv, v \rangle > 0$. Hence $v = 0_V$, which establishes $\ker(T) = \{0_V\}$, so $T$ is injective. Because $V$ is finite-dimensional, injectivity of $T \in \mathcal{L}(V)$ implies that $T$ is [[Chapter 3 - Invertibility and Isomorphisms|invertible]].

Therefore $T$ is a positive invertible operator.
$$\textbf{Q.E.D.}$$
