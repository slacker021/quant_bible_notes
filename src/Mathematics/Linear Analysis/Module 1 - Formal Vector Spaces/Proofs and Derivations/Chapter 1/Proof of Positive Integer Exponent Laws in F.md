---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote a scalar field equipped with associative and commutative multiplication, as established for $\mathbb{R}$ in [[Chapter 1 - Basic Properties of Real Numbers]] and for $\mathbb{C}$ in [[Proof of Algebraic and Metric Completeness of C]]. Let $\mathbb{N} := \{1, 2, 3, \dots\}$ denote the set of positive integers, upon which mathematical induction holds by [[Proof that Induction Works]]. Because both $\mathbb{R}$ and $\mathbb{C}$ contain the multiplicative identity $1_{\mathbb{F}} \neq 0_{\mathbb{F}}$ and $1 \in \mathbb{N}$, the domain $\mathbb{F} \times \mathbb{N}$ is non-empty; in particular, the explicit witness $\alpha = \beta = 1_{\mathbb{F}}$ and $m = n = 1$ satisfies all hypotheses simultaneously.

For any scalar $\alpha \in \mathbb{F}$ and positive integer $m \in \mathbb{N}$, the $m$-th power $\alpha^m \in \mathbb{F}$ is defined recursively by:
$$
\begin{gather}
\alpha^1 := \alpha \quad \text{and} \quad \alpha^{m+1} := \alpha^m \alpha \quad \forall m \in \mathbb{N} \tag{1}
\end{gather}
$$
Let $\alpha, \beta \in \mathbb{F}$ and $m, n \in \mathbb{N}$ be arbitrary.

---
# Proposition 1
Fix $\alpha \in \mathbb{F}$ and $m \in \mathbb{N}$. First, the auxiliary additive exponent identity $\alpha^m \alpha^k = \alpha^{m+k}$ is established for all $k \in \mathbb{N}$ by induction on $k$. Define the subset $E_1 := \{ k \in \mathbb{N} \mid \alpha^m \alpha^k = \alpha^{m+k} \}$.

At the boundary $k = 1$, applying the base and recursive clauses of step 1 yields $\alpha^m \alpha^1 = \alpha^m \alpha = \alpha^{m+1}$, which places $1 \in E_1$.

Suppose $k \in E_1$ for an arbitrary $k \in \mathbb{N}$, so that:
$$
\begin{gather}
\alpha^m \alpha^k = \alpha^{m+k} \tag{2}
\end{gather}
$$
Applying step 1, the associativity of multiplication in $\mathbb{F}$, and the inductive hypothesis in step 2:
$$
\begin{align}
\alpha^m \alpha^{k+1} &= \alpha^m (\alpha^k \alpha) \\[2mm]
&= (\alpha^m \alpha^k)\alpha \\[2mm]
&= \alpha^{m+k}\alpha \\[2mm]
&= \alpha^{(m+k)+1} \\[2mm]
&= \alpha^{m+(k+1)} \tag{3}
\end{align}
$$
Thus $k + 1 \in E_1$. By [[Proof that Induction Works]], $E_1 = \mathbb{N}$, establishing that:
$$
\begin{gather}
\alpha^m \alpha^k = \alpha^{m+k} \quad \forall k \in \mathbb{N} \tag{4}
\end{gather}
$$

Next, define $E_2 := \{ n \in \mathbb{N} \mid (\alpha^m)^n = \alpha^{mn} \}$. At the boundary $n = 1$, step 1 and the multiplicative identity property in $\mathbb{F}$ give $(\alpha^m)^1 = \alpha^m = \alpha^{m \cdot 1}$, so $1 \in E_2$.

Suppose $n \in E_2$ for an arbitrary $n \in \mathbb{N}$, so that:
$$
\begin{gather}
(\alpha^m)^n = \alpha^{mn} \tag{5}
\end{gather}
$$
Applying step 1 to the base $\alpha^m \in \mathbb{F}$, substituting step 5, and invoking step 4 with exponents $mn \in \mathbb{N}$ and $m \in \mathbb{N}$:
$$
\begin{align}
(\alpha^m)^{n+1} &= (\alpha^m)^n \alpha^m \\[2mm]
&= \alpha^{mn} \alpha^m \\[2mm]
&= \alpha^{mn + m} \\[2mm]
&= \alpha^{m(n+1)} \tag{6}
\end{align}
$$
Hence $n + 1 \in E_2$. By [[Proof that Induction Works]], $E_2 = \mathbb{N}$. Because $\alpha \in \mathbb{F}$ and $m \in \mathbb{N}$ were arbitrary, $(\alpha^m)^n = \alpha^{mn}$ holds for all $\alpha \in \mathbb{F}$ and all $m, n \in \mathbb{N}$.

---
# Proposition 2
Fix $\alpha, \beta \in \mathbb{F}$, and define $E_3 := \{ m \in \mathbb{N} \mid (\alpha\beta)^m = \alpha^m \beta^m \}$.

At the boundary $m = 1$, the base clause of step 1 gives $(\alpha\beta)^1 = \alpha\beta = \alpha^1 \beta^1$, so $1 \in E_3$.

Suppose $m \in E_3$ for an arbitrary $m \in \mathbb{N}$, so that:
$$
\begin{gather}
(\alpha\beta)^m = \alpha^m \beta^m \tag{7}
\end{gather}
$$
Applying step 1, substituting step 7, and invoking the associativity and commutativity of multiplication in $\mathbb{F}$:
$$
\begin{align}
(\alpha\beta)^{m+1} &= (\alpha\beta)^m (\alpha\beta) \\[2mm]
&= (\alpha^m \beta^m)(\alpha\beta) \\[2mm]
&= \alpha^m ((\beta^m \alpha)\beta) \\[2mm]
&= \alpha^m ((\alpha \beta^m)\beta) \\[2mm]
&= (\alpha^m \alpha)(\beta^m \beta) \\[2mm]
&= \alpha^{m+1} \beta^{m+1} \tag{8}
\end{align}
$$
Thus $m + 1 \in E_3$. By [[Proof that Induction Works|principle of induction]], $E_3 = \mathbb{N}$. Because $\alpha, \beta \in \mathbb{F}$ were arbitrary, $(\alpha\beta)^m = \alpha^m \beta^m$ holds for all $\alpha, \beta \in \mathbb{F}$ and all $m \in \mathbb{N}$.
$$
\textbf{Q.E.D.}
$$
