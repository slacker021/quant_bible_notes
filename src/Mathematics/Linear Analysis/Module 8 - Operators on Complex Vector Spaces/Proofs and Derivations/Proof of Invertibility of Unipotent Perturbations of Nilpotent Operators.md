---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be an arbitrary (not necessarily finite-dimensional) vector space over $\mathbb{F}$ with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $N \in \mathcal{L}(V)$ be a nilpotent operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), so there exists an integer $m \ge 1$ such that $N^m = 0_{\mathcal{L}(V)}$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $N(x_1, x_2) := (x_2, 0_{\mathbb{F}})$—where $N^2 = 0_{\mathcal{L}(V)}$ and $(I_V - N)^{-1} = I_V + N$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Invertibility of $I_V - N$
Define the operator $S \in \mathcal{L}(V)$ by the finite sum:
$$
\begin{gather}
S := \sum_{k=0}^{m-1} N^k = I_V + N + N^2 + \cdots + N^{m-1}, \tag{1}
\end{gather}
$$
where $N^0 := I_V$. In the boundary case $m = 1$, $N = 0_{\mathcal{L}(V)}$, $I_V - N = I_V$, and $S = I_V$, so $(I_V - N)S = S(I_V - N) = I_V$.

For any $m \ge 1$, using the distributivity of operator composition over addition ([[Proof of Vector Space Structure of the Space of Linear Maps]] / [[Proof of Exponent Laws for Linear Operators]]) and the nilpotency relation $N^m = 0_{\mathcal{L}(V)}$, the product $(I_V - N)S$ telescopes:
$$
\begin{align}
(I_V - N)S &= (I_V - N)\left(\sum_{k=0}^{m-1} N^k\right) = \sum_{k=0}^{m-1} N^k - \sum_{k=0}^{m-1} N^{k+1} \nonumber \\[2mm]
&= I_V - N^m = I_V - 0_{\mathcal{L}(V)} = I_V. \tag{2}
\end{align}
$$
By the same algebraic expansion with $I_V - N$ on the right:
$$
\begin{align}
S(I_V - N) &= \left(\sum_{k=0}^{m-1} N^k\right)(I_V - N) = \sum_{k=0}^{m-1} N^k - \sum_{k=0}^{m-1} N^{k+1} \nonumber \\[2mm]
&= I_V - N^m = I_V. \tag{3}
\end{align}
$$
By [[Proof of Uniqueness and Algebraic Laws of Operator Inverses]], step 2 and step 3 establish that $I_V - N$ is invertible in $\mathcal{L}(V)$ with $(I_V - N)^{-1} = \sum_{k=0}^{m-1} N^k$.

---
### Invertibility of $I_V + N$
Because $(-N)^m = (-1_{\mathbb{F}})^m N^m = (-1_{\mathbb{F}})^m 0_{\mathcal{L}(V)} = 0_{\mathcal{L}(V)}$, the operator $-N \in \mathcal{L}(V)$ is also nilpotent with exponent $m$. Applying the preceding result to $-N$ shows that $I_V + N = I_V - (-N)$ is invertible in $\mathcal{L}(V)$ with inverse:
$$
\begin{gather}
(I_V + N)^{-1} = \sum_{k=0}^{m-1} (-N)^k = \sum_{k=0}^{m-1} (-1_{\mathbb{F}})^k N^k. \tag{4}
\end{gather}
$$
$$\textbf{Q.E.D.}$$