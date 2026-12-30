---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be an arbitrary (not necessarily finite-dimensional) vector space over $\mathbb{F}$ with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $N \in \mathcal{L}(V)$ be a [[Chapter 1 - Generalized Eigenvectors and Nilpotent Operators|nilpotent operator]] on $V$ with index of nilpotency $m \ge 1$ (indeed, every algebraic identity below holds for any integer $m \ge 1$ satisfying $N^m = 0_{\mathcal{L}(V)}$, and hence in particular when $m$ is the index of nilpotency). Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $N(x_1, x_2) := (x_2, 0_{\mathbb{F}})$—which has index of nilpotency $m = 2$, since $N(0_{\mathbb{F}}, 1_{\mathbb{F}}) = (1_{\mathbb{F}}, 0_{\mathbb{F}}) \neq 0_V$ and $N^2 = 0_{\mathcal{L}(V)}$—and $\lambda := 1_{\mathbb{F}} + 1_{\mathbb{F}} \in \mathbb{F} \setminus \{0_{\mathbb{F}}\}$ gives $(I_V - N)^{-1} = I_V + N$ and $(\lambda I_V + N)^{-1} = \lambda^{-1} I_V - \lambda^{-2} N$, supplying an explicit non-degenerate witness satisfying all hypotheses of both parts simultaneously.

---
# Proposition 1
Define the operator $S \in \mathcal{L}(V)$ by the finite sum:
$$
\begin{gather}
S := \sum_{k=0}^{m-1} N^k = I_V + N + N^2 + \cdots + N^{m-1}, \tag{1}
\end{gather}
$$
where $N^0 := I_V$. Each power $N^k$ belongs to $\mathcal{L}(V)$ by the [[Proof of Exponent Laws for Linear Operators|exponent laws for linear operators]], and closure of $\mathcal{L}(V)$ under finite sums (by the [[Proof of Vector Space Structure of the Space of Linear Maps|vector space structure of linear maps]]) guarantees $S \in \mathcal{L}(V)$. In the boundary case $m = 1$, $N = 0_{\mathcal{L}(V)}$, $I_V - N = I_V$, and $S = I_V$, so $(I_V - N)S = S(I_V - N) = I_V$.

For any integer $m \ge 1$ satisfying $N^m = 0_{\mathcal{L}(V)}$, applying the identity and distributivity properties of operator composition over addition (Propositions 3 and 4 of [[Proof of Algebraic Properties of Products of Linear Maps]], extended inductively to finite sums), the power relations $N N^k = N^k N = N^{k+1}$ ([[Proof of Exponent Laws for Linear Operators]]), index shifting $j = k + 1$, and $N^m = 0_{\mathcal{L}(V)}$ causes the product $(I_V - N)S$ to telescope:
$$
\begin{align}
(I_V - N)S &= (I_V - N)\left(\sum_{k=0}^{m-1} N^k\right) = \sum_{k=0}^{m-1} N^k - \sum_{k=0}^{m-1} N^{k+1} \nonumber \\[2mm]
&= \sum_{k=0}^{m-1} N^k - \sum_{j=1}^{m} N^j = I_V - N^m = I_V - 0_{\mathcal{L}(V)} = I_V. \tag{2}
\end{align}
$$
By the same algebraic expansion with $I_V - N$ on the right:
$$
\begin{align}
S(I_V - N) &= \left(\sum_{k=0}^{m-1} N^k\right)(I_V - N) = \sum_{k=0}^{m-1} N^k - \sum_{k=0}^{m-1} N^{k+1} \nonumber \\[2mm]
&= \sum_{k=0}^{m-1} N^k - \sum_{j=1}^{m} N^j = I_V - N^m = I_V. \tag{3}
\end{align}
$$
By [[Proof of Uniqueness and Algebraic Laws of Operator Inverses]], step 2 and step 3 establish that $I_V - N$ is invertible in $\mathcal{L}(V)$ with $(I_V - N)^{-1} = \sum_{k=0}^{m-1} N^k$.

---
# Proposition 2
Let $\lambda \in \mathbb{F} \setminus \{0_{\mathbb{F}}\}$ be arbitrary, so that its multiplicative inverse $\lambda^{-1} \in \mathbb{F}$ exists and satisfies $\lambda \lambda^{-1} = \lambda^{-1} \lambda = 1_{\mathbb{F}}$. Set $c := -\lambda^{-1} \in \mathbb{F} \setminus \{0_{\mathbb{F}}\}$ and define $M := cN = -\lambda^{-1} N \in \mathcal{L}(V)$ (by the [[Proof of Vector Space Structure of the Space of Linear Maps|vector space structure of linear maps]]).

First, induction on $k \ge 0$ establishes $M^k = c^k N^k$ (with $c^0 := 1_{\mathbb{F}}$):
- *Base Case ($k = 0$):* $M^0 = I_V = 1_{\mathbb{F}} I_V = c^0 N^0$.
- *Inductive Step:* Assuming $M^k = c^k N^k$ for a fixed integer $k \ge 0$, scalar homogeneity of operator composition (Proposition 5 of [[Proof of Algebraic Properties of Products of Linear Maps]]) yields:
$$
\begin{gather}
M^{k+1} = M M^k = (cN)(c^k N^k) = (c \cdot c^k)(N N^k) = c^{k+1} N^{k+1}. \tag{4}
\end{gather}
$$
Evaluating the identity $M^k = c^k N^k$ established by step 4 at $k = m$ gives $M^m = (-\lambda^{-1})^m N^m = (-\lambda^{-1})^m 0_{\mathcal{L}(V)} = 0_{\mathcal{L}(V)}$ (and since $c^k \neq 0_{\mathbb{F}}$ for all $k \ge 1$, $M$ shares the same index of nilpotency $m$ as $N$ whenever $m$ is the index of nilpotency of $N$).

Applying Proposition 1 to the nilpotent operator $M$ shows that $I_V - M = I_V + \lambda^{-1} N$ is invertible in $\mathcal{L}(V)$ with inverse:
$$
\begin{gather}
(I_V - M)^{-1} = \sum_{k=0}^{m-1} M^k = \sum_{k=0}^{m-1} (-\lambda^{-1})^k N^k = \sum_{k=0}^{m-1} (-1_{\mathbb{F}})^k \lambda^{-k} N^k. \tag{5}
\end{gather}
$$
Define $R := \lambda^{-1}(I_V - M)^{-1} \in \mathcal{L}(V)$. By distributivity and associativity of scalar multiplication in the vector space $\mathcal{L}(V)$, step 5 yields:
$$
\begin{gather}
R = \lambda^{-1} \sum_{k=0}^{m-1} (-1_{\mathbb{F}})^k \lambda^{-k} N^k = \sum_{k=0}^{m-1} (-1_{\mathbb{F}})^k \lambda^{-k-1} N^k. \tag{6}
\end{gather}
$$
Because $\lambda(I_V - M) = \lambda(I_V + \lambda^{-1} N) = \lambda I_V + (\lambda \lambda^{-1})N = \lambda I_V + N$, scalar homogeneity of operator composition (Proposition 5 of [[Proof of Algebraic Properties of Products of Linear Maps]]) together with the defining inverse identities for $(I_V - M)^{-1}$ gives:
$$
\begin{align}
(\lambda I_V + N)R &= \big(\lambda(I_V - M)\big)\big(\lambda^{-1}(I_V - M)^{-1}\big) \nonumber \\[2mm]
&= (\lambda \lambda^{-1})\big((I_V - M)(I_V - M)^{-1}\big) = 1_{\mathbb{F}} I_V = I_V, \tag{7} \\[2mm]
R(\lambda I_V + N) &= \big(\lambda^{-1}(I_V - M)^{-1}\big)\big(\lambda(I_V - M)\big) \nonumber \\[2mm]
&= (\lambda^{-1} \lambda)\big((I_V - M)^{-1}(I_V - M)\big) = 1_{\mathbb{F}} I_V = I_V. \tag{8}
\end{align}
$$
By [[Proof of Uniqueness and Algebraic Laws of Operator Inverses]], step 7 and step 8 prove that $\lambda I_V + N$ is invertible in $\mathcal{L}(V)$ with inverse given by step 6:
$$
\begin{gather}
(\lambda I_V + N)^{-1} = \sum_{k=0}^{m-1} (-1_{\mathbb{F}})^k \lambda^{-k-1} N^k = \lambda^{-1} I_V - \lambda^{-2} N + \lambda^{-3} N^2 - \cdots + (-1_{\mathbb{F}})^{m-1} \lambda^{-m} N^{m-1}. \tag{9}
\end{gather}
$$
$$\textbf{Q.E.D.}$$